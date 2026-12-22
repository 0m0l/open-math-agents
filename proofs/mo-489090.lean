import OMAStatements.S_mo_489090

/-!
# Proof of MathOverflow 489090: Koszul Duality in Non-Symmetric Monoidal Categories

All helper definitions and lemmas are `private` and reachable from `OMA.solution`.
Zero `Classical.choice` is used.
-/

namespace OMA.S_mo_489090

/-! ## 1. Preadditive, Finite-Sum, Sign, and Monoidal Coherence Helpers -/

private theorem add_zero_hom {C : MonPreaddCat} {X Y : C.Obj} (f : C.Hom X Y) :
    C.add f (C.zero X Y) = f := by
  rw [C.add_comm, C.zero_add]

private theorem neg_add_hom {C : MonPreaddCat} {X Y : C.Obj} (f : C.Hom X Y) :
    C.add (C.neg f) f = C.zero X Y := by
  rw [C.add_comm, C.add_neg]

private theorem add_left_cancel_hom {C : MonPreaddCat} {X Y : C.Obj} {f g h : C.Hom X Y}
    (heq : C.add f g = C.add f h) : g = h := by
  have h1 := congrArg (C.add (C.neg f)) heq
  rw [← C.add_assoc, ← C.add_assoc, neg_add_hom, C.zero_add, C.zero_add] at h1
  exact h1

private theorem neg_eq_of_add_eq_zero {C : MonPreaddCat} {X Y : C.Obj} {f g : C.Hom X Y}
    (h : C.add f g = C.zero X Y) : g = C.neg f := by
  apply add_left_cancel_hom (f := f)
  rw [h, C.add_neg]

private theorem neg_zero_hom {C : MonPreaddCat} (X Y : C.Obj) :
    C.neg (C.zero X Y) = C.zero X Y :=
  (neg_eq_of_add_eq_zero (C.zero_add (C.zero X Y))).symm

private theorem neg_neg_hom {C : MonPreaddCat} {X Y : C.Obj} (f : C.Hom X Y) :
    C.neg (C.neg f) = f :=
  (neg_eq_of_add_eq_zero (neg_add_hom f)).symm

private theorem neg_add_distrib {C : MonPreaddCat} {X Y : C.Obj} (f g : C.Hom X Y) :
    C.neg (C.add f g) = C.add (C.neg f) (C.neg g) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [C.add_assoc, ← C.add_assoc g (C.neg f) (C.neg g), C.add_comm g (C.neg f),
      C.add_assoc (C.neg f) g (C.neg g), C.add_neg, add_zero_hom, C.add_neg]

private theorem comp_zero_left {C : MonPreaddCat} {X Y Z : C.Obj} (f : C.Hom X Y) :
    C.comp (C.zero Y Z) f = C.zero X Z := by
  have h : C.add (C.comp (C.zero Y Z) f) (C.comp (C.zero Y Z) f) =
      C.add (C.comp (C.zero Y Z) f) (C.zero X Z) := by
    rw [← C.comp_add_left, C.zero_add, add_zero_hom]
  exact add_left_cancel_hom h

private theorem comp_zero_right {C : MonPreaddCat} {X Y Z : C.Obj} (g : C.Hom Y Z) :
    C.comp g (C.zero X Y) = C.zero X Z := by
  have h : C.add (C.comp g (C.zero X Y)) (C.comp g (C.zero X Y)) =
      C.add (C.comp g (C.zero X Y)) (C.zero X Z) := by
    rw [← C.comp_add_right, C.zero_add, add_zero_hom]
  exact add_left_cancel_hom h

private theorem comp_neg_left {C : MonPreaddCat} {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp (C.neg g) f = C.neg (C.comp g f) := by
  apply neg_eq_of_add_eq_zero
  rw [← C.comp_add_left, C.add_neg, comp_zero_left]

private theorem comp_neg_right {C : MonPreaddCat} {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp g (C.neg f) = C.neg (C.comp g f) := by
  apply neg_eq_of_add_eq_zero
  rw [← C.comp_add_right, C.add_neg, comp_zero_right]

private theorem tensorMap_zero_left {C : MonPreaddCat} {X₁ Y₁ X₂ Y₂ : C.Obj} (g : C.Hom X₂ Y₂) :
    C.tensorMap (C.zero X₁ Y₁) g = C.zero (C.tensor X₁ X₂) (C.tensor Y₁ Y₂) := by
  have h : C.add (C.tensorMap (C.zero X₁ Y₁) g) (C.tensorMap (C.zero X₁ Y₁) g) =
      C.add (C.tensorMap (C.zero X₁ Y₁) g) (C.zero (C.tensor X₁ X₂) (C.tensor Y₁ Y₂)) := by
    rw [← C.tensorMap_add_left, C.zero_add, add_zero_hom]
  exact add_left_cancel_hom h

private theorem tensorMap_zero_right {C : MonPreaddCat} {X₁ Y₁ X₂ Y₂ : C.Obj} (f : C.Hom X₁ Y₁) :
    C.tensorMap f (C.zero X₂ Y₂) = C.zero (C.tensor X₁ X₂) (C.tensor Y₁ Y₂) := by
  have h : C.add (C.tensorMap f (C.zero X₂ Y₂)) (C.tensorMap f (C.zero X₂ Y₂)) =
      C.add (C.tensorMap f (C.zero X₂ Y₂)) (C.zero (C.tensor X₁ X₂) (C.tensor Y₁ Y₂)) := by
    rw [← C.tensorMap_add_right, C.zero_add, add_zero_hom]
  exact add_left_cancel_hom h

private theorem tensorMap_neg_left {C : MonPreaddCat} {X₁ Y₁ X₂ Y₂ : C.Obj}
    (f : C.Hom X₁ Y₁) (g : C.Hom X₂ Y₂) :
    C.tensorMap (C.neg f) g = C.neg (C.tensorMap f g) := by
  apply neg_eq_of_add_eq_zero
  rw [← C.tensorMap_add_left, C.add_neg, tensorMap_zero_left]

private theorem tensorMap_neg_right {C : MonPreaddCat} {X₁ Y₁ X₂ Y₂ : C.Obj}
    (f : C.Hom X₁ Y₁) (g : C.Hom X₂ Y₂) :
    C.tensorMap f (C.neg g) = C.neg (C.tensorMap f g) := by
  apply neg_eq_of_add_eq_zero
  rw [← C.tensorMap_add_right, C.add_neg, tensorMap_zero_right]

private theorem signHom_zero {C : MonPreaddCat} {X Y : C.Obj} (f : C.Hom X Y) :
    signHom 0 f = f := rfl

private theorem signHom_succ {C : MonPreaddCat} {X Y : C.Obj} (k : Nat) (f : C.Hom X Y) :
    signHom (k + 1) f = C.neg (signHom k f) := by
  unfold signHom
  by_cases h : k % 2 = 0
  · have h1 : (k + 1) % 2 ≠ 0 := by omega
    simp only [h, h1, ↓reduceIte]
  · have h1 : (k + 1) % 2 = 0 := by omega
    simp only [h, h1, ↓reduceIte]
    exact (neg_neg_hom f).symm

private theorem signHom_zero_hom {C : MonPreaddCat} (k : Nat) (X Y : C.Obj) :
    signHom k (C.zero X Y) = C.zero X Y := by
  unfold signHom
  split
  · rfl
  · exact neg_zero_hom X Y

private theorem signHom_neg_hom {C : MonPreaddCat} {X Y : C.Obj} (k : Nat) (f : C.Hom X Y) :
    signHom k (C.neg f) = C.neg (signHom k f) := by
  unfold signHom
  split
  · rfl
  · rfl

private theorem signHom_comp_left {C : MonPreaddCat} {X Y Z : C.Obj} (k : Nat)
    (g : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp (signHom k g) f = signHom k (C.comp g f) := by
  unfold signHom
  split
  · rfl
  · exact comp_neg_left g f

private theorem signHom_comp_right {C : MonPreaddCat} {X Y Z : C.Obj} (k : Nat)
    (g : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp g (signHom k f) = signHom k (C.comp g f) := by
  unfold signHom
  split
  · rfl
  · exact comp_neg_right g f

private theorem signHom_tensor_left {C : MonPreaddCat} {X₁ Y₁ X₂ Y₂ : C.Obj} (k : Nat)
    (f : C.Hom X₁ Y₁) (g : C.Hom X₂ Y₂) :
    C.tensorMap (signHom k f) g = signHom k (C.tensorMap f g) := by
  unfold signHom
  split
  · rfl
  · exact tensorMap_neg_left f g

private theorem signHom_tensor_right {C : MonPreaddCat} {X₁ Y₁ X₂ Y₂ : C.Obj} (k : Nat)
    (f : C.Hom X₁ Y₁) (g : C.Hom X₂ Y₂) :
    C.tensorMap f (signHom k g) = signHom k (C.tensorMap f g) := by
  unfold signHom
  split
  · rfl
  · exact tensorMap_neg_right f g

private theorem signHom_add_idx {C : MonPreaddCat} {X Y : C.Obj} (a b : Nat) (f : C.Hom X Y) :
    signHom (a + b) f = signHom a (signHom b f) := by
  induction b with
  | zero => simp only [Nat.add_zero, signHom_zero]
  | succ b ih =>
    rw [← Nat.add_assoc, signHom_succ, signHom_succ, ih, signHom_neg_hom]

private theorem homSum_congr {C : MonPreaddCat} {X Y : C.Obj} {n : Nat}
    {f g : Fin n → C.Hom X Y} (h : ∀ i, f i = g i) :
    homSum n f = homSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [homSum]
    rw [ih (fun i => h _), h _]

private theorem homSum_zero {C : MonPreaddCat} {X Y : C.Obj} (n : Nat)
    (f : Fin n → C.Hom X Y) (h : ∀ i, f i = C.zero X Y) :
    homSum n f = C.zero X Y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [homSum]
    rw [ih _ (fun i => h _), h _, C.zero_add]

private theorem homSum_add {C : MonPreaddCat} {X Y : C.Obj} (n : Nat)
    (f g : Fin n → C.Hom X Y) :
    homSum n (fun i => C.add (f i) (g i)) = C.add (homSum n f) (homSum n g) := by
  induction n with
  | zero => exact (C.zero_add (C.zero X Y)).symm
  | succ n ih =>
    dsimp only [homSum]
    rw [ih]
    rw [C.add_assoc, ← C.add_assoc (homSum n (fun i => g ⟨i.val, _⟩)) (f ⟨n, _⟩) (g ⟨n, _⟩),
        C.add_comm (homSum n (fun i => g ⟨i.val, _⟩)) (f ⟨n, _⟩),
        C.add_assoc (f ⟨n, _⟩), ← C.add_assoc]

private theorem homSum_neg {C : MonPreaddCat} {X Y : C.Obj} (n : Nat)
    (f : Fin n → C.Hom X Y) :
    homSum n (fun i => C.neg (f i)) = C.neg (homSum n f) := by
  induction n with
  | zero => exact (neg_zero_hom X Y).symm
  | succ n ih =>
    dsimp only [homSum]
    rw [ih, neg_add_distrib]

private theorem signHom_homSum {C : MonPreaddCat} {X Y : C.Obj} (k n : Nat)
    (f : Fin n → C.Hom X Y) :
    signHom k (homSum n f) = homSum n (fun i => signHom k (f i)) := by
  unfold signHom
  split
  · rfl
  · exact (homSum_neg n f).symm

private theorem comp_homSum_left {C : MonPreaddCat} {X Y Z : C.Obj} (n : Nat)
    (g : Fin n → C.Hom Y Z) (f : C.Hom X Y) :
    C.comp (homSum n g) f = homSum n (fun i => C.comp (g i) f) := by
  induction n with
  | zero => exact comp_zero_left f
  | succ n ih =>
    dsimp only [homSum]
    rw [C.comp_add_left, ih]

private theorem comp_homSum_right {C : MonPreaddCat} {X Y Z : C.Obj} (n : Nat)
    (g : C.Hom Y Z) (f : Fin n → C.Hom X Y) :
    C.comp g (homSum n f) = homSum n (fun i => C.comp g (f i)) := by
  induction n with
  | zero => exact comp_zero_right g
  | succ n ih =>
    dsimp only [homSum]
    rw [C.comp_add_right, ih]

private theorem tensorMap_homSum_left {C : MonPreaddCat} {X₁ Y₁ X₂ Y₂ : C.Obj} (n : Nat)
    (f : Fin n → C.Hom X₁ Y₁) (g : C.Hom X₂ Y₂) :
    C.tensorMap (homSum n f) g = homSum n (fun i => C.tensorMap (f i) g) := by
  induction n with
  | zero => exact tensorMap_zero_left g
  | succ n ih =>
    dsimp only [homSum]
    rw [C.tensorMap_add_left, ih]

private theorem tensorMap_homSum_right {C : MonPreaddCat} {X₁ Y₁ X₂ Y₂ : C.Obj} (n : Nat)
    (f : C.Hom X₁ Y₁) (g : Fin n → C.Hom X₂ Y₂) :
    C.tensorMap f (homSum n g) = homSum n (fun i => C.tensorMap f (g i)) := by
  induction n with
  | zero => exact tensorMap_zero_right f
  | succ n ih =>
    dsimp only [homSum]
    rw [C.tensorMap_add_right, ih]

private theorem homSum_swap {C : MonPreaddCat} {X Y : C.Obj} (m n : Nat)
    (f : Fin m → Fin n → C.Hom X Y) :
    homSum m (fun i => homSum n (fun j => f i j)) =
      homSum n (fun j => homSum m (fun i => f i j)) := by
  induction m with
  | zero =>
    dsimp only [homSum]
    exact (homSum_zero n _ (fun _ => rfl)).symm
  | succ m ih =>
    dsimp only [homSum]
    rw [ih, ← homSum_add]

private theorem homSum_single {C : MonPreaddCat} {X Y : C.Obj} (n : Nat) (k : Fin n)
    (f : Fin n → C.Hom X Y) (hzero : ∀ i : Fin n, i.val ≠ k.val → f i = C.zero X Y) :
    homSum n f = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    dsimp only [homSum]
    by_cases hk : k.val = n
    · have hprev : homSum n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = C.zero X Y :=
        homSum_zero n _ (fun i => hzero ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ (by have := i.isLt; dsimp only; omega))
      rw [hprev, C.zero_add]
      have hkeq : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = k := Fin.ext hk.symm
      rw [hkeq]
    · have hlast : f ⟨n, Nat.lt_succ_self n⟩ = C.zero X Y :=
        hzero ⟨n, Nat.lt_succ_self n⟩ (fun h => hk h.symm)
      rw [hlast, add_zero_hom]
      exact ih ⟨k.val, by have := k.isLt; omega⟩ (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun i hi => hzero ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ hi)

private theorem homSum_split {C : MonPreaddCat} {X Y : C.Obj} (p q : Nat)
    (f : Fin (p + q) → C.Hom X Y) :
    homSum (p + q) f =
      C.add (homSum p (fun i => f ⟨i.val, by omega⟩))
            (homSum q (fun j => f ⟨p + j.val, by omega⟩)) := by
  induction q with
  | zero =>
    dsimp only [homSum]
    rw [add_zero_hom]
    exact homSum_congr (fun _ => rfl)
  | succ q ih =>
    change C.add (homSum (p + q) (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
        (f ⟨p + q, Nat.lt_succ_self (p + q)⟩) =
      C.add (homSum p (fun i => f ⟨i.val, by omega⟩))
        (C.add (homSum q (fun j => f ⟨p + j.val, by omega⟩))
               (f ⟨p + q, by omega⟩))
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), C.add_assoc]

private theorem homSum_pair_cancel {C : MonPreaddCat} {X Y : C.Obj} (n : Nat)
    (g : Fin n → Fin (n + 1) → C.Hom X Y)
    (hrel : ∀ (i : Fin n) (j : Fin (n + 1)), (hlt : i.val < j.val) →
      g i j = g ⟨j.val - 1, by have := j.isLt; omega⟩ ⟨i.val, by have := i.isLt; omega⟩) :
    homSum n (fun i => homSum (n + 1) (fun j => signHom (i.val + j.val) (g i j))) =
      C.zero X Y := by
  let lo : Fin n → Fin (n + 1) → C.Hom X Y := fun i j =>
    if i.val < j.val then signHom (i.val + j.val) (g i j) else C.zero X Y
  let hi : Fin n → Fin (n + 1) → C.Hom X Y := fun i j =>
    if i.val < j.val then C.zero X Y else signHom (i.val + j.val) (g i j)
  have hsplit : ∀ i j, signHom (i.val + j.val) (g i j) = C.add (lo i j) (hi i j) := by
    intro i j
    dsimp only [lo, hi]
    split
    · exact (add_zero_hom _).symm
    · exact (C.zero_add _).symm
  rw [homSum_congr (fun i => homSum_congr (fun j => hsplit i j))]
  rw [homSum_congr (fun i => homSum_add (n + 1) (lo i) (hi i)), homSum_add]
  have hlo : homSum n (fun i => homSum (n + 1) (lo i)) =
      C.neg (homSum n (fun i => homSum (n + 1) (hi i))) := by
    rw [homSum_swap]
    have hfirst : homSum n (fun i => lo i ⟨0, Nat.zero_lt_succ n⟩) = C.zero X Y :=
      homSum_zero n _ (fun i => by
        dsimp only [lo]
        have hnot : ¬ (i.val < 0) := Nat.not_lt_zero i.val
        simp only [hnot, ↓reduceIte])
    have hshift : homSum (n + 1) (fun j => homSum n (fun i => lo i j)) =
        homSum n (fun j => homSum n (fun i => lo i ⟨j.val + 1, by have := j.isLt; omega⟩)) := by
      have h1 : homSum 1 (fun j => homSum n (fun i => lo i ⟨j.val, by have := j.isLt; omega⟩)) = C.zero X Y := by
        dsimp only [homSum]
        rw [C.zero_add]
        exact hfirst
      have hcomm : ∀ (a b : Nat) (h : a = b) (F : Fin a → C.Hom X Y),
          homSum a F = homSum b (fun k => F ⟨k.val, h ▸ k.isLt⟩) := by
        intro a b h F; subst h; rfl
      rw [hcomm (n + 1) (1 + n) (Nat.add_comm n 1), homSum_split 1 n]
      have h1' : homSum 1 (fun i => homSum n (fun i_1 => lo i_1 ⟨i.val, by have := i.isLt; omega⟩)) = C.zero X Y := h1
      rw [h1', C.zero_add]
      apply homSum_congr; intro j
      apply homSum_congr; intro i
      have hfin : (⟨1 + j.val, by have := j.isLt; omega⟩ : Fin (n + 1)) = ⟨j.val + 1, by have := j.isLt; omega⟩ :=
        Fin.ext (Nat.add_comm 1 j.val)
      rw [hfin]
    rw [hshift, ← homSum_neg]
    apply homSum_congr
    intro a
    rw [← homSum_neg]
    have hlast : hi a ⟨n, Nat.lt_succ_self n⟩ = C.zero X Y := by
      dsimp only [hi]
      have hlt : a.val < n := a.isLt
      simp only [hlt, ↓reduceIte]
    change (homSum n fun i => lo i ⟨a.val + 1, _⟩) =
      C.add (homSum n fun i => C.neg (hi a ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) (C.neg (hi a ⟨n, Nat.lt_succ_self n⟩))
    rw [hlast, neg_zero_hom, add_zero_hom]
    apply homSum_congr
    intro b
    dsimp only [lo, hi]
    by_cases hba : b.val ≤ a.val
    · have hlt : b.val < a.val + 1 := by omega
      have hnot : ¬ (a.val < b.val) := by omega
      simp only [hlt, hnot, ↓reduceIte]
      rw [hrel b ⟨a.val + 1, by have := a.isLt; omega⟩ hlt]
      have hsub : (⟨a.val + 1 - 1, by have := a.isLt; omega⟩ : Fin n) = a := Fin.ext (by dsimp only; omega)
      rw [hsub]
      have hidx : b.val + (a.val + 1) = (a.val + b.val) + 1 := by omega
      rw [hidx, signHom_succ]
    · have hnot1 : ¬ (b.val < a.val + 1) := by omega
      have hlt2 : a.val < b.val := by omega
      simp only [hnot1, hlt2, ↓reduceIte]
      exact (neg_zero_hom X Y).symm
  rw [hlo, neg_add_hom]

private theorem listHomSum_append {C : MonPreaddCat} {X Y : C.Obj} (l₁ l₂ : List (C.Hom X Y)) :
    listHomSum (l₁ ++ l₂) = C.add (listHomSum l₁) (listHomSum l₂) := by
  induction l₁ with
  | nil => exact (C.zero_add _).symm
  | cons a t ih =>
    dsimp only [List.cons_append, listHomSum]
    rw [ih, C.add_assoc]

private theorem listHomSum_zero {C : MonPreaddCat} {X Y : C.Obj} {α : Type}
    (l : List α) (f : α → C.Hom X Y) (h : ∀ x ∈ l, f x = C.zero X Y) :
    listHomSum (l.map f) = C.zero X Y := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    dsimp only [List.map, listHomSum]
    rw [h a (List.Mem.head t), ih (fun x hx => h x (List.Mem.tail a hx)), C.zero_add]

private theorem listHomSum_congr {C : MonPreaddCat} {X Y : C.Obj} {α : Type}
    (l : List α) {f g : α → C.Hom X Y} (h : ∀ x, f x = g x) :
    listHomSum (l.map f) = listHomSum (l.map g) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    dsimp only [List.map, listHomSum]
    rw [h a, ih]

private theorem listHomSum_add {C : MonPreaddCat} {X Y : C.Obj} {α : Type}
    (l : List α) (f g : α → C.Hom X Y) :
    listHomSum (l.map (fun x => C.add (f x) (g x))) =
      C.add (listHomSum (l.map f)) (listHomSum (l.map g)) := by
  induction l with
  | nil => exact (C.zero_add _).symm
  | cons a t ih =>
    dsimp only [List.map, listHomSum]
    rw [ih, C.add_assoc, ← C.add_assoc (g a), C.add_comm (g a), C.add_assoc, ← C.add_assoc]

private theorem listHomSum_neg {C : MonPreaddCat} {X Y : C.Obj} {α : Type}
    (l : List α) (f : α → C.Hom X Y) :
    listHomSum (l.map (fun x => C.neg (f x))) = C.neg (listHomSum (l.map f)) := by
  induction l with
  | nil => exact (neg_zero_hom X Y).symm
  | cons a t ih =>
    dsimp only [List.map, listHomSum]
    rw [ih, neg_add_distrib]

private theorem comp_listHomSum_left {C : MonPreaddCat} {X Y Z : C.Obj} {α : Type}
    (l : List α) (g : α → C.Hom Y Z) (f : C.Hom X Y) :
    C.comp (listHomSum (l.map g)) f = listHomSum (l.map (fun x => C.comp (g x) f)) := by
  induction l with
  | nil => exact comp_zero_left f
  | cons a t ih =>
    dsimp only [List.map, listHomSum]
    rw [C.comp_add_left, ih]

private theorem comp_listHomSum_right {C : MonPreaddCat} {X Y Z : C.Obj} {α : Type}
    (l : List α) (g : C.Hom Y Z) (f : α → C.Hom X Y) :
    C.comp g (listHomSum (l.map f)) = listHomSum (l.map (fun x => C.comp g (f x))) := by
  induction l with
  | nil => exact comp_zero_right g
  | cons a t ih =>
    dsimp only [List.map, listHomSum]
    rw [C.comp_add_right, ih]

private theorem listHomSum_homSum_swap {C : MonPreaddCat} {X Y : C.Obj} {α : Type}
    (l : List α) (n : Nat) (f : α → Fin n → C.Hom X Y) :
    listHomSum (l.map (fun x => homSum n (f x))) =
      homSum n (fun i => listHomSum (l.map (fun x => f x i))) := by
  induction l with
  | nil =>
    dsimp only [List.map, listHomSum]
    exact (homSum_zero n _ (fun _ => rfl)).symm
  | cons a t ih =>
    dsimp only [List.map, listHomSum]
    rw [ih, ← homSum_add]

private theorem listHomSum_swap {C : MonPreaddCat} {X Y : C.Obj} {α β : Type}
    (l₁ : List α) (l₂ : List β) (f : α → β → C.Hom X Y) :
    listHomSum (l₁.map (fun x => listHomSum (l₂.map (fun y => f x y)))) =
      listHomSum (l₂.map (fun y => listHomSum (l₁.map (fun x => f x y)))) := by
  induction l₁ with
  | nil =>
    dsimp only [List.map, listHomSum]
    exact (listHomSum_zero l₂ _ (fun _ _ => rfl)).symm
  | cons a t ih =>
    dsimp only [List.map, listHomSum]
    rw [ih, ← listHomSum_add]

/-! ### Monoidal Coherence Helpers -/

private theorem α_inv_nat {C : MonPreaddCat} {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : C.Obj}
    (f : C.Hom X₁ X₂) (g : C.Hom Y₁ Y₂) (h : C.Hom Z₁ Z₂) :
    C.comp (C.α X₂ Y₂ Z₂).inv (C.tensorMap f (C.tensorMap g h)) =
      C.comp (C.tensorMap (C.tensorMap f g) h) (C.α X₁ Y₁ Z₁).inv := by
  have h1 := C.α_nat f g h
  have h2 := congrArg (fun u => C.comp (C.α X₂ Y₂ Z₂).inv (C.comp u (C.α X₁ Y₁ Z₁).inv)) h1
  rw [← C.assoc (C.α X₂ Y₂ Z₂).inv, ← C.assoc (C.α X₂ Y₂ Z₂).inv, (C.α X₂ Y₂ Z₂).inv_hom, C.id_comp,
      C.assoc (C.tensorMap f (C.tensorMap g h)), (C.α X₁ Y₁ Z₁).hom_inv, C.comp_id] at h2
  exact h2.symm

private theorem lUnitor_inv_nat {C : MonPreaddCat} {X Y : C.Obj} (f : C.Hom X Y) :
    C.comp (C.lUnitor Y).inv f = C.comp (C.tensorMap (C.id C.unit) f) (C.lUnitor X).inv := by
  have h1 := C.lUnitor_nat f
  have h2 := congrArg (fun u => C.comp (C.lUnitor Y).inv (C.comp u (C.lUnitor X).inv)) h1
  rw [← C.assoc (C.lUnitor Y).inv, ← C.assoc (C.lUnitor Y).inv, (C.lUnitor Y).inv_hom, C.id_comp,
      C.assoc f, (C.lUnitor X).hom_inv, C.comp_id] at h2
  exact h2.symm

private theorem rUnitor_inv_nat {C : MonPreaddCat} {X Y : C.Obj} (f : C.Hom X Y) :
    C.comp (C.rUnitor Y).inv f = C.comp (C.tensorMap f (C.id C.unit)) (C.rUnitor X).inv := by
  have h1 := C.rUnitor_nat f
  have h2 := congrArg (fun u => C.comp (C.rUnitor Y).inv (C.comp u (C.rUnitor X).inv)) h1
  rw [← C.assoc (C.rUnitor Y).inv, ← C.assoc (C.rUnitor Y).inv, (C.rUnitor Y).inv_hom, C.id_comp,
      C.assoc f, (C.rUnitor X).hom_inv, C.comp_id] at h2
  exact h2.symm

private theorem rUnitor_tensor_hom {C : MonPreaddCat} (X Y : C.Obj) :
    C.comp (C.tensorMap (C.id X) (C.rUnitor Y).hom) (C.α X Y C.unit).hom =
      (C.rUnitor (C.tensor X Y)).hom := by
  have hpent := C.pentagon X Y C.unit C.unit
  have htri1 := C.triangle (C.tensor X Y) C.unit
  have htri3 := C.triangle Y C.unit
  have h1 := congrArg (C.comp (C.tensorMap (C.id X) (C.tensorMap (C.id Y) (C.lUnitor C.unit).hom))) hpent
  rw [← C.assoc, ← C.assoc, ← C.tensorMap_comp, C.id_comp, htri3] at h1
  have hnat1 : C.comp (C.tensorMap (C.id X) (C.tensorMap (C.id Y) (C.lUnitor C.unit).hom))
      (C.α X Y (C.tensor C.unit C.unit)).hom =
      C.comp (C.α X Y C.unit).hom (C.tensorMap (C.tensorMap (C.id X) (C.id Y)) (C.lUnitor C.unit).hom) :=
    (C.α_nat (C.id X) (C.id Y) (C.lUnitor C.unit).hom).symm
  rw [← C.assoc (C.tensorMap (C.id X) (C.tensorMap (C.id Y) (C.lUnitor C.unit).hom)),
      hnat1, C.tensorMap_id, C.assoc (C.α X Y C.unit).hom, htri1] at h1
  have hnat2 : C.comp (C.tensorMap (C.id X) (C.tensorMap (C.rUnitor Y).hom (C.id C.unit)))
      (C.α X (C.tensor Y C.unit) C.unit).hom =
      C.comp (C.α X Y C.unit).hom
        (C.tensorMap (C.tensorMap (C.id X) (C.rUnitor Y).hom) (C.id C.unit)) :=
    (C.α_nat (C.id X) (C.rUnitor Y).hom (C.id C.unit)).symm
  rw [hnat2, C.assoc (C.α X Y C.unit).hom, ← C.tensorMap_comp, C.comp_id] at h1
  have h2 := congrArg (C.comp (C.α X Y C.unit).inv) h1
  rw [← C.assoc, (C.α X Y C.unit).inv_hom, C.id_comp,
      ← C.assoc, (C.α X Y C.unit).inv_hom, C.id_comp] at h2
  have h3 := congrArg (fun u => C.comp (C.rUnitor (C.tensor X Y)).hom (C.comp u (C.rUnitor (C.tensor (C.tensor X Y) C.unit)).inv)) h2
  rw [← C.assoc, C.rUnitor_nat, C.assoc, (C.rUnitor _).hom_inv, C.comp_id,
      ← C.assoc, C.rUnitor_nat, C.assoc, (C.rUnitor _).hom_inv, C.comp_id] at h3
  exact h3

private theorem lUnitor_tensor_hom {C : MonPreaddCat} (X Y : C.Obj) :
    C.comp (C.lUnitor (C.tensor X Y)).hom (C.α C.unit X Y).hom =
      C.tensorMap (C.lUnitor X).hom (C.id Y) := by
  have hpent := C.pentagon C.unit C.unit X Y
  have htri1 := C.triangle C.unit (C.tensor X Y)
  have htri2 := C.triangle C.unit X
  have h1 := congrArg (C.comp (C.tensorMap (C.id C.unit) (C.lUnitor (C.tensor X Y)).hom)) hpent
  rw [← C.assoc (C.tensorMap (C.id C.unit) (C.lUnitor (C.tensor X Y)).hom) (C.α C.unit C.unit (C.tensor X Y)).hom, htri1] at h1
  have hnat : C.comp (C.tensorMap (C.id C.unit) (C.lUnitor (C.tensor X Y)).hom)
      (C.tensorMap (C.id C.unit) (C.α C.unit X Y).hom) =
      C.tensorMap (C.id C.unit) (C.comp (C.lUnitor (C.tensor X Y)).hom (C.α C.unit X Y).hom) := by
    rw [← C.tensorMap_comp, C.id_comp]
  have hnatR : C.comp (C.tensorMap (C.rUnitor C.unit).hom (C.id (C.tensor X Y)))
      (C.α (C.tensor C.unit C.unit) X Y).hom =
      C.comp (C.α C.unit X Y).hom
        (C.tensorMap (C.tensorMap (C.rUnitor C.unit).hom (C.id X)) (C.id Y)) := by
    rw [← C.tensorMap_id X Y, (C.α_nat (C.rUnitor C.unit).hom (C.id X) (C.id Y)).symm]
  rw [hnatR] at h1
  have htm2 : C.tensorMap (C.tensorMap (C.rUnitor C.unit).hom (C.id X)) (C.id Y) =
      C.comp (C.tensorMap (C.tensorMap (C.id C.unit) (C.lUnitor X).hom) (C.id Y))
        (C.tensorMap (C.α C.unit C.unit X).hom (C.id Y)) := by
    rw [← C.tensorMap_comp, C.id_comp, htri2]
  rw [htm2] at h1
  have hnatL : C.comp (C.α C.unit X Y).hom
      (C.tensorMap (C.tensorMap (C.id C.unit) (C.lUnitor X).hom) (C.id Y)) =
      C.comp (C.tensorMap (C.id C.unit) (C.tensorMap (C.lUnitor X).hom (C.id Y)))
        (C.α C.unit (C.tensor C.unit X) Y).hom :=
    C.α_nat (C.id C.unit) (C.lUnitor X).hom (C.id Y)
  rw [← C.assoc (C.α C.unit X Y).hom, hnatL, C.assoc] at h1
  rw [← C.assoc, hnat] at h1
  let isoR : C.Hom (C.tensor (C.tensor (C.tensor C.unit C.unit) X) Y)
                   (C.tensor C.unit (C.tensor (C.tensor C.unit X) Y)) :=
    C.comp (C.α C.unit (C.tensor C.unit X) Y).hom (C.tensorMap (C.α C.unit C.unit X).hom (C.id Y))
  let isoRInv : C.Hom (C.tensor C.unit (C.tensor (C.tensor C.unit X) Y))
                      (C.tensor (C.tensor (C.tensor C.unit C.unit) X) Y) :=
    C.comp (C.tensorMap (C.α C.unit C.unit X).inv (C.id Y)) (C.α C.unit (C.tensor C.unit X) Y).inv
  have hiso : C.comp isoR isoRInv = C.id _ := by
    dsimp only [isoR, isoRInv]
    rw [C.assoc, ← C.assoc (C.tensorMap (C.α C.unit C.unit X).hom (C.id Y)),
        ← C.tensorMap_comp, (C.α C.unit C.unit X).hom_inv, C.id_comp, C.tensorMap_id,
        C.id_comp, (C.α C.unit (C.tensor C.unit X) Y).hom_inv]
  have h2 := congrArg (fun u => C.comp u isoRInv) h1
  change C.comp (C.comp (C.tensorMap (C.id C.unit) (C.comp (C.lUnitor (C.tensor X Y)).hom (C.α C.unit X Y).hom)) isoR) isoRInv =
    C.comp (C.comp (C.tensorMap (C.id C.unit) (C.tensorMap (C.lUnitor X).hom (C.id Y))) isoR) isoRInv at h2
  rw [C.assoc (C.tensorMap (C.id C.unit) (C.comp (C.lUnitor (C.tensor X Y)).hom (C.α C.unit X Y).hom)),
      C.assoc (C.tensorMap (C.id C.unit) (C.tensorMap (C.lUnitor X).hom (C.id Y))),
      hiso, C.comp_id, C.comp_id] at h2
  have h3 := congrArg (fun u => C.comp (C.lUnitor (C.tensor X Y)).hom (C.comp u (C.lUnitor (C.tensor (C.tensor C.unit X) Y)).inv)) h2
  rw [← C.assoc, C.lUnitor_nat, C.assoc, (C.lUnitor _).hom_inv, C.comp_id,
      ← C.assoc, C.lUnitor_nat, C.assoc, (C.lUnitor _).hom_inv, C.comp_id] at h3
  exact h3

private theorem lUnitor_unit_eq_rUnitor_unit (C : MonPreaddCat) :
    (C.lUnitor C.unit).hom = (C.rUnitor C.unit).hom := by
  have h := lUnitor_tensor_hom (C := C) C.unit C.unit
  have htri := C.triangle C.unit C.unit
  have hln := C.lUnitor_nat (C.lUnitor C.unit).hom
  have h3 := congrArg (fun u => C.comp u (C.α C.unit C.unit C.unit).hom) hln
  rw [C.assoc, htri, C.assoc, h] at h3
  have h4 := congrArg (C.comp (C.lUnitor C.unit).inv) h3
  rw [← C.assoc, (C.lUnitor C.unit).inv_hom, C.id_comp,
      ← C.assoc, (C.lUnitor C.unit).inv_hom, C.id_comp] at h4
  have h5 := congrArg (fun u => C.comp (C.rUnitor C.unit).hom (C.comp u (C.rUnitor (C.tensor C.unit C.unit)).inv)) h4
  rw [← C.assoc, C.rUnitor_nat, C.assoc, (C.rUnitor _).hom_inv, C.comp_id,
      ← C.assoc, C.rUnitor_nat, C.assoc, (C.rUnitor _).hom_inv, C.comp_id] at h5
  exact h5.symm

private theorem lUnitor_unit_inv_eq_rUnitor_unit_inv (C : MonPreaddCat) :
    (C.lUnitor C.unit).inv = (C.rUnitor C.unit).inv := by
  have h := lUnitor_unit_eq_rUnitor_unit C
  have h1 := congrArg (fun u => C.comp (C.lUnitor C.unit).inv (C.comp u (C.rUnitor C.unit).inv)) h
  rw [← C.assoc, (C.lUnitor C.unit).inv_hom, C.id_comp,
      (C.rUnitor C.unit).hom_inv, C.comp_id] at h1
  exact h1.symm

private theorem tensorPowEq_rfl {C : MonPreaddCat} (X : C.Obj) (n : Nat) :
    tensorPowEq C X (rfl : n = n) = C.id (tensorPow C X n) := rfl

private theorem tensorPowEq_comp {C : MonPreaddCat} (X : C.Obj) {a b c : Nat}
    (h1 : a = b) (h2 : b = c) :
    C.comp (tensorPowEq C X h2) (tensorPowEq C X h1) = tensorPowEq C X (h1.trans h2) := by
  subst h1; subst h2
  exact C.id_comp _

private theorem tensorPowEq_succ {C : MonPreaddCat} (X : C.Obj) {a b : Nat} (h : a = b) :
    tensorPowEq C X (congrArg Nat.succ h) = C.tensorMap (tensorPowEq C X h) (C.id X) := by
  subst h
  exact (C.tensorMap_id _ _).symm

private theorem tri_concat_unit {C : MonPreaddCat} (P X : C.Obj) :
    C.comp (C.tensorMap (C.rUnitor P).hom (C.id X)) (C.α P C.unit X).inv =
      C.tensorMap (C.id P) (C.lUnitor X).hom := by
  have h := C.triangle P X
  have h1 := congrArg (fun u => C.comp u (C.α P C.unit X).inv) h
  rw [C.assoc, (C.α P C.unit X).hom_inv, C.comp_id] at h1
  exact h1.symm

private theorem tri_deconcat_unit {C : MonPreaddCat} (P X : C.Obj) :
    C.comp (C.α P C.unit X).hom (C.tensorMap (C.rUnitor P).inv (C.id X)) =
      C.tensorMap (C.id P) (C.lUnitor X).inv := by
  have htri : C.comp (C.tensorMap (C.id P) (C.lUnitor X).hom)
      (C.comp (C.α P C.unit X).hom (C.tensorMap (C.rUnitor P).inv (C.id X))) = C.id (C.tensor P X) := by
    rw [← C.assoc, C.triangle P X, ← C.tensorMap_comp, (C.rUnitor P).hom_inv, C.id_comp, C.tensorMap_id]
  have h := congrArg (C.comp (C.tensorMap (C.id P) (C.lUnitor X).inv)) htri
  rw [← C.assoc (C.tensorMap (C.id P) (C.lUnitor X).inv), ← C.tensorMap_comp, C.id_comp,
      (C.lUnitor X).inv_hom, C.tensorMap_id, C.id_comp, C.comp_id] at h
  exact h

private theorem innerMulFace_last {C : MonPreaddCat} {X : C.Obj} (μ : C.Hom (C.tensor X X) X)
    (m : Nat) (i : Fin (m + 2)) (hi : i.val = m + 1) :
    innerMulFace μ (m + 2) i =
      C.comp (C.tensorMap (C.id (tensorPow C X (m + 1))) μ) (C.α (tensorPow C X (m + 1)) X X).hom := by
  unfold innerMulFace; simp only [hi, ↓reduceDIte]; rfl

private theorem innerMulFace_lt {C : MonPreaddCat} {X : C.Obj} (μ : C.Hom (C.tensor X X) X)
    (m : Nat) (i : Fin (m + 2)) (hi : i.val < m + 1) :
    innerMulFace μ (m + 2) i =
      C.tensorMap (innerMulFace μ (m + 1) ⟨i.val, hi⟩) (C.id X) := by
  have hne : ¬ (i.val = m + 1) := by omega
  change (if _h : i.val = m + 1 then _ else C.tensorMap (innerMulFace μ (m + 1) ⟨i.val, by have := i.isLt; omega⟩) (C.id X)) = _
  simp only [hne, ↓reduceDIte]

private theorem innerComulCoface_last {C : MonPreaddCat} {X : C.Obj} (Δ : C.Hom X (C.tensor X X))
    (m : Nat) (i : Fin (m + 2)) (hi : i.val = m + 1) :
    innerComulCoface Δ (m + 2) i =
      C.comp (C.α (tensorPow C X (m + 1)) X X).inv (C.tensorMap (C.id (tensorPow C X (m + 1))) Δ) := by
  unfold innerComulCoface; simp only [hi, ↓reduceDIte]; rfl

private theorem innerComulCoface_lt {C : MonPreaddCat} {X : C.Obj} (Δ : C.Hom X (C.tensor X X))
    (m : Nat) (i : Fin (m + 2)) (hi : i.val < m + 1) :
    innerComulCoface Δ (m + 2) i =
      C.tensorMap (innerComulCoface Δ (m + 1) ⟨i.val, hi⟩) (C.id X) := by
  have hne : ¬ (i.val = m + 1) := by omega
  change (if _h : i.val = m + 1 then _ else C.tensorMap (innerComulCoface Δ (m + 1) ⟨i.val, by have := i.isLt; omega⟩) (C.id X)) = _
  simp only [hne, ↓reduceDIte]

/-! ## 2. Part 1: Two-Sided Bar Complex & One-Sided Bar Contraction -/

private theorem innerMulFace_comp {C : MonPreaddCat} {X : C.Obj}
    (μ : C.Hom (C.tensor X X) X)
    (hassoc : C.comp μ (C.tensorMap μ (C.id X)) =
      C.comp μ (C.comp (C.tensorMap (C.id X) μ) (C.α X X X).hom)) :
    ∀ (n : Nat) (i : Fin n) (j : Fin (n + 1)), (hlt : i.val < j.val) →
      C.comp (innerMulFace μ n i) (innerMulFace μ (n + 1) j) =
        C.comp (innerMulFace μ n ⟨j.val - 1, by have := j.isLt; omega⟩)
          (innerMulFace μ (n + 1) ⟨i.val, by have := i.isLt; omega⟩) := by
  intro n
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    cases n with
    | zero =>
      intro i j hlt
      have hi0 : i.val = 0 := by have := i.isLt; omega
      have hj1 : j.val = 1 := by have := j.isLt; omega
      have hne01 : ¬ ((0 : Nat) = 1) := by omega
      dsimp only [innerMulFace, tensorPow]
      simp only [hj1, hi0, hne01, ↓reduceDIte]
      have hR : C.comp (C.tensorMap (C.lUnitor X).hom (C.id X))
          (C.tensorMap (C.comp (C.lUnitor X).inv (C.comp μ (C.tensorMap (C.lUnitor X).hom (C.id X)))) (C.id X)) =
          C.comp (C.tensorMap μ (C.id X)) (C.tensorMap (C.tensorMap (C.lUnitor X).hom (C.id X)) (C.id X)) := by
        rw [← C.tensorMap_comp, C.id_comp, ← C.assoc, (C.lUnitor X).hom_inv, C.id_comp,
            ← C.tensorMap_comp, C.id_comp]
      have hL : C.comp (C.tensorMap (C.lUnitor X).hom (C.id X))
          (C.comp (C.tensorMap (C.id (C.tensor C.unit X)) μ) (C.α (C.tensor C.unit X) X X).hom) =
          C.comp (C.tensorMap (C.id X) μ)
            (C.comp (C.α X X X).hom (C.tensorMap (C.tensorMap (C.lUnitor X).hom (C.id X)) (C.id X))) := by
        have hnat : C.comp (C.α X X X).hom (C.tensorMap (C.tensorMap (C.lUnitor X).hom (C.id X)) (C.id X)) =
            C.comp (C.tensorMap (C.lUnitor X).hom (C.id (C.tensor X X))) (C.α (C.tensor C.unit X) X X).hom := by
          rw [← C.tensorMap_id X X, C.α_nat (C.lUnitor X).hom (C.id X) (C.id X)]
        rw [hnat, ← C.assoc, ← C.tensorMap_comp, C.id_comp, C.comp_id,
            ← C.assoc, ← C.tensorMap_comp, C.comp_id, C.id_comp]
      rw [C.assoc (C.lUnitor X).inv, C.assoc (C.lUnitor X).inv,
          C.assoc μ, C.assoc μ, hL, hR,
          ← C.assoc μ (C.tensorMap μ (C.id X)), hassoc,
          C.assoc μ, C.assoc (C.tensorMap (C.id X) μ)]
    | succ m =>
      intro i j hlt
      by_cases hj : j.val = m + 2
      · by_cases hi : i.val = m + 1
        · rw [innerMulFace_last μ m i hi, innerMulFace_last μ (m + 1) j hj,
              innerMulFace_last μ m ⟨j.val - 1, by have := j.isLt; omega⟩ (by dsimp only; omega),
              innerMulFace_lt μ (m + 1) ⟨i.val, by have := i.isLt; omega⟩ (by dsimp only; omega),
              innerMulFace_last μ m ⟨i.val, by have := i.isLt; omega⟩ (by dsimp only; omega)]
          let P := tensorPow C X (m + 1)
          have hnat1 : C.comp (C.α P X X).hom (C.tensorMap (C.id (C.tensor P X)) μ) =
              C.comp (C.tensorMap (C.id P) (C.tensorMap (C.id X) μ)) (C.α P X (C.tensor X X)).hom := by
            rw [← C.tensorMap_id P X, C.α_nat (C.id P) (C.id X) μ]
          have hL : C.comp (C.comp (C.tensorMap (C.id P) μ) (C.α P X X).hom)
              (C.comp (C.tensorMap (C.id (C.tensor P X)) μ) (C.α (C.tensor P X) X X).hom) =
              C.comp (C.tensorMap (C.id P) (C.comp μ (C.tensorMap (C.id X) μ)))
                (C.comp (C.α P X (C.tensor X X)).hom (C.α (C.tensor P X) X X).hom) := by
            rw [C.assoc, ← C.assoc (C.α P X X).hom, hnat1, ← C.assoc, ← C.assoc,
                ← C.tensorMap_comp, C.id_comp, C.assoc]
          have hnat2 : C.comp (C.α P X X).hom
              (C.tensorMap (C.tensorMap (C.id P) μ) (C.id X)) =
              C.comp (C.tensorMap (C.id P) (C.tensorMap μ (C.id X))) (C.α P (C.tensor X X) X).hom :=
            C.α_nat (C.id P) μ (C.id X)
          have hR : C.comp (C.comp (C.tensorMap (C.id P) μ) (C.α P X X).hom)
              (C.tensorMap (C.comp (C.tensorMap (C.id P) μ) (C.α P X X).hom) (C.id X)) =
              C.comp (C.tensorMap (C.id P) (C.comp μ (C.tensorMap μ (C.id X))))
                (C.comp (C.α P (C.tensor X X) X).hom (C.tensorMap (C.α P X X).hom (C.id X))) := by
            have htm : C.tensorMap (C.comp (C.tensorMap (C.id P) μ) (C.α P X X).hom) (C.id X) =
                C.comp (C.tensorMap (C.tensorMap (C.id P) μ) (C.id X))
                  (C.tensorMap (C.α P X X).hom (C.id X)) := by
              rw [← C.tensorMap_comp, C.id_comp]
            rw [htm, C.assoc, ← C.assoc (C.α P X X).hom, hnat2, ← C.assoc, ← C.assoc,
                ← C.tensorMap_comp, C.id_comp, C.assoc]
          change C.comp (C.comp (C.tensorMap (C.id P) μ) (C.α P X X).hom)
              (C.comp (C.tensorMap (C.id (C.tensor P X)) μ) (C.α (C.tensor P X) X X).hom) =
            C.comp (C.comp (C.tensorMap (C.id P) μ) (C.α P X X).hom)
              (C.tensorMap (C.comp (C.tensorMap (C.id P) μ) (C.α P X X).hom) (C.id X))
          have htm_ass : C.tensorMap (C.id P) (C.comp μ (C.comp (C.tensorMap (C.id X) μ) (C.α X X X).hom)) =
              C.comp (C.tensorMap (C.id P) (C.comp μ (C.tensorMap (C.id X) μ)))
                (C.tensorMap (C.id P) (C.α X X X).hom) := by
            rw [← C.tensorMap_comp, C.id_comp, C.assoc]
          rw [hL, hR, ← C.pentagon P X X X, hassoc, htm_ass, C.assoc]
        · have hilt : i.val < m + 1 := by have := i.isLt; omega
          rw [innerMulFace_lt μ m i hilt, innerMulFace_last μ (m + 1) j hj,
              innerMulFace_last μ m ⟨j.val - 1, by have := j.isLt; omega⟩ (by dsimp only; omega),
              innerMulFace_lt μ (m + 1) ⟨i.val, by have := i.isLt; omega⟩ (by dsimp only; omega),
              innerMulFace_lt μ m ⟨i.val, by have := i.isLt; omega⟩ hilt]
          let f := innerMulFace μ (m + 1) ⟨i.val, hilt⟩
          change C.comp (C.tensorMap f (C.id X))
              (C.comp (C.tensorMap (C.id (tensorPow C X (m + 2))) μ) (C.α (tensorPow C X (m + 2)) X X).hom) =
            C.comp (C.comp (C.tensorMap (C.id (tensorPow C X (m + 1))) μ) (C.α (tensorPow C X (m + 1)) X X).hom)
              (C.tensorMap (C.tensorMap f (C.id X)) (C.id X))
          have hnat : C.comp (C.α (tensorPow C X (m + 1)) X X).hom (C.tensorMap (C.tensorMap f (C.id X)) (C.id X)) =
              C.comp (C.tensorMap f (C.id (C.tensor X X))) (C.α (tensorPow C X (m + 2)) X X).hom := by
            rw [← C.tensorMap_id X X, C.α_nat f (C.id X) (C.id X)]
          rw [C.assoc, hnat, ← C.assoc, ← C.tensorMap_comp, C.id_comp, C.comp_id,
              ← C.assoc, ← C.tensorMap_comp, C.comp_id, C.id_comp]
      · have hine : ¬ (i.val = m + 2) := by omega
        have hj1 : ¬ (j.val - 1 = m + 1) := by omega
        have hi1 : ¬ (i.val = m + 1) := by omega
        unfold innerMulFace
        simp only [hj1, hi1, hj, hine, ↓reduceDIte]
        change C.comp (C.tensorMap (innerMulFace μ (m + 1) ⟨i.val, _⟩) (C.id X))
            (C.tensorMap (innerMulFace μ (m + 2) ⟨j.val, _⟩) (C.id X)) =
          C.comp (C.tensorMap (innerMulFace μ (m + 1) ⟨j.val - 1, _⟩) (C.id X))
            (C.tensorMap (innerMulFace μ (m + 2) ⟨i.val, _⟩) (C.id X))
        rw [← C.tensorMap_comp, ← C.tensorMap_comp, C.id_comp,
            ih ⟨i.val, by have := i.isLt; omega⟩ ⟨j.val, by have := j.isLt; omega⟩ hlt]

private theorem augBarFaceLeft_innerMulFace {C : MonPreaddCat} (A : AugAlg C) :
    ∀ (n : Nat) (j : Fin (n + 1)),
      C.comp (augBarFaceLeft A n) (innerMulFace A.mul (n + 1) j) =
        if h : j.val = 0 then
          C.comp (augBarFaceLeft A n) (augBarFaceLeft A (n + 1))
        else
          C.comp (innerMulFace A.mul n ⟨j.val - 1, by have := j.isLt; omega⟩) (augBarFaceLeft A (n + 1)) := by
  intro n
  induction n with
  | zero =>
    intro j
    have hj0 : j.val = 0 := by have := j.isLt; omega
    simp only [hj0, ↓reduceDIte]
    dsimp only [augBarFaceLeft, innerMulFace, tensorPow]
    rw [C.assoc (C.lUnitor C.unit).hom, ← C.assoc (C.tensorMap (C.id C.unit) A.eps),
        ← lUnitor_inv_nat A.eps, ← C.assoc (C.lUnitor C.unit).hom, ← C.assoc (C.lUnitor C.unit).hom,
        (C.lUnitor C.unit).hom_inv, C.id_comp, ← C.assoc A.eps, A.eps_mul,
        C.assoc (C.lUnitor C.unit).hom, ← C.tensorMap_comp, C.comp_id]
    have hR : C.comp (C.tensorMap (C.id C.unit) A.eps)
        (C.tensorMap (C.comp (C.lUnitor C.unit).hom (C.tensorMap (C.id C.unit) A.eps)) (C.id A.obj)) =
        C.tensorMap (C.comp A.eps (C.lUnitor A.obj).hom) A.eps := by
      rw [← C.tensorMap_comp, C.id_comp, C.comp_id, C.lUnitor_nat A.eps]
    rw [C.assoc (C.lUnitor C.unit).hom, hR]
  | succ n ih =>
    intro j
    by_cases hj : j.val = n + 1
    · have hjne : ¬ (j.val = 0) := by omega
      simp only [hjne, ↓reduceDIte]
      cases n with
      | zero =>
        dsimp only [augBarFaceLeft, innerMulFace, tensorPow]
        simp only [hj, ↓reduceDIte]
        let f := C.comp (C.lUnitor C.unit).hom (C.tensorMap (C.id C.unit) A.eps)
        have h1 : C.comp (C.tensorMap f (C.id A.obj))
            (C.comp (C.tensorMap (C.id (C.tensor C.unit A.obj)) A.mul)
              (C.α (C.tensor C.unit A.obj) A.obj A.obj).hom) =
            C.comp (C.tensorMap (C.id C.unit) A.mul)
              (C.comp (C.α C.unit A.obj A.obj).hom
                (C.tensorMap (C.tensorMap f (C.id A.obj)) (C.id A.obj))) := by
          have hnat : C.comp (C.α C.unit A.obj A.obj).hom (C.tensorMap (C.tensorMap f (C.id A.obj)) (C.id A.obj)) =
              C.comp (C.tensorMap f (C.id (C.tensor A.obj A.obj))) (C.α (C.tensor C.unit A.obj) A.obj A.obj).hom := by
            rw [← C.tensorMap_id A.obj A.obj, C.α_nat f (C.id A.obj) (C.id A.obj)]
          rw [hnat, ← C.assoc, ← C.tensorMap_comp, C.id_comp, C.comp_id,
              ← C.assoc, ← C.tensorMap_comp, C.comp_id, C.id_comp]
        have h2 : C.comp (C.lUnitor A.obj).inv (C.comp A.mul (C.tensorMap (C.lUnitor A.obj).hom (C.id A.obj))) =
            C.comp (C.tensorMap (C.id C.unit) A.mul) (C.α C.unit A.obj A.obj).hom := by
          rw [← lUnitor_tensor_hom A.obj A.obj, ← C.assoc A.mul,
              ← C.lUnitor_nat A.mul, ← C.assoc, ← C.assoc, (C.lUnitor A.obj).inv_hom, C.id_comp]
        change C.comp (C.tensorMap f (C.id A.obj))
            (C.comp (C.tensorMap (C.id (C.tensor C.unit A.obj)) A.mul)
              (C.α (C.tensor C.unit A.obj) A.obj A.obj).hom) =
          C.comp (C.comp (C.lUnitor A.obj).inv (C.comp A.mul (C.tensorMap (C.lUnitor A.obj).hom (C.id A.obj))))
            (C.tensorMap (C.tensorMap f (C.id A.obj)) (C.id A.obj))
        rw [h1, h2, C.assoc]
      | succ m =>
        rw [innerMulFace_last A.mul (m + 1) j hj,
            innerMulFace_last A.mul m ⟨j.val - 1, by have := j.isLt; omega⟩ (by dsimp only; omega)]
        let f := augBarFaceLeft A (m + 1)
        change C.comp (C.tensorMap f (C.id A.obj))
            (C.comp (C.tensorMap (C.id (tensorPow C A.obj (m + 2))) A.mul)
              (C.α (tensorPow C A.obj (m + 2)) A.obj A.obj).hom) =
          C.comp (C.comp (C.tensorMap (C.id (tensorPow C A.obj (m + 1))) A.mul)
              (C.α (tensorPow C A.obj (m + 1)) A.obj A.obj).hom)
            (C.tensorMap (C.tensorMap f (C.id A.obj)) (C.id A.obj))
        have hnat : C.comp (C.α (tensorPow C A.obj (m + 1)) A.obj A.obj).hom
            (C.tensorMap (C.tensorMap f (C.id A.obj)) (C.id A.obj)) =
            C.comp (C.tensorMap f (C.id (C.tensor A.obj A.obj)))
              (C.α (tensorPow C A.obj (m + 2)) A.obj A.obj).hom := by
          rw [← C.tensorMap_id A.obj A.obj, C.α_nat f (C.id A.obj) (C.id A.obj)]
        rw [← C.assoc (C.tensorMap f (C.id A.obj)), ← C.tensorMap_comp, C.comp_id, C.id_comp,
            C.assoc (C.tensorMap (C.id (tensorPow C A.obj (m + 1))) A.mul), hnat,
            ← C.assoc (C.tensorMap (C.id (tensorPow C A.obj (m + 1))) A.mul),
            ← C.tensorMap_comp, C.id_comp, C.comp_id]
    · dsimp only [augBarFaceLeft, innerMulFace]
      simp only [hj, ↓reduceDIte]
      by_cases hj0 : j.val = 0
      · simp only [hj0, ↓reduceDIte]
        change C.comp (C.tensorMap (augBarFaceLeft A n) (C.id A.obj))
            (C.tensorMap (innerMulFace A.mul (n + 1) ⟨0, _⟩) (C.id A.obj)) =
          C.comp (C.tensorMap (augBarFaceLeft A n) (C.id A.obj))
            (C.tensorMap (augBarFaceLeft A (n + 1)) (C.id A.obj))
        rw [← C.tensorMap_comp, C.id_comp, ih ⟨0, Nat.zero_lt_succ n⟩]
        simp only [↓reduceDIte]
        rw [← C.tensorMap_comp, C.id_comp]
      · have hjm1ne : ¬ (j.val - 1 = n) := by omega
        simp only [hj0, ↓reduceDIte]
        cases n with
        | zero => have := j.isLt; omega
        | succ m =>
          dsimp only [innerMulFace]
          simp only [hjm1ne, ↓reduceDIte]
          change C.comp (C.tensorMap (augBarFaceLeft A (m + 1)) (C.id A.obj))
              (C.tensorMap (innerMulFace A.mul (m + 2) ⟨j.val, _⟩) (C.id A.obj)) =
            C.comp (C.tensorMap (innerMulFace A.mul (m + 1) ⟨j.val - 1, _⟩) (C.id A.obj))
              (C.tensorMap (augBarFaceLeft A (m + 2)) (C.id A.obj))
          rw [← C.tensorMap_comp, C.id_comp, ih ⟨j.val, by have := j.isLt; omega⟩]
          simp only [hj0, ↓reduceDIte]
          rw [← C.tensorMap_comp, C.id_comp]

private theorem augBarFaceRight_augBarFaceLeft {C : MonPreaddCat} (A : AugAlg C) (n : Nat) :
    C.comp (augBarFaceLeft A n) (augBarFaceRight A (n + 1)) =
      C.comp (augBarFaceRight A n) (augBarFaceLeft A (n + 1)) := by
  dsimp only [augBarFaceRight, augBarFaceLeft]
  change C.comp (augBarFaceLeft A n)
      (C.comp (C.rUnitor (tensorPow C A.obj (n + 1))).hom (C.tensorMap (C.id (tensorPow C A.obj (n + 1))) A.eps)) =
    C.comp (C.comp (C.rUnitor (tensorPow C A.obj n)).hom (C.tensorMap (C.id (tensorPow C A.obj n)) A.eps))
      (C.tensorMap (augBarFaceLeft A n) (C.id A.obj))
  rw [← C.assoc (augBarFaceLeft A n), ← C.rUnitor_nat (augBarFaceLeft A n),
      C.assoc (C.rUnitor (tensorPow C A.obj n)).hom, C.assoc (C.rUnitor (tensorPow C A.obj n)).hom,
      ← C.tensorMap_comp, ← C.tensorMap_comp, C.comp_id, C.id_comp, C.comp_id, C.id_comp]

private theorem augBarFaceRight_innerMulFace {C : MonPreaddCat} (A : AugAlg C) (n : Nat) (i : Fin (n + 1)) :
    C.comp (augBarFaceRight A n) (innerMulFace A.mul (n + 1) i) =
      if h : i.val = n then
        C.comp (augBarFaceRight A n) (augBarFaceRight A (n + 1))
      else
        C.comp (innerMulFace A.mul n ⟨i.val, by have := i.isLt; omega⟩) (augBarFaceRight A (n + 1)) := by
  by_cases hi : i.val = n
  · simp only [hi, ↓reduceDIte]
    cases n with
    | zero =>
      dsimp only [augBarFaceRight, innerMulFace, tensorPow]
      rw [← lUnitor_unit_eq_rUnitor_unit C, C.assoc (C.lUnitor C.unit).hom,
          ← C.assoc (C.tensorMap (C.id C.unit) A.eps), ← lUnitor_inv_nat A.eps,
          ← C.assoc (C.lUnitor C.unit).hom, ← C.assoc (C.lUnitor C.unit).hom,
          (C.lUnitor C.unit).hom_inv, C.id_comp,
          ← C.assoc A.eps, A.eps_mul, C.assoc (C.lUnitor C.unit).hom,
          ← C.tensorMap_comp, C.comp_id]
      have hR : C.comp (C.lUnitor C.unit).hom
          (C.comp (C.tensorMap (C.id C.unit) A.eps)
            (C.comp (C.rUnitor (C.tensor C.unit A.obj)).hom
              (C.tensorMap (C.id (C.tensor C.unit A.obj)) A.eps))) =
          C.comp (C.lUnitor C.unit).hom (C.tensorMap (C.comp A.eps (C.lUnitor A.obj).hom) A.eps) := by
        rw [← C.assoc (C.tensorMap (C.id C.unit) A.eps),
            ← C.rUnitor_nat (C.tensorMap (C.id C.unit) A.eps),
            C.assoc (C.rUnitor (C.tensor C.unit C.unit)).hom, ← C.tensorMap_comp, C.comp_id,
            ← C.assoc (C.lUnitor C.unit).hom, lUnitor_unit_eq_rUnitor_unit C]
        have hrr : C.comp (C.rUnitor C.unit).hom (C.rUnitor (C.tensor C.unit C.unit)).hom =
            C.comp (C.rUnitor C.unit).hom (C.tensorMap (C.rUnitor C.unit).hom (C.id C.unit)) :=
          (C.rUnitor_nat (C.rUnitor C.unit).hom).symm
        rw [hrr, C.assoc (C.rUnitor C.unit).hom, ← C.tensorMap_comp, C.id_comp, C.id_comp,
            ← lUnitor_unit_eq_rUnitor_unit C, C.lUnitor_nat A.eps]
      rw [C.assoc (C.lUnitor C.unit).hom]
      exact hR.symm
    | succ m =>
      dsimp only [augBarFaceRight, innerMulFace, tensorPow]
      simp only [hi, ↓reduceDIte]
      let P := tensorPow C A.obj (m + 1)
      change C.comp (C.comp (C.rUnitor P).hom (C.tensorMap (C.id P) A.eps))
          (C.comp (C.tensorMap (C.id P) A.mul) (C.α P A.obj A.obj).hom) =
        C.comp (C.comp (C.rUnitor P).hom (C.tensorMap (C.id P) A.eps))
          (C.comp (C.rUnitor (C.tensor P A.obj)).hom (C.tensorMap (C.id (C.tensor P A.obj)) A.eps))
      have hL : C.comp (C.rUnitor P).hom
          (C.comp (C.tensorMap (C.id P) A.eps)
            (C.comp (C.tensorMap (C.id P) A.mul) (C.α P A.obj A.obj).hom)) =
          C.comp (C.rUnitor P).hom
            (C.comp (C.tensorMap (C.rUnitor P).hom (C.id C.unit))
              (C.tensorMap (C.tensorMap (C.id P) A.eps) A.eps)) := by
        have htm : C.tensorMap (C.id P) (C.comp (C.lUnitor C.unit).hom (C.tensorMap A.eps A.eps)) =
            C.comp (C.tensorMap (C.id P) (C.lUnitor C.unit).hom)
              (C.tensorMap (C.id P) (C.tensorMap A.eps A.eps)) := by
          rw [← C.tensorMap_comp, C.id_comp]
        rw [← C.assoc (C.tensorMap (C.id P) A.eps), ← C.tensorMap_comp, C.id_comp, A.eps_mul,
            htm, C.assoc (C.tensorMap (C.id P) (C.lUnitor C.unit).hom),
            ← C.α_nat (C.id P) A.eps A.eps,
            ← C.assoc (C.tensorMap (C.id P) (C.lUnitor C.unit).hom), C.triangle P C.unit]
      have hR : C.comp (C.rUnitor P).hom
          (C.comp (C.tensorMap (C.id P) A.eps)
            (C.comp (C.rUnitor (C.tensor P A.obj)).hom (C.tensorMap (C.id (C.tensor P A.obj)) A.eps))) =
          C.comp (C.rUnitor P).hom
            (C.comp (C.tensorMap (C.rUnitor P).hom (C.id C.unit))
              (C.tensorMap (C.tensorMap (C.id P) A.eps) A.eps)) := by
        rw [← C.assoc (C.tensorMap (C.id P) A.eps), ← C.rUnitor_nat (C.tensorMap (C.id P) A.eps),
            C.assoc (C.rUnitor (C.tensor P C.unit)).hom, ← C.tensorMap_comp, C.comp_id,
            ← C.assoc (C.rUnitor P).hom, ← C.rUnitor_nat (C.rUnitor P).hom, C.assoc, C.id_comp]
      rw [C.assoc (C.rUnitor P).hom, C.assoc (C.rUnitor P).hom, hL, hR]
  · simp only [hi, ↓reduceDIte]
    cases n with
    | zero => have := i.isLt; omega
    | succ m =>
      dsimp only [augBarFaceRight, innerMulFace]
      simp only [hi, ↓reduceDIte]
      let f := innerMulFace A.mul (m + 1) ⟨i.val, by have := i.isLt; omega⟩
      change C.comp (C.comp (C.rUnitor (tensorPow C A.obj (m + 1))).hom (C.tensorMap (C.id (tensorPow C A.obj (m + 1))) A.eps))
          (C.tensorMap f (C.id A.obj)) =
        C.comp f (C.comp (C.rUnitor (tensorPow C A.obj (m + 2))).hom (C.tensorMap (C.id (tensorPow C A.obj (m + 2))) A.eps))
      rw [← C.assoc f, ← C.rUnitor_nat f,
          C.assoc (C.rUnitor (tensorPow C A.obj (m + 1))).hom, C.assoc (C.rUnitor (tensorPow C A.obj (m + 1))).hom,
          ← C.tensorMap_comp, ← C.tensorMap_comp, C.id_comp, C.comp_id, C.comp_id, C.id_comp]

private theorem twoSidedBarFace_comp {C : MonPreaddCat} (A : AugAlg C)
    (n : Nat) (i : Fin (n + 2)) (j : Fin (n + 3)) (hlt : i.val < j.val) :
    C.comp (twoSidedBarFace A n i) (twoSidedBarFace A (n + 1) j) =
      C.comp (twoSidedBarFace A n ⟨j.val - 1, by have := j.isLt; omega⟩)
        (twoSidedBarFace A (n + 1) ⟨i.val, by have := i.isLt; omega⟩) := by
  have hiLt := i.isLt
  have hjLt := j.isLt
  by_cases hi0 : i.val = 0
  · by_cases hj1 : j.val = 1
    · dsimp only [twoSidedBarFace]
      have hj0 : ¬ (j.val = 0) := by omega
      have hjlast : ¬ (j.val = n + 2) := by omega
      have hjm1_0 : j.val - 1 = 0 := by omega
      simp only [hi0, hj0, hjlast, hjm1_0, ↓reduceDIte]
      have h := augBarFaceLeft_innerMulFace A n ⟨0, Nat.zero_lt_succ n⟩
      simp only [↓reduceDIte] at h
      exact h
    · dsimp only [twoSidedBarFace]
      have hj0 : ¬ (j.val = 0) := by omega
      have hjm1_0 : ¬ (j.val - 1 = 0) := by omega
      simp only [hi0, hj0, hjm1_0, ↓reduceDIte]
      by_cases hjlast : j.val = n + 2
      · have h2 : n + 2 - 1 = n + 1 := by omega
        simp only [hjlast, h2, ↓reduceDIte]
        exact augBarFaceRight_augBarFaceLeft A n
      · have hjm1_last : ¬ (j.val - 1 = n + 1) := by omega
        simp only [hjlast, hjm1_last, ↓reduceDIte]
        have h := augBarFaceLeft_innerMulFace A n ⟨j.val - 1, by omega⟩
        simp only [hjm1_0, ↓reduceDIte] at h
        exact h
  · by_cases hilast : i.val = n + 1
    · have hjlast : j.val = n + 2 := by omega
      dsimp only [twoSidedBarFace]
      have h1 : ¬ (n + 1 = 0) := by omega
      have h2 : ¬ (n + 2 = 0) := by omega
      have h4 : n + 2 - 1 = n + 1 := by omega
      have h5 : ¬ (n + 1 = n + 2) := by omega
      simp only [hilast, hjlast, h1, h2, h4, h5, ↓reduceDIte]
      have h := augBarFaceRight_innerMulFace A n ⟨n, Nat.lt_succ_self n⟩
      simp only [↓reduceDIte] at h
      have hfin : (⟨n + 1 - 1, by omega⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp only; omega)
      rw [hfin]
      exact h.symm
    · dsimp only [twoSidedBarFace]
      have hj0 : ¬ (j.val = 0) := by omega
      have hi_not_last2 : ¬ (i.val = n + 2) := by omega
      have hjm1_0 : ¬ (j.val - 1 = 0) := by omega
      simp only [hi0, hj0, hilast, hi_not_last2, hjm1_0, ↓reduceDIte]
      by_cases hjlast : j.val = n + 2
      · have h4 : n + 2 - 1 = n + 1 := by omega
        simp only [hjlast, h4, ↓reduceDIte]
        have h := augBarFaceRight_innerMulFace A n ⟨i.val - 1, by omega⟩
        have hine : ¬ (i.val - 1 = n) := by omega
        simp only [hine, ↓reduceDIte] at h
        exact h.symm
      · have hjm1_last : ¬ (j.val - 1 = n + 1) := by omega
        simp only [hjlast, hjm1_last, ↓reduceDIte]
        exact innerMulFace_comp A.mul A.mul_assoc n ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ (by dsimp only; omega)

private theorem twoSidedBarDiff_sq_zero {C : MonPreaddCat} (A : AugAlg C) (n : Nat) :
    C.comp (twoSidedBarDiff A n) (twoSidedBarDiff A (n + 1)) =
      C.zero (tensorPow C A.obj (n + 2)) (tensorPow C A.obj n) := by
  dsimp only [twoSidedBarDiff]
  rw [comp_homSum_left]
  have h1 : homSum (n + 2) (fun i => C.comp (signHom i.val (twoSidedBarFace A n i))
      (homSum (n + 3) (fun j => signHom j.val (twoSidedBarFace A (n + 1) j)))) =
    homSum (n + 2) (fun i => homSum (n + 3) (fun j =>
      signHom (i.val + j.val) (C.comp (twoSidedBarFace A n i) (twoSidedBarFace A (n + 1) j)))) := by
    apply homSum_congr; intro i
    rw [comp_homSum_right]
    apply homSum_congr; intro j
    rw [signHom_comp_left, signHom_comp_right, ← signHom_add_idx]
  rw [h1]
  exact homSum_pair_cancel (n + 2)
    (fun i j => C.comp (twoSidedBarFace A n i) (twoSidedBarFace A (n + 1) j))
    (fun i j hlt => twoSidedBarFace_comp A n i j hlt)

private theorem oneSidedBarAug_coaug {C : MonPreaddCat} (A : AugAlg C) :
    C.comp (oneSidedBarAug A) (oneSidedBarCoaug A) = C.id C.unit := by
  dsimp only [oneSidedBarAug, oneSidedBarCoaug, augBarFaceLeft, tensorPow]
  rw [C.assoc (C.lUnitor C.unit).hom, ← C.assoc (C.tensorMap (C.id C.unit) A.eps),
      ← lUnitor_inv_nat A.eps, ← C.assoc (C.lUnitor C.unit).hom, ← C.assoc (C.lUnitor C.unit).hom,
      (C.lUnitor C.unit).hom_inv, C.id_comp, A.eps_eta]

private theorem innerMulFace_last_eta {C : MonPreaddCat} (A : AugAlg C) (n : Nat) :
    C.comp (innerMulFace A.mul (n + 1) ⟨n, Nat.lt_succ_self n⟩)
      (C.comp (C.tensorMap (C.id (tensorPow C A.obj (n + 1))) A.eta)
        (C.rUnitor (tensorPow C A.obj (n + 1))).inv) =
      C.id (tensorPow C A.obj (n + 1)) := by
  cases n with
  | zero =>
    dsimp only [innerMulFace, tensorPow]
    have h1 : C.comp (C.tensorMap (C.lUnitor A.obj).hom (C.id A.obj))
        (C.comp (C.tensorMap (C.id (C.tensor C.unit A.obj)) A.eta)
          (C.rUnitor (C.tensor C.unit A.obj)).inv) =
        C.comp (C.tensorMap (C.id A.obj) A.eta)
          (C.comp (C.rUnitor A.obj).inv (C.lUnitor A.obj).hom) := by
      rw [← C.assoc, ← C.tensorMap_comp, C.comp_id, C.id_comp,
          rUnitor_inv_nat (C.lUnitor A.obj).hom, ← C.assoc,
          ← C.tensorMap_comp, C.id_comp, C.comp_id]
    rw [C.assoc (C.lUnitor A.obj).inv, C.assoc A.mul, h1, ← C.assoc A.mul,
        A.mul_eta_right, ← C.assoc (C.rUnitor A.obj).hom, (C.rUnitor A.obj).hom_inv,
        C.id_comp, (C.lUnitor A.obj).inv_hom]
  | succ m =>
    dsimp only [innerMulFace, tensorPow]
    simp only [↓reduceDIte]
    let P := tensorPow C A.obj (m + 1)
    change C.comp (C.comp (C.tensorMap (C.id P) A.mul) (C.α P A.obj A.obj).hom)
        (C.comp (C.tensorMap (C.id (C.tensor P A.obj)) A.eta) (C.rUnitor (C.tensor P A.obj)).inv) =
      C.id (C.tensor P A.obj)
    rw [C.assoc, ← C.assoc (C.α P A.obj A.obj).hom, ← C.tensorMap_id P A.obj,
        C.α_nat (C.id P) (C.id A.obj) A.eta, C.assoc,
        ← C.assoc (C.tensorMap (C.id P) A.mul), ← C.tensorMap_comp, C.id_comp,
        A.mul_eta_right, ← C.assoc, rUnitor_tensor_hom P A.obj,
        (C.rUnitor (C.tensor P A.obj)).hom_inv, C.tensorMap_id]

private theorem oneSidedBarFace_eta_comm {C : MonPreaddCat} (A : AugAlg C)
    (n : Nat) (i : Fin (n + 2)) :
    C.comp (oneSidedBarFace A (n + 2) ⟨i.val, by have := i.isLt; omega⟩)
      (C.comp (C.tensorMap (C.id (tensorPow C A.obj (n + 2))) A.eta)
        (C.rUnitor (tensorPow C A.obj (n + 2))).inv) =
    C.comp (C.comp (C.tensorMap (C.id (tensorPow C A.obj (n + 1))) A.eta)
      (C.rUnitor (tensorPow C A.obj (n + 1))).inv)
      (oneSidedBarFace A (n + 1) i) := by
  let f := oneSidedBarFace A (n + 1) i
  have hface : oneSidedBarFace A (n + 2) ⟨i.val, by have := i.isLt; omega⟩ = C.tensorMap f (C.id A.obj) := by
    dsimp only [f, oneSidedBarFace]
    by_cases hi0 : i.val = 0
    · simp only [hi0, ↓reduceDIte, augBarFaceLeft]; rfl
    · have hine : ¬ (i.val - 1 = n + 1) := by have := i.isLt; omega
      simp only [hi0, ↓reduceDIte]
      dsimp only [innerMulFace]
      simp only [hine, ↓reduceDIte]; rfl
  rw [hface]
  change C.comp (C.tensorMap f (C.id A.obj))
      (C.comp (C.tensorMap (C.id (tensorPow C A.obj (n + 2))) A.eta)
        (C.rUnitor (tensorPow C A.obj (n + 2))).inv) =
    C.comp (C.comp (C.tensorMap (C.id (tensorPow C A.obj (n + 1))) A.eta)
      (C.rUnitor (tensorPow C A.obj (n + 1))).inv) f
  rw [← C.assoc, ← C.tensorMap_comp, C.comp_id, C.id_comp,
      C.assoc, rUnitor_inv_nat f, ← C.assoc, ← C.tensorMap_comp, C.id_comp, C.comp_id]

private theorem oneSidedBarDiff_homotopy_zero {C : MonPreaddCat} (A : AugAlg C) :
    C.comp (oneSidedBarDiff A 0) (oneSidedBarHomotopy A 0) =
      C.add (C.id (tensorPow C A.obj 1))
        (C.neg (C.comp (oneSidedBarCoaug A) (oneSidedBarAug A))) := by
  dsimp only [oneSidedBarDiff, oneSidedBarHomotopy, homSum]
  rw [C.zero_add, signHom_zero, signHom_succ, signHom_zero, signHom_succ, signHom_zero]
  rw [C.comp_add_left, comp_neg_right, comp_neg_left, comp_neg_right, neg_neg_hom, C.add_comm]
  congr 1
  · dsimp only [oneSidedBarFace]
    have hne : ¬ ((1 : Nat) = 0) := by omega
    simp only [hne, ↓reduceDIte]
    exact innerMulFace_last_eta A 0
  · congr 1
    dsimp only [oneSidedBarFace, oneSidedBarCoaug, oneSidedBarAug, augBarFaceLeft, tensorPow]
    simp only [↓reduceDIte]
    let g := C.comp (C.lUnitor C.unit).hom (C.tensorMap (C.id C.unit) A.eps)
    change C.comp (C.tensorMap g (C.id A.obj))
        (C.comp (C.tensorMap (C.id (C.tensor C.unit A.obj)) A.eta) (C.rUnitor (C.tensor C.unit A.obj)).inv) =
      C.comp (C.comp (C.lUnitor A.obj).inv A.eta) g
    rw [← C.assoc, ← C.tensorMap_comp, C.comp_id, C.id_comp]
    have htm : C.tensorMap g A.eta = C.comp (C.tensorMap (C.id C.unit) A.eta) (C.tensorMap g (C.id C.unit)) := by
      rw [← C.tensorMap_comp, C.id_comp, C.comp_id]
    rw [htm, C.assoc, ← rUnitor_inv_nat g, ← C.assoc (C.tensorMap (C.id C.unit) A.eta),
        ← lUnitor_unit_inv_eq_rUnitor_unit_inv C, ← lUnitor_inv_nat A.eta]

private theorem oneSidedBarDiff_homotopy_succ {C : MonPreaddCat} (A : AugAlg C) (n : Nat) :
    C.add (C.comp (oneSidedBarDiff A (n + 1)) (oneSidedBarHomotopy A (n + 1)))
          (C.comp (oneSidedBarHomotopy A n) (oneSidedBarDiff A n)) =
      C.id (tensorPow C A.obj (n + 2)) := by
  let s : (k : Nat) → C.Hom (tensorPow C A.obj (k + 1)) (tensorPow C A.obj (k + 2)) :=
    fun k => C.comp (C.tensorMap (C.id (tensorPow C A.obj (k + 1))) A.eta)
      (C.rUnitor (tensorPow C A.obj (k + 1))).inv
  dsimp only [oneSidedBarDiff, oneSidedBarHomotopy]
  change C.add (C.comp (C.add (homSum (n + 2) (fun i => signHom i.val (oneSidedBarFace A (n + 2) ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)))
                              (signHom (n + 2) (oneSidedBarFace A (n + 2) ⟨n + 2, Nat.lt_succ_self (n + 2)⟩)))
                  (signHom (n + 2) (s (n + 1))))
               (C.comp (signHom (n + 1) (s n))
                  (homSum (n + 2) (fun i => signHom i.val (oneSidedBarFace A (n + 1) i)))) = _
  rw [C.comp_add_left]
  have hlast_sign : C.comp (signHom (n + 2) (oneSidedBarFace A (n + 2) ⟨n + 2, Nat.lt_succ_self (n + 2)⟩))
      (signHom (n + 2) (s (n + 1))) =
      C.id (tensorPow C A.obj (n + 2)) := by
    rw [signHom_comp_right, signHom_comp_left, ← signHom_add_idx]
    have heven : ((n + 2) + (n + 2)) % 2 = 0 := by omega
    unfold signHom
    simp only [heven, ↓reduceIte]
    dsimp only [oneSidedBarFace, s]
    have hne : ¬ (n + 2 = 0) := by omega
    simp only [hne, ↓reduceDIte]
    exact innerMulFace_last_eta A (n + 1)
  rw [hlast_sign]
  have hcancel :
      C.comp (homSum (n + 2) (fun i => signHom i.val (oneSidedBarFace A (n + 2) ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)))
        (signHom (n + 2) (s (n + 1))) =
      C.neg (C.comp (signHom (n + 1) (s n))
        (homSum (n + 2) (fun i => signHom i.val (oneSidedBarFace A (n + 1) i)))) := by
    rw [signHom_comp_right, signHom_comp_left, signHom_succ (n + 1)]
    congr 2
    rw [comp_homSum_left, comp_homSum_right]
    apply homSum_congr
    intro i
    rw [signHom_comp_left, signHom_comp_right]
    congr 1
    exact oneSidedBarFace_eta_comm A n i
  rw [hcancel, C.add_comm (C.neg _) (C.id _), C.add_assoc, neg_add_hom, add_zero_hom]

/-! ## 3. Part 2: Reduced Bar, Reduced Cobar, & Planar Twisting Adjunction -/

private theorem barDiff_sq_zero {C : MonPreaddCat} (A : NonUnitalAlg C) (n : Nat) :
    C.comp (barDiff A n) (barDiff A (n + 1)) =
      C.zero (tensorPow C A.obj (n + 2)) (tensorPow C A.obj n) := by
  dsimp only [barDiff]
  rw [comp_homSum_left]
  have h1 : homSum n (fun i => C.comp (signHom i.val (innerMulFace A.mul n i))
      (homSum (n + 1) (fun j => signHom j.val (innerMulFace A.mul (n + 1) j)))) =
    homSum n (fun i => homSum (n + 1) (fun j =>
      signHom (i.val + j.val) (C.comp (innerMulFace A.mul n i) (innerMulFace A.mul (n + 1) j)))) := by
    apply homSum_congr; intro i
    rw [comp_homSum_right]
    apply homSum_congr; intro j
    rw [signHom_comp_left, signHom_comp_right, ← signHom_add_idx]
  rw [h1]
  exact homSum_pair_cancel n
    (fun i j => C.comp (innerMulFace A.mul n i) (innerMulFace A.mul (n + 1) j))
    (fun i j hlt => innerMulFace_comp A.mul A.mul_assoc n i j hlt)

private theorem pentagon_inv {C : MonPreaddCat} (W X Y Z : C.Obj) :
    C.comp (C.tensorMap (C.α W X Y).inv (C.id Z))
      (C.comp (C.α W (C.tensor X Y) Z).inv (C.tensorMap (C.id W) (C.α X Y Z).inv)) =
    C.comp (C.α (C.tensor W X) Y Z).inv (C.α W X (C.tensor Y Z)).inv := by
  have hp := C.pentagon W X Y Z
  have h1 := congrArg (fun u =>
    C.comp (C.tensorMap (C.α W X Y).inv (C.id Z))
      (C.comp (C.α W (C.tensor X Y) Z).inv
        (C.comp (C.tensorMap (C.id W) (C.α X Y Z).inv)
          (C.comp u (C.comp (C.α (C.tensor W X) Y Z).inv (C.α W X (C.tensor Y Z)).inv))))) hp
  rw [← C.assoc (C.tensorMap (C.id W) (C.α X Y Z).inv),
      ← C.assoc (C.tensorMap (C.id W) (C.α X Y Z).inv),
      ← C.tensorMap_comp, C.id_comp, (C.α X Y Z).inv_hom, C.tensorMap_id, C.id_comp,
      ← C.assoc (C.α W (C.tensor X Y) Z).inv, ← C.assoc (C.α W (C.tensor X Y) Z).inv,
      (C.α W (C.tensor X Y) Z).inv_hom, C.id_comp,
      ← C.assoc (C.tensorMap (C.α W X Y).inv (C.id Z)),
      ← C.tensorMap_comp, (C.α W X Y).inv_hom, C.id_comp, C.tensorMap_id, C.id_comp] at h1
  rw [C.assoc (C.α W X (C.tensor Y Z)).hom, ← C.assoc (C.α (C.tensor W X) Y Z).hom,
      (C.α (C.tensor W X) Y Z).hom_inv, C.id_comp, (C.α W X (C.tensor Y Z)).hom_inv,
      C.comp_id] at h1
  exact h1.symm

private theorem deconcat_coassoc {C : MonPreaddCat} (X : C.Obj) (p q r : Nat) :
    C.comp (C.α (tensorPow C X p) (tensorPow C X q) (tensorPow C X r)).hom
      (C.comp (C.tensorMap (deconcat C X p q) (C.id (tensorPow C X r)))
        (deconcat C X (p + q) r)) =
    C.comp (C.tensorMap (C.id (tensorPow C X p)) (deconcat C X q r))
      (C.comp (deconcat C X p (q + r)) (tensorPowEq C X (Nat.add_assoc p q r))) := by
  induction r with
  | zero =>
    dsimp only [deconcat, tensorPow]
    rw [tensorPowEq_rfl, C.comp_id, ← rUnitor_inv_nat (deconcat C X p q)]
    have htri : C.comp (C.α (tensorPow C X p) (tensorPow C X q) C.unit).hom
        (C.rUnitor (C.tensor (tensorPow C X p) (tensorPow C X q))).inv =
        C.tensorMap (C.id (tensorPow C X p)) (C.rUnitor (tensorPow C X q)).inv := by
      have h := rUnitor_tensor_hom (tensorPow C X p) (tensorPow C X q)
      have h1 := congrArg (fun u => C.comp (C.tensorMap (C.id (tensorPow C X p)) (C.rUnitor (tensorPow C X q)).inv)
          (C.comp u (C.rUnitor (C.tensor (tensorPow C X p) (tensorPow C X q))).inv)) h
      rw [← C.assoc (C.tensorMap (C.id (tensorPow C X p)) (C.rUnitor (tensorPow C X q)).inv),
          ← C.assoc (C.tensorMap (C.id (tensorPow C X p)) (C.rUnitor (tensorPow C X q)).inv),
          ← C.tensorMap_comp, C.id_comp, (C.rUnitor _).inv_hom, C.tensorMap_id,
          C.id_comp, (C.rUnitor _).hom_inv, C.comp_id] at h1
      exact h1
    rw [← C.assoc, htri]; rfl
  | succ r ih =>
    dsimp only [deconcat, tensorPow]
    let P := tensorPow C X p
    let Q := tensorPow C X q
    let R := tensorPow C X r
    have h1 : C.comp (C.tensorMap (deconcat C X p q) (C.id (C.tensor R X)))
        (C.comp (C.α (tensorPow C X (p + q)) R X).hom
          (C.tensorMap (deconcat C X (p + q) r) (C.id X))) =
        C.comp (C.α (C.tensor P Q) R X).hom
          (C.tensorMap (C.comp (C.tensorMap (deconcat C X p q) (C.id R)) (deconcat C X (p + q) r)) (C.id X)) := by
      rw [← C.assoc, ← C.tensorMap_id R X, ← C.α_nat (deconcat C X p q) (C.id R) (C.id X),
          C.assoc, ← C.tensorMap_comp, C.id_comp]
    have htm_ih : C.tensorMap (C.comp (C.tensorMap (C.id P) (deconcat C X q r))
          (C.comp (deconcat C X p (q + r)) (tensorPowEq C X (Nat.add_assoc p q r)))) (C.id X) =
        C.comp (C.tensorMap (C.tensorMap (C.id P) (deconcat C X q r)) (C.id X))
          (C.comp (C.tensorMap (deconcat C X p (q + r)) (C.id X))
            (C.tensorMap (tensorPowEq C X (Nat.add_assoc p q r)) (C.id X))) := by
      rw [← C.tensorMap_comp, C.id_comp, ← C.tensorMap_comp, C.id_comp]
    change C.comp (C.α P Q (C.tensor R X)).hom
        (C.comp (C.tensorMap (deconcat C X p q) (C.id (C.tensor R X)))
          (C.comp (C.α (tensorPow C X (p + q)) R X).hom (C.tensorMap (deconcat C X (p + q) r) (C.id X)))) =
      C.comp (C.tensorMap (C.id P) (C.comp (C.α Q R X).hom (C.tensorMap (deconcat C X q r) (C.id X))))
        (C.comp (C.comp (C.α P (tensorPow C X (q + r)) X).hom (C.tensorMap (deconcat C X p (q + r)) (C.id X)))
          (tensorPowEq C X (congrArg Nat.succ (Nat.add_assoc p q r))))
    rw [h1, ← C.assoc, ← C.pentagon P Q R X, C.assoc, C.assoc,
        ← C.tensorMap_comp, C.id_comp,
        ih, htm_ih, ← C.assoc (C.α P (C.tensor Q R) X).hom,
        C.α_nat (C.id P) (deconcat C X q r) (C.id X),
        ← C.assoc (C.tensorMap (C.id P) (C.α Q R X).hom), ← C.assoc (C.tensorMap (C.id P) (C.α Q R X).hom),
        ← C.tensorMap_comp, C.id_comp, C.assoc (C.tensorMap (C.id P) _),
        ← C.assoc (C.α P (tensorPow C X (q + r)) X).hom,
        ← tensorPowEq_succ X (Nat.add_assoc p q r)]; rfl

private theorem deconcat_concat_inv {C : MonPreaddCat} (X : C.Obj) (p q : Nat) :
    C.comp (deconcat C X p q) (concat C X p q) = C.id (C.tensor (tensorPow C X p) (tensorPow C X q)) := by
  induction q with
  | zero => exact (C.rUnitor (tensorPow C X p)).inv_hom
  | succ q ih =>
    dsimp only [deconcat, concat, tensorPow]
    rw [C.assoc (C.α _ _ _).hom, ← C.assoc (C.tensorMap (deconcat C X p q) (C.id X)),
        ← C.tensorMap_comp, ih, C.id_comp, C.tensorMap_id, C.id_comp, (C.α _ _ _).hom_inv]

private theorem concat_deconcat_inv {C : MonPreaddCat} (X : C.Obj) (p q : Nat) :
    C.comp (concat C X p q) (deconcat C X p q) = C.id (tensorPow C X (p + q)) := by
  induction q with
  | zero => exact (C.rUnitor (tensorPow C X p)).hom_inv
  | succ q ih =>
    dsimp only [deconcat, concat, tensorPow]
    rw [C.assoc (C.tensorMap (concat C X p q) (C.id X)), ← C.assoc (C.α _ _ _).inv,
        (C.α _ _ _).inv_hom, C.id_comp, ← C.tensorMap_comp, ih, C.id_comp]
    exact C.tensorMap_id (tensorPow C X (p + q)) X

private theorem concat_assoc {C : MonPreaddCat} (X : C.Obj) (p q r : Nat) :
    C.comp (concat C X (p + q) r)
      (C.tensorMap (concat C X p q) (C.id (tensorPow C X r))) =
    C.comp (tensorPowEq C X (Nat.add_assoc p q r).symm)
      (C.comp (concat C X p (q + r))
        (C.comp (C.tensorMap (C.id (tensorPow C X p)) (concat C X q r))
          (C.α (tensorPow C X p) (tensorPow C X q) (tensorPow C X r)).hom)) := by
  have h := deconcat_coassoc X p q r
  let L := C.comp (concat C X (p + q) r) (C.tensorMap (concat C X p q) (C.id (tensorPow C X r)))
  let R := C.comp (tensorPowEq C X (Nat.add_assoc p q r).symm)
      (C.comp (concat C X p (q + r))
        (C.comp (C.tensorMap (C.id (tensorPow C X p)) (concat C X q r))
          (C.α (tensorPow C X p) (tensorPow C X q) (tensorPow C X r)).hom))
  let D := C.comp (C.tensorMap (deconcat C X p q) (C.id (tensorPow C X r))) (deconcat C X (p + q) r)
  have hLD : C.comp L D = C.id (tensorPow C X (p + q + r)) := by
    dsimp only [L, D]
    rw [C.assoc, ← C.assoc (C.tensorMap (concat C X p q) _), ← C.tensorMap_comp,
        concat_deconcat_inv, C.id_comp, C.tensorMap_id, C.id_comp, concat_deconcat_inv]
  have hRD : C.comp R D = C.id (tensorPow C X (p + q + r)) := by
    dsimp only [R, D]
    rw [C.assoc, C.assoc, C.assoc, h,
        ← C.assoc (C.tensorMap (C.id (tensorPow C X p)) (concat C X q r)),
        ← C.tensorMap_comp, C.id_comp, concat_deconcat_inv, C.tensorMap_id, C.id_comp,
        ← C.assoc (concat C X p (q + r)), concat_deconcat_inv, C.id_comp,
        tensorPowEq_comp, tensorPowEq_rfl]
  have hDL : C.comp D L = C.id _ := by
    dsimp only [L, D]
    rw [C.assoc (C.tensorMap (deconcat C X p q) _), ← C.assoc (deconcat C X (p + q) r),
        deconcat_concat_inv, C.id_comp, ← C.tensorMap_comp, deconcat_concat_inv,
        C.id_comp, C.tensorMap_id]
  have h1 : C.comp L (C.comp D L) = C.comp R (C.comp D L) := by
    rw [← C.assoc L, ← C.assoc R, hLD, hRD]
  rw [hDL, C.comp_id, C.comp_id] at h1
  exact h1

private theorem deconcat_innerMulFace_left {C : MonPreaddCat} {X : C.Obj}
    (μ : C.Hom (C.tensor X X) X) (p q : Nat) (i : Fin (p + 1)) :
    C.comp (deconcat C X (p + 1) (q + 1)) (innerMulFace μ (p + 1 + (q + 1)) ⟨i.val, by have := i.isLt; omega⟩) =
    C.comp (C.tensorMap (innerMulFace μ (p + 1) i) (C.id (tensorPow C X (q + 1))))
      (C.comp (deconcat C X (p + 2) (q + 1)) (tensorPowEq C X (by omega))) := by
  induction q with
  | zero =>
    rw [innerMulFace_lt μ p ⟨i.val, by have := i.isLt; omega⟩ (by have := i.isLt; dsimp only; omega)]
    change C.comp (C.comp (C.α (tensorPow C X (p + 1)) C.unit X).hom
          (C.tensorMap (C.rUnitor (tensorPow C X (p + 1))).inv (C.id X)))
        (C.tensorMap (innerMulFace μ (p + 1) i) (C.id X)) =
      C.comp (C.tensorMap (innerMulFace μ (p + 1) i) (C.id (C.tensor C.unit X)))
        (C.comp (C.comp (C.α (tensorPow C X (p + 2)) C.unit X).hom
          (C.tensorMap (C.rUnitor (tensorPow C X (p + 2))).inv (C.id X)))
          (C.id (C.tensor (tensorPow C X (p + 2)) X)))
    have htm : C.tensorMap (C.comp (C.tensorMap (innerMulFace μ (p + 1) i) (C.id C.unit))
          (C.rUnitor (tensorPow C X (p + 2))).inv) (C.id X) =
        C.comp (C.tensorMap (C.tensorMap (innerMulFace μ (p + 1) i) (C.id C.unit)) (C.id X))
          (C.tensorMap (C.rUnitor (tensorPow C X (p + 2))).inv (C.id X)) := by
      rw [← C.tensorMap_comp, C.id_comp]
    rw [C.comp_id, C.assoc (C.α _ _ _).hom, ← C.tensorMap_comp, C.id_comp,
        rUnitor_inv_nat (innerMulFace μ (p + 1) i), htm,
        ← C.assoc (C.α _ _ _).hom, C.α_nat (innerMulFace μ (p + 1) i) (C.id C.unit) (C.id X),
        C.assoc, C.tensorMap_id C.unit X]
  | succ q ih =>
    have hf := innerMulFace_lt μ (p + 1 + q) ⟨i.val, by have := i.isLt; omega⟩ (by have := i.isLt; dsimp only; omega)
    rw [show innerMulFace μ (p + 1 + (q + 1 + 1)) ⟨i.val, by have := i.isLt; omega⟩ =
        innerMulFace μ (p + 1 + q + 2) ⟨i.val, by have := i.isLt; omega⟩ from rfl, hf]
    change C.comp (C.comp (C.α (tensorPow C X (p + 1)) (tensorPow C X (q + 1)) X).hom
          (C.tensorMap (deconcat C X (p + 1) (q + 1)) (C.id X)))
        (C.tensorMap (innerMulFace μ (p + 1 + (q + 1)) ⟨i.val, by have := i.isLt; omega⟩) (C.id X)) =
      C.comp (C.tensorMap (innerMulFace μ (p + 1) i) (C.id (C.tensor (tensorPow C X (q + 1)) X)))
        (C.comp (C.comp (C.α (tensorPow C X (p + 2)) (tensorPow C X (q + 1)) X).hom
          (C.tensorMap (deconcat C X (p + 2) (q + 1)) (C.id X)))
          (tensorPowEq C X (show p + 1 + (q + 1 + 1) + 1 = p + 2 + (q + 1 + 1) by omega)))
    have htm_ih : C.tensorMap (C.comp (C.tensorMap (innerMulFace μ (p + 1) i) (C.id (tensorPow C X (q + 1))))
          (C.comp (deconcat C X (p + 2) (q + 1)) (tensorPowEq C X (show p + 1 + (q + 1) + 1 = p + 2 + (q + 1) by omega)))) (C.id X) =
        C.comp (C.tensorMap (C.tensorMap (innerMulFace μ (p + 1) i) (C.id (tensorPow C X (q + 1)))) (C.id X))
          (C.comp (C.tensorMap (deconcat C X (p + 2) (q + 1)) (C.id X))
            (C.tensorMap (tensorPowEq C X (show p + 1 + (q + 1) + 1 = p + 2 + (q + 1) by omega)) (C.id X))) := by
      rw [← C.tensorMap_comp, C.id_comp, ← C.tensorMap_comp, C.id_comp]
    rw [C.assoc (C.α _ _ _).hom, ← C.tensorMap_comp, C.id_comp, ih, htm_ih,
        ← C.assoc (C.α _ _ _).hom,
        C.α_nat (innerMulFace μ (p + 1) i) (C.id (tensorPow C X (q + 1))) (C.id X),
        C.assoc, C.tensorMap_id (tensorPow C X (q + 1)) X,
        ← C.assoc (C.α _ _ _).hom,
        ← tensorPowEq_succ X (show p + 1 + (q + 1) + 1 = p + 2 + (q + 1) by omega)]; rfl

private theorem deconcat_innerMulFace_right {C : MonPreaddCat} {X : C.Obj}
    (μ : C.Hom (C.tensor X X) X) (p q : Nat) (j : Fin (q + 1)) :
    C.comp (deconcat C X (p + 1) (q + 1))
      (innerMulFace μ (p + 1 + (q + 1)) ⟨p + 1 + j.val, by have := j.isLt; omega⟩) =
    C.comp (C.tensorMap (C.id (tensorPow C X (p + 1))) (innerMulFace μ (q + 1) j))
      (deconcat C X (p + 1) (q + 2)) := by
  induction q with
  | zero =>
    have hj0 : j.val = 0 := by have := j.isLt; omega
    rw [innerMulFace_last μ p ⟨p + 1 + j.val, by have := j.isLt; omega⟩ (by dsimp only; omega)]
    let P := tensorPow C X (p + 1)
    change C.comp (C.comp (C.α P C.unit X).hom (C.tensorMap (C.rUnitor P).inv (C.id X)))
        (C.comp (C.tensorMap (C.id P) μ) (C.α P X X).hom) =
      C.comp (C.tensorMap (C.id P) (C.comp (C.lUnitor X).inv (C.comp μ (C.tensorMap (C.lUnitor X).hom (C.id X)))))
        (C.comp (C.α P (C.tensor C.unit X) X).hom
          (C.tensorMap (C.comp (C.α P C.unit X).hom (C.tensorMap (C.rUnitor P).inv (C.id X))) (C.id X)))
    rw [tri_deconcat_unit P X, ← C.assoc (C.tensorMap (C.id P) (C.lUnitor X).inv), ← C.tensorMap_comp, C.id_comp]
    rw [C.α_nat (C.id P) (C.lUnitor X).inv (C.id X),
        ← C.assoc (C.tensorMap (C.id P) _), ← C.tensorMap_comp, C.id_comp,
        C.assoc (C.lUnitor X).inv, C.assoc μ, ← C.tensorMap_comp, (C.lUnitor X).hom_inv,
        C.id_comp, C.tensorMap_id, C.comp_id]
  | succ q ih =>
    by_cases hj : j.val = q + 1
    · have hf := innerMulFace_last μ (p + 1 + q) ⟨p + 1 + j.val, by have := j.isLt; omega⟩ (by dsimp only; omega)
      rw [show innerMulFace μ (p + 1 + (q + 1 + 1)) ⟨p + 1 + j.val, by have := j.isLt; omega⟩ =
          innerMulFace μ (p + 1 + q + 2) ⟨p + 1 + j.val, by have := j.isLt; omega⟩ from rfl, hf,
          innerMulFace_last μ q j hj]
      let P := tensorPow C X (p + 1)
      let Q := tensorPow C X (q + 1)
      change C.comp (C.comp (C.α P Q X).hom (C.tensorMap (deconcat C X (p + 1) (q + 1)) (C.id X)))
          (C.comp (C.tensorMap (C.id (tensorPow C X (p + 1 + (q + 1)))) μ) (C.α (tensorPow C X (p + 1 + (q + 1))) X X).hom) =
        C.comp (C.tensorMap (C.id P) (C.comp (C.tensorMap (C.id Q) μ) (C.α Q X X).hom))
          (C.comp (C.α P (C.tensor Q X) X).hom
            (C.tensorMap (C.comp (C.α P Q X).hom (C.tensorMap (deconcat C X (p + 1) (q + 1)) (C.id X))) (C.id X)))
      have h1 : C.comp (C.tensorMap (deconcat C X (p + 1) (q + 1)) (C.id X))
          (C.comp (C.tensorMap (C.id (tensorPow C X (p + 1 + (q + 1)))) μ)
            (C.α (tensorPow C X (p + 1 + (q + 1))) X X).hom) =
          C.comp (C.tensorMap (C.id (C.tensor P Q)) μ)
            (C.comp (C.α (C.tensor P Q) X X).hom
              (C.tensorMap (C.tensorMap (deconcat C X (p + 1) (q + 1)) (C.id X)) (C.id X))) := by
        have hnat : C.comp (C.α (C.tensor P Q) X X).hom
            (C.tensorMap (C.tensorMap (deconcat C X (p + 1) (q + 1)) (C.id X)) (C.id X)) =
            C.comp (C.tensorMap (deconcat C X (p + 1) (q + 1)) (C.id (C.tensor X X)))
              (C.α (tensorPow C X (p + 1 + (q + 1))) X X).hom := by
          rw [← C.tensorMap_id X X, C.α_nat (deconcat C X (p + 1) (q + 1)) (C.id X) (C.id X)]
        rw [hnat, ← C.assoc, ← C.tensorMap_comp, C.id_comp, C.comp_id,
            ← C.assoc, ← C.tensorMap_comp, C.comp_id, C.id_comp]
      have htmR : C.tensorMap (C.comp (C.α P Q X).hom (C.tensorMap (deconcat C X (p + 1) (q + 1)) (C.id X))) (C.id X) =
          C.comp (C.tensorMap (C.α P Q X).hom (C.id X))
            (C.tensorMap (C.tensorMap (deconcat C X (p + 1) (q + 1)) (C.id X)) (C.id X)) := by
        rw [← C.tensorMap_comp, C.id_comp]
      rw [C.assoc (C.α P Q X).hom, h1, ← C.assoc (C.α P Q X).hom,
          ← C.tensorMap_id P Q, C.α_nat (C.id P) (C.id Q) μ, C.assoc,
          ← C.assoc (C.α P Q (C.tensor X X)).hom, ← C.pentagon P Q X X,
          htmR, C.assoc, C.assoc,
          ← C.assoc (C.tensorMap (C.id P) (C.tensorMap (C.id Q) μ)),
          ← C.tensorMap_comp, C.id_comp]
    · have hjlt : j.val < q + 1 := by have := j.isLt; omega
      have hf := innerMulFace_lt μ (p + 1 + q) ⟨p + 1 + j.val, by have := j.isLt; omega⟩ (by dsimp only; omega)
      rw [show innerMulFace μ (p + 1 + (q + 1 + 1)) ⟨p + 1 + j.val, by have := j.isLt; omega⟩ =
          innerMulFace μ (p + 1 + q + 2) ⟨p + 1 + j.val, by have := j.isLt; omega⟩ from rfl, hf,
          innerMulFace_lt μ q j hjlt]
      change C.comp (C.comp (C.α (tensorPow C X (p + 1)) (tensorPow C X (q + 1)) X).hom
            (C.tensorMap (deconcat C X (p + 1) (q + 1)) (C.id X)))
          (C.tensorMap (innerMulFace μ (p + 1 + (q + 1)) ⟨p + 1 + j.val, by have := j.isLt; omega⟩) (C.id X)) =
        C.comp (C.tensorMap (C.id (tensorPow C X (p + 1))) (C.tensorMap (innerMulFace μ (q + 1) ⟨j.val, hjlt⟩) (C.id X)))
          (C.comp (C.α (tensorPow C X (p + 1)) (tensorPow C X (q + 2)) X).hom
            (C.tensorMap (deconcat C X (p + 1) (q + 2)) (C.id X)))
      have htm_ih : C.tensorMap (C.comp (C.tensorMap (C.id (tensorPow C X (p + 1))) (innerMulFace μ (q + 1) ⟨j.val, hjlt⟩))
            (deconcat C X (p + 1) (q + 2))) (C.id X) =
          C.comp (C.tensorMap (C.tensorMap (C.id (tensorPow C X (p + 1))) (innerMulFace μ (q + 1) ⟨j.val, hjlt⟩)) (C.id X))
            (C.tensorMap (deconcat C X (p + 1) (q + 2)) (C.id X)) := by
        rw [← C.tensorMap_comp, C.id_comp]
      rw [C.assoc (C.α _ _ _).hom, ← C.tensorMap_comp, C.id_comp, ih ⟨j.val, hjlt⟩,
          htm_ih, ← C.assoc (C.α _ _ _).hom,
          C.α_nat (C.id (tensorPow C X (p + 1))) (innerMulFace μ (q + 1) ⟨j.val, hjlt⟩) (C.id X),
          C.assoc]

private theorem barDiff_leibniz {C : MonPreaddCat} (A : NonUnitalAlg C) (p q : Nat) :
    C.comp (deconcat C A.obj (p + 1) (q + 1)) (barDiff A (p + 1 + (q + 1))) =
    C.add
      (C.comp (C.tensorMap (barDiff A (p + 1)) (C.id (tensorPow C A.obj (q + 1))))
        (C.comp (deconcat C A.obj (p + 2) (q + 1)) (tensorPowEq C A.obj (by omega))))
      (signHom (p + 1)
        (C.comp (C.tensorMap (C.id (tensorPow C A.obj (p + 1))) (barDiff A (q + 1)))
          (deconcat C A.obj (p + 1) (q + 2)))) := by
  dsimp only [barDiff]
  rw [comp_homSum_right, homSum_split (p + 1) (q + 1)]
  congr 1
  · rw [tensorMap_homSum_left, comp_homSum_left]
    apply homSum_congr
    intro i
    rw [signHom_comp_right, signHom_tensor_left, signHom_comp_left,
        deconcat_innerMulFace_left A.mul p q i]
  · rw [tensorMap_homSum_right, comp_homSum_left, signHom_homSum]
    apply homSum_congr
    intro j
    rw [signHom_comp_right, signHom_tensor_right, signHom_comp_left, ← signHom_add_idx,
        deconcat_innerMulFace_right A.mul p q j]

/-! ### Dual: Reduced Cobar Complex `Ω^•(K)` -/

private theorem innerComulCoface_comp {C : MonPreaddCat} {X : C.Obj}
    (Δ : C.Hom X (C.tensor X X))
    (hcoassoc : C.comp (C.α X X X).hom (C.comp (C.tensorMap Δ (C.id X)) Δ) =
      C.comp (C.tensorMap (C.id X) Δ) Δ) :
    ∀ (n : Nat) (i : Fin n) (j : Fin (n + 1)), (hlt : i.val < j.val) →
      C.comp (innerComulCoface Δ (n + 1) j) (innerComulCoface Δ n i) =
        C.comp (innerComulCoface Δ (n + 1) ⟨i.val, by have := i.isLt; omega⟩)
          (innerComulCoface Δ n ⟨j.val - 1, by have := j.isLt; omega⟩) := by
  intro n
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    cases n with
    | zero =>
      intro i j hlt
      have hi0 : i.val = 0 := by have := i.isLt; omega
      have hj1 : j.val = 1 := by have := j.isLt; omega
      have hne01 : ¬ ((0 : Nat) = 1) := by omega
      dsimp only [innerComulCoface, tensorPow]
      simp only [hj1, hi0, hne01, ↓reduceDIte]
      have hR : C.comp (C.tensorMap (C.comp (C.tensorMap (C.lUnitor X).inv (C.id X)) (C.comp Δ (C.lUnitor X).hom)) (C.id X))
          (C.comp (C.tensorMap (C.lUnitor X).inv (C.id X)) (C.comp Δ (C.lUnitor X).hom)) =
          C.comp (C.tensorMap (C.tensorMap (C.lUnitor X).inv (C.id X)) (C.id X))
            (C.comp (C.tensorMap Δ (C.id X)) (C.comp Δ (C.lUnitor X).hom)) := by
        have htm : C.tensorMap (C.comp (C.tensorMap (C.lUnitor X).inv (C.id X)) Δ) (C.id X) =
            C.comp (C.tensorMap (C.tensorMap (C.lUnitor X).inv (C.id X)) (C.id X))
              (C.tensorMap Δ (C.id X)) := by
          rw [← C.tensorMap_comp, C.id_comp]
        rw [← C.assoc, ← C.tensorMap_comp, C.id_comp, C.assoc (C.tensorMap (C.lUnitor X).inv (C.id X)),
            C.assoc Δ, (C.lUnitor X).hom_inv, C.comp_id, htm, C.assoc]
      have hL : C.comp (C.comp (C.α (C.tensor C.unit X) X X).inv (C.tensorMap (C.id (C.tensor C.unit X)) Δ))
          (C.comp (C.tensorMap (C.lUnitor X).inv (C.id X)) (C.comp Δ (C.lUnitor X).hom)) =
          C.comp (C.tensorMap (C.tensorMap (C.lUnitor X).inv (C.id X)) (C.id X))
            (C.comp (C.α X X X).inv (C.comp (C.tensorMap (C.id X) Δ) (C.comp Δ (C.lUnitor X).hom))) := by
        have hnat : C.comp (C.α (C.tensor C.unit X) X X).inv
            (C.tensorMap (C.lUnitor X).inv (C.id (C.tensor X X))) =
            C.comp (C.tensorMap (C.tensorMap (C.lUnitor X).inv (C.id X)) (C.id X)) (C.α X X X).inv := by
          rw [← C.tensorMap_id X X, α_inv_nat (C.lUnitor X).inv (C.id X) (C.id X)]
        have htm : C.tensorMap (C.lUnitor X).inv Δ =
            C.comp (C.tensorMap (C.lUnitor X).inv (C.id (C.tensor X X))) (C.tensorMap (C.id X) Δ) := by
          rw [← C.tensorMap_comp, C.comp_id, C.id_comp]
        rw [C.assoc, ← C.assoc (C.tensorMap (C.id (C.tensor C.unit X)) Δ),
            ← C.tensorMap_comp, C.id_comp, C.comp_id, htm,
            ← C.assoc (C.α (C.tensor C.unit X) X X).inv,
            ← C.assoc (C.α (C.tensor C.unit X) X X).inv,
            hnat, C.assoc, C.assoc]
      rw [hL, hR, ← C.assoc (C.tensorMap (C.id X) Δ), ← hcoassoc,
          ← C.assoc (C.α X X X).inv, ← C.assoc (C.α X X X).inv, (C.α X X X).inv_hom, C.id_comp, C.assoc]
    | succ m =>
      intro i j hlt
      by_cases hj : j.val = m + 2
      · by_cases hi : i.val = m + 1
        · rw [innerComulCoface_last Δ (m + 1) j hj, innerComulCoface_last Δ m i hi,
              innerComulCoface_lt Δ (m + 1) ⟨i.val, by have := i.isLt; omega⟩ (by dsimp only; omega),
              innerComulCoface_last Δ m ⟨i.val, by have := i.isLt; omega⟩ (by dsimp only; omega),
              innerComulCoface_last Δ m ⟨j.val - 1, by have := j.isLt; omega⟩ (by dsimp only; omega)]
          let P := tensorPow C X (m + 1)
          have hL : C.comp (C.comp (C.α (C.tensor P X) X X).inv (C.tensorMap (C.id (C.tensor P X)) Δ))
              (C.comp (C.α P X X).inv (C.tensorMap (C.id P) Δ)) =
              C.comp (C.comp (C.α (C.tensor P X) X X).inv (C.α P X (C.tensor X X)).inv)
                (C.tensorMap (C.id P) (C.comp (C.tensorMap (C.id X) Δ) Δ)) := by
            rw [C.assoc, ← C.assoc (C.tensorMap (C.id (C.tensor P X)) Δ),
                ← C.tensorMap_id P X, ← α_inv_nat (C.id P) (C.id X) Δ,
                C.assoc, ← C.tensorMap_comp, C.id_comp, ← C.assoc]
          have hR : C.comp (C.tensorMap (C.comp (C.α P X X).inv (C.tensorMap (C.id P) Δ)) (C.id X))
              (C.comp (C.α P X X).inv (C.tensorMap (C.id P) Δ)) =
              C.comp (C.comp (C.tensorMap (C.α P X X).inv (C.id X)) (C.α P (C.tensor X X) X).inv)
                (C.tensorMap (C.id P) (C.comp (C.tensorMap Δ (C.id X)) Δ)) := by
            have htm : C.tensorMap (C.comp (C.α P X X).inv (C.tensorMap (C.id P) Δ)) (C.id X) =
                C.comp (C.tensorMap (C.α P X X).inv (C.id X))
                  (C.tensorMap (C.tensorMap (C.id P) Δ) (C.id X)) := by
              rw [← C.tensorMap_comp, C.id_comp]
            rw [htm, C.assoc, ← C.assoc (C.tensorMap (C.tensorMap (C.id P) Δ) (C.id X)),
                ← α_inv_nat (C.id P) Δ (C.id X), C.assoc, ← C.tensorMap_comp, C.id_comp, ← C.assoc]
          change C.comp (C.comp (C.α (C.tensor P X) X X).inv (C.tensorMap (C.id (C.tensor P X)) Δ))
              (C.comp (C.α P X X).inv (C.tensorMap (C.id P) Δ)) =
            C.comp (C.tensorMap (C.comp (C.α P X X).inv (C.tensorMap (C.id P) Δ)) (C.id X))
              (C.comp (C.α P X X).inv (C.tensorMap (C.id P) Δ))
          have htm_co : C.tensorMap (C.id P) (C.comp (C.α X X X).hom (C.comp (C.tensorMap Δ (C.id X)) Δ)) =
              C.comp (C.tensorMap (C.id P) (C.α X X X).hom)
                (C.tensorMap (C.id P) (C.comp (C.tensorMap Δ (C.id X)) Δ)) := by
            rw [← C.tensorMap_comp, C.id_comp]
          rw [hL, hR, ← pentagon_inv P X X X, ← hcoassoc, htm_co,
              C.assoc, C.assoc, ← C.assoc (C.tensorMap (C.id P) (C.α X X X).inv),
              ← C.tensorMap_comp, C.id_comp, (C.α X X X).inv_hom, C.tensorMap_id, C.id_comp,
              ← C.assoc]
        · have hilt : i.val < m + 1 := by have := i.isLt; omega
          rw [innerComulCoface_last Δ (m + 1) j hj, innerComulCoface_lt Δ m i hilt,
              innerComulCoface_lt Δ (m + 1) ⟨i.val, by have := i.isLt; omega⟩ (by dsimp only; omega),
              innerComulCoface_lt Δ m ⟨i.val, by have := i.isLt; omega⟩ hilt,
              innerComulCoface_last Δ m ⟨j.val - 1, by have := j.isLt; omega⟩ (by dsimp only; omega)]
          let f := innerComulCoface Δ (m + 1) ⟨i.val, hilt⟩
          change C.comp (C.comp (C.α (tensorPow C X (m + 2)) X X).inv
              (C.tensorMap (C.id (tensorPow C X (m + 2))) Δ)) (C.tensorMap f (C.id X)) =
            C.comp (C.tensorMap (C.tensorMap f (C.id X)) (C.id X))
              (C.comp (C.α (tensorPow C X (m + 1)) X X).inv (C.tensorMap (C.id (tensorPow C X (m + 1))) Δ))
          have hnat : C.comp (C.α (tensorPow C X (m + 2)) X X).inv
              (C.tensorMap f (C.id (C.tensor X X))) =
              C.comp (C.tensorMap (C.tensorMap f (C.id X)) (C.id X))
                (C.α (tensorPow C X (m + 1)) X X).inv := by
            rw [← C.tensorMap_id X X, α_inv_nat f (C.id X) (C.id X)]
          have htm : C.tensorMap f Δ =
              C.comp (C.tensorMap f (C.id (C.tensor X X))) (C.tensorMap (C.id (tensorPow C X (m + 1))) Δ) := by
            rw [← C.tensorMap_comp, C.comp_id, C.id_comp]
          rw [C.assoc, ← C.tensorMap_comp, C.id_comp, C.comp_id, htm,
              ← C.assoc (C.α _ X X).inv, hnat, C.assoc]
      · have hjlt : j.val < m + 2 := by have := j.isLt; omega
        have hilt : i.val < m + 1 := by have := i.isLt; omega
        rw [innerComulCoface_lt Δ (m + 1) j hjlt, innerComulCoface_lt Δ m i hilt,
            innerComulCoface_lt Δ (m + 1) ⟨i.val, by have := i.isLt; omega⟩ (by dsimp only; omega),
            innerComulCoface_lt Δ m ⟨j.val - 1, by have := j.isLt; omega⟩ (by dsimp only; omega)]
        change C.comp (C.tensorMap (innerComulCoface Δ (m + 2) ⟨j.val, hjlt⟩) (C.id X))
            (C.tensorMap (innerComulCoface Δ (m + 1) ⟨i.val, hilt⟩) (C.id X)) =
          C.comp (C.tensorMap (innerComulCoface Δ (m + 2) ⟨i.val, by omega⟩) (C.id X))
            (C.tensorMap (innerComulCoface Δ (m + 1) ⟨j.val - 1, by omega⟩) (C.id X))
        rw [← C.tensorMap_comp, ← C.tensorMap_comp, C.id_comp,
            ih ⟨i.val, hilt⟩ ⟨j.val, hjlt⟩ hlt]

private theorem cobarDiff_sq_zero {C : MonPreaddCat} (K : NonCounitalCoalg C) (n : Nat) :
    C.comp (cobarDiff K (n + 1)) (cobarDiff K n) =
      C.zero (tensorPow C K.obj n) (tensorPow C K.obj (n + 2)) := by
  dsimp only [cobarDiff]
  rw [comp_homSum_left]
  have h1 : homSum (n + 1) (fun j => C.comp (signHom j.val (innerComulCoface K.comul (n + 1) j))
      (homSum n (fun i => signHom i.val (innerComulCoface K.comul n i)))) =
    homSum (n + 1) (fun j => homSum n (fun i =>
      signHom (i.val + j.val) (C.comp (innerComulCoface K.comul (n + 1) j) (innerComulCoface K.comul n i)))) := by
    apply homSum_congr; intro j
    rw [comp_homSum_right]
    apply homSum_congr; intro i
    rw [signHom_comp_left, signHom_comp_right, ← signHom_add_idx, Nat.add_comm j.val i.val]
  rw [h1, homSum_swap]
  exact homSum_pair_cancel n
    (fun i j => C.comp (innerComulCoface K.comul (n + 1) j) (innerComulCoface K.comul n i))
    (fun i j hlt => innerComulCoface_comp K.comul K.comul_coassoc n i j hlt)

private theorem innerComulCoface_concat_left {C : MonPreaddCat} {X : C.Obj}
    (Δ : C.Hom X (C.tensor X X)) (p q : Nat) (i : Fin (p + 1)) :
    C.comp (innerComulCoface Δ (p + 1 + (q + 1)) ⟨i.val, by have := i.isLt; omega⟩) (concat C X (p + 1) (q + 1)) =
    C.comp (tensorPowEq C X (by omega))
      (C.comp (concat C X (p + 2) (q + 1))
        (C.tensorMap (innerComulCoface Δ (p + 1) i) (C.id (tensorPow C X (q + 1))))) := by
  induction q with
  | zero =>
    rw [innerComulCoface_lt Δ p ⟨i.val, by have := i.isLt; omega⟩ (by have := i.isLt; dsimp only; omega)]
    change C.comp (C.tensorMap (innerComulCoface Δ (p + 1) i) (C.id X))
        (C.comp (C.tensorMap (C.rUnitor (tensorPow C X (p + 1))).hom (C.id X))
          (C.α (tensorPow C X (p + 1)) C.unit X).inv) =
      C.comp (C.id (C.tensor (tensorPow C X (p + 2)) X))
        (C.comp (C.comp (C.tensorMap (C.rUnitor (tensorPow C X (p + 2))).hom (C.id X))
          (C.α (tensorPow C X (p + 2)) C.unit X).inv)
          (C.tensorMap (innerComulCoface Δ (p + 1) i) (C.id (C.tensor C.unit X))))
    have htm : C.tensorMap (C.comp (C.rUnitor (tensorPow C X (p + 2))).hom
          (C.tensorMap (innerComulCoface Δ (p + 1) i) (C.id C.unit))) (C.id X) =
        C.comp (C.tensorMap (C.rUnitor (tensorPow C X (p + 2))).hom (C.id X))
          (C.tensorMap (C.tensorMap (innerComulCoface Δ (p + 1) i) (C.id C.unit)) (C.id X)) := by
      rw [← C.tensorMap_comp, C.id_comp]
    rw [C.id_comp, ← C.assoc, ← C.tensorMap_comp, C.id_comp,
        ← C.rUnitor_nat (innerComulCoface Δ (p + 1) i), htm, C.assoc,
        ← α_inv_nat (innerComulCoface Δ (p + 1) i) (C.id C.unit) (C.id X),
        C.tensorMap_id C.unit X, ← C.assoc]
  | succ q ih =>
    have hf := innerComulCoface_lt Δ (p + 1 + q) ⟨i.val, by have := i.isLt; omega⟩ (by have := i.isLt; dsimp only; omega)
    rw [show innerComulCoface Δ (p + 1 + (q + 1 + 1)) ⟨i.val, by have := i.isLt; omega⟩ =
        innerComulCoface Δ (p + 1 + q + 2) ⟨i.val, by have := i.isLt; omega⟩ from rfl, hf]
    change C.comp (C.tensorMap (innerComulCoface Δ (p + 1 + (q + 1)) ⟨i.val, by have := i.isLt; omega⟩) (C.id X))
        (C.comp (C.tensorMap (concat C X (p + 1) (q + 1)) (C.id X))
          (C.α (tensorPow C X (p + 1)) (tensorPow C X (q + 1)) X).inv) =
      C.comp (tensorPowEq C X (show p + 2 + (q + 1 + 1) = p + 1 + (q + 1 + 1) + 1 by omega))
        (C.comp (C.comp (C.tensorMap (concat C X (p + 2) (q + 1)) (C.id X))
          (C.α (tensorPow C X (p + 2)) (tensorPow C X (q + 1)) X).inv)
          (C.tensorMap (innerComulCoface Δ (p + 1) i) (C.id (C.tensor (tensorPow C X (q + 1)) X))))
    have htm_ih : C.tensorMap (C.comp (tensorPowEq C X (show p + 2 + (q + 1) = p + 1 + (q + 1) + 1 by omega))
          (C.comp (concat C X (p + 2) (q + 1))
            (C.tensorMap (innerComulCoface Δ (p + 1) i) (C.id (tensorPow C X (q + 1)))))) (C.id X) =
        C.comp (C.tensorMap (tensorPowEq C X (show p + 2 + (q + 1) = p + 1 + (q + 1) + 1 by omega)) (C.id X))
          (C.comp (C.tensorMap (concat C X (p + 2) (q + 1)) (C.id X))
            (C.tensorMap (C.tensorMap (innerComulCoface Δ (p + 1) i) (C.id (tensorPow C X (q + 1)))) (C.id X))) := by
      rw [← C.tensorMap_comp, C.id_comp, ← C.tensorMap_comp, C.id_comp]
    rw [← C.assoc, ← C.tensorMap_comp, C.id_comp, ih, htm_ih, C.assoc, C.assoc,
        ← α_inv_nat (innerComulCoface Δ (p + 1) i) (C.id (tensorPow C X (q + 1))) (C.id X),
        C.tensorMap_id (tensorPow C X (q + 1)) X,
        ← tensorPowEq_succ X (show p + 2 + (q + 1) = p + 1 + (q + 1) + 1 by omega),
        ← C.assoc (C.tensorMap (concat C X (p + 2) (q + 1)) (C.id X))]; rfl

private theorem innerComulCoface_concat_right {C : MonPreaddCat} {X : C.Obj}
    (Δ : C.Hom X (C.tensor X X)) (p q : Nat) (j : Fin (q + 1)) :
    C.comp (innerComulCoface Δ (p + 1 + (q + 1)) ⟨p + 1 + j.val, by have := j.isLt; omega⟩) (concat C X (p + 1) (q + 1)) =
    C.comp (concat C X (p + 1) (q + 2))
      (C.tensorMap (C.id (tensorPow C X (p + 1))) (innerComulCoface Δ (q + 1) j)) := by
  induction q with
  | zero =>
    rw [innerComulCoface_last Δ p ⟨p + 1 + j.val, by have := j.isLt; omega⟩ (by have := j.isLt; dsimp only; omega)]
    let P := tensorPow C X (p + 1)
    change C.comp (C.comp (C.α P X X).inv (C.tensorMap (C.id P) Δ))
        (C.comp (C.tensorMap (C.rUnitor P).hom (C.id X)) (C.α P C.unit X).inv) =
      C.comp (C.comp (C.tensorMap (C.comp (C.tensorMap (C.rUnitor P).hom (C.id X)) (C.α P C.unit X).inv) (C.id X))
          (C.α P (C.tensor C.unit X) X).inv)
        (C.tensorMap (C.id P) (C.comp (C.tensorMap (C.lUnitor X).inv (C.id X)) (C.comp Δ (C.lUnitor X).hom)))
    rw [tri_concat_unit P X, C.assoc (C.α P X X).inv, ← C.tensorMap_comp, C.id_comp]
    have htmR : C.tensorMap (C.id P) (C.comp (C.tensorMap (C.lUnitor X).inv (C.id X)) (C.comp Δ (C.lUnitor X).hom)) =
        C.comp (C.tensorMap (C.id P) (C.tensorMap (C.lUnitor X).inv (C.id X)))
          (C.tensorMap (C.id P) (C.comp Δ (C.lUnitor X).hom)) := by
      rw [← C.tensorMap_comp, C.id_comp]
    rw [htmR, ← C.assoc (C.comp _ _), C.assoc (C.tensorMap (C.tensorMap (C.id P) (C.lUnitor X).hom) (C.id X)),
        α_inv_nat (C.id P) (C.lUnitor X).inv (C.id X),
        ← C.assoc (C.tensorMap (C.tensorMap (C.id P) (C.lUnitor X).hom) (C.id X)),
        ← C.tensorMap_comp, ← C.tensorMap_comp, C.id_comp, (C.lUnitor X).hom_inv,
        C.id_comp, C.tensorMap_id, C.tensorMap_id, C.id_comp]
  | succ q ih =>
    by_cases hj : j.val = q + 1
    · have hf := innerComulCoface_last Δ (p + 1 + q) ⟨p + 1 + j.val, by have := j.isLt; omega⟩ (by dsimp only; omega)
      rw [show innerComulCoface Δ (p + 1 + (q + 1 + 1)) ⟨p + 1 + j.val, by have := j.isLt; omega⟩ =
          innerComulCoface Δ (p + 1 + q + 2) ⟨p + 1 + j.val, by have := j.isLt; omega⟩ from rfl, hf,
          innerComulCoface_last Δ q j hj]
      let P := tensorPow C X (p + 1)
      let Q := tensorPow C X (q + 1)
      change C.comp (C.comp (C.α (tensorPow C X (p + 1 + (q + 1))) X X).inv
            (C.tensorMap (C.id (tensorPow C X (p + 1 + (q + 1)))) Δ))
          (C.comp (C.tensorMap (concat C X (p + 1) (q + 1)) (C.id X)) (C.α P Q X).inv) =
        C.comp (C.comp (C.tensorMap (C.comp (C.tensorMap (concat C X (p + 1) (q + 1)) (C.id X)) (C.α P Q X).inv) (C.id X))
            (C.α P (C.tensor Q X) X).inv)
          (C.tensorMap (C.id P) (C.comp (C.α Q X X).inv (C.tensorMap (C.id Q) Δ)))
      have h1 : C.comp (C.comp (C.α (tensorPow C X (p + 1 + (q + 1))) X X).inv
            (C.tensorMap (C.id (tensorPow C X (p + 1 + (q + 1)))) Δ))
          (C.tensorMap (concat C X (p + 1) (q + 1)) (C.id X)) =
          C.comp (C.tensorMap (C.tensorMap (concat C X (p + 1) (q + 1)) (C.id X)) (C.id X))
            (C.comp (C.α (C.tensor P Q) X X).inv (C.tensorMap (C.id (C.tensor P Q)) Δ)) := by
        have hnat : C.comp (C.α (tensorPow C X (p + 1 + (q + 1))) X X).inv
            (C.tensorMap (concat C X (p + 1) (q + 1)) (C.id (C.tensor X X))) =
            C.comp (C.tensorMap (C.tensorMap (concat C X (p + 1) (q + 1)) (C.id X)) (C.id X))
              (C.α (C.tensor P Q) X X).inv := by
          rw [← C.tensorMap_id X X, α_inv_nat (concat C X (p + 1) (q + 1)) (C.id X) (C.id X)]
        have htm : C.tensorMap (concat C X (p + 1) (q + 1)) Δ =
            C.comp (C.tensorMap (concat C X (p + 1) (q + 1)) (C.id (C.tensor X X)))
              (C.tensorMap (C.id (C.tensor P Q)) Δ) := by
          rw [← C.tensorMap_comp, C.comp_id, C.id_comp]
        rw [C.assoc, ← C.tensorMap_comp, C.id_comp, C.comp_id, htm,
            ← C.assoc (C.α _ X X).inv, hnat, C.assoc]
      have htmR1 : C.tensorMap (C.comp (C.tensorMap (concat C X (p + 1) (q + 1)) (C.id X)) (C.α P Q X).inv) (C.id X) =
          C.comp (C.tensorMap (C.tensorMap (concat C X (p + 1) (q + 1)) (C.id X)) (C.id X))
            (C.tensorMap (C.α P Q X).inv (C.id X)) := by
        rw [← C.tensorMap_comp, C.id_comp]
      have htmR2 : C.tensorMap (C.id P) (C.comp (C.α Q X X).inv (C.tensorMap (C.id Q) Δ)) =
          C.comp (C.tensorMap (C.id P) (C.α Q X X).inv)
            (C.tensorMap (C.id P) (C.tensorMap (C.id Q) Δ)) := by
        rw [← C.tensorMap_comp, C.id_comp]
      rw [← C.assoc, h1, htmR1, htmR2, C.assoc, C.assoc,
          ← C.tensorMap_id P Q,
          ← α_inv_nat (C.id P) (C.id Q) Δ, ← C.assoc (C.α (C.tensor P Q) X X).inv,
          ← pentagon_inv P Q X X, C.assoc, C.assoc, C.assoc, C.assoc]
    · have hjlt : j.val < q + 1 := by have := j.isLt; omega
      have hf := innerComulCoface_lt Δ (p + 1 + q) ⟨p + 1 + j.val, by have := j.isLt; omega⟩ (by dsimp only; omega)
      rw [show innerComulCoface Δ (p + 1 + (q + 1 + 1)) ⟨p + 1 + j.val, by have := j.isLt; omega⟩ =
          innerComulCoface Δ (p + 1 + q + 2) ⟨p + 1 + j.val, by have := j.isLt; omega⟩ from rfl, hf,
          innerComulCoface_lt Δ q j hjlt]
      change C.comp (C.tensorMap (innerComulCoface Δ (p + 1 + (q + 1)) ⟨p + 1 + j.val, by have := j.isLt; omega⟩) (C.id X))
          (C.comp (C.tensorMap (concat C X (p + 1) (q + 1)) (C.id X))
            (C.α (tensorPow C X (p + 1)) (tensorPow C X (q + 1)) X).inv) =
        C.comp (C.comp (C.tensorMap (concat C X (p + 1) (q + 2)) (C.id X))
            (C.α (tensorPow C X (p + 1)) (tensorPow C X (q + 2)) X).inv)
          (C.tensorMap (C.id (tensorPow C X (p + 1))) (C.tensorMap (innerComulCoface Δ (q + 1) ⟨j.val, hjlt⟩) (C.id X)))
      have htm_ih : C.tensorMap (C.comp (concat C X (p + 1) (q + 2))
            (C.tensorMap (C.id (tensorPow C X (p + 1))) (innerComulCoface Δ (q + 1) ⟨j.val, hjlt⟩))) (C.id X) =
          C.comp (C.tensorMap (concat C X (p + 1) (q + 2)) (C.id X))
            (C.tensorMap (C.tensorMap (C.id (tensorPow C X (p + 1))) (innerComulCoface Δ (q + 1) ⟨j.val, hjlt⟩)) (C.id X)) := by
        rw [← C.tensorMap_comp, C.id_comp]
      rw [← C.assoc, ← C.tensorMap_comp, C.id_comp, ih ⟨j.val, hjlt⟩,
          htm_ih, C.assoc, ← α_inv_nat (C.id (tensorPow C X (p + 1))) (innerComulCoface Δ (q + 1) ⟨j.val, hjlt⟩) (C.id X),
          ← C.assoc]

private theorem cobarDiff_leibniz {C : MonPreaddCat} (K : NonCounitalCoalg C) (p q : Nat) :
    C.comp (cobarDiff K (p + 1 + (q + 1))) (concat C K.obj (p + 1) (q + 1)) =
    C.add
      (C.comp (tensorPowEq C K.obj (by omega))
        (C.comp (concat C K.obj (p + 2) (q + 1))
          (C.tensorMap (cobarDiff K (p + 1)) (C.id (tensorPow C K.obj (q + 1))))))
      (signHom (p + 1)
        (C.comp (concat C K.obj (p + 1) (q + 2))
          (C.tensorMap (C.id (tensorPow C K.obj (p + 1))) (cobarDiff K (q + 1))))) := by
  dsimp only [cobarDiff]
  rw [comp_homSum_left, homSum_split (p + 1) (q + 1)]
  congr 1
  · rw [tensorMap_homSum_left, comp_homSum_right, comp_homSum_right]
    apply homSum_congr
    intro i
    rw [signHom_comp_left, signHom_tensor_left, signHom_comp_right, signHom_comp_right,
        innerComulCoface_concat_left K.comul p q i]
  · rw [tensorMap_homSum_right, comp_homSum_right, signHom_homSum]
    apply homSum_congr
    intro j
    rw [signHom_comp_left, signHom_tensor_right, signHom_comp_right, ← signHom_add_idx,
        innerComulCoface_concat_right K.comul p q j]

/-! ### Planar Bar-Cobar-Twisting Adjunction -/

private def twToCobarFun {C : MonPreaddCat} {K : NonCounitalCoalg C} {A : NonUnitalAlg C}
    (τ : C.Hom K.obj A.obj) : (n : Nat) → C.Hom (tensorPow C K.obj (n + 1)) A.obj
  | 0 => C.comp τ (C.lUnitor K.obj).hom
  | n + 1 => C.comp A.mul (C.tensorMap (twToCobarFun τ n) τ)

private theorem twToCobarFun_pres_mul {C : MonPreaddCat} {K : NonCounitalCoalg C} {A : NonUnitalAlg C}
    (τ : C.Hom K.obj A.obj) (p q : Nat) :
    C.comp (twToCobarFun τ (p + 1 + q)) (concat C K.obj (p + 1) (q + 1)) =
      C.comp A.mul (C.tensorMap (twToCobarFun τ p) (twToCobarFun τ q)) := by
  induction q with
  | zero =>
    change C.comp (C.comp A.mul (C.tensorMap (twToCobarFun τ p) τ))
        (C.comp (C.tensorMap (C.rUnitor (tensorPow C K.obj (p + 1))).hom (C.id K.obj))
          (C.α (tensorPow C K.obj (p + 1)) C.unit K.obj).inv) =
      C.comp A.mul (C.tensorMap (twToCobarFun τ p) (C.comp τ (C.lUnitor K.obj).hom))
    rw [C.assoc A.mul, tri_concat_unit, ← C.tensorMap_comp, C.comp_id]
  | succ q ih =>
    change C.comp (C.comp A.mul (C.tensorMap (twToCobarFun τ (p + 1 + q)) τ))
        (C.comp (C.tensorMap (concat C K.obj (p + 1) (q + 1)) (C.id K.obj))
          (C.α (tensorPow C K.obj (p + 1)) (tensorPow C K.obj (q + 1)) K.obj).inv) =
      C.comp A.mul (C.tensorMap (twToCobarFun τ p) (C.comp A.mul (C.tensorMap (twToCobarFun τ q) τ)))
    have htm1 : C.tensorMap (C.comp A.mul (C.tensorMap (twToCobarFun τ p) (twToCobarFun τ q))) τ =
        C.comp (C.tensorMap A.mul (C.id A.obj))
          (C.tensorMap (C.tensorMap (twToCobarFun τ p) (twToCobarFun τ q)) τ) := by
      rw [← C.tensorMap_comp, C.id_comp]
    rw [C.assoc A.mul, ← C.assoc (C.tensorMap (twToCobarFun τ (p + 1 + q)) τ),
        ← C.tensorMap_comp, ih, C.comp_id, htm1,
        ← C.assoc A.mul, ← C.assoc A.mul, A.mul_assoc, C.assoc A.mul, C.assoc A.mul,
        C.assoc (C.tensorMap (C.id A.obj) A.mul), C.assoc (C.tensorMap (C.id A.obj) A.mul),
        C.α_nat (twToCobarFun τ p) (twToCobarFun τ q) τ,
        C.assoc (C.tensorMap (twToCobarFun τ p) _), (C.α _ _ _).hom_inv, C.comp_id,
        ← C.tensorMap_comp, C.id_comp]

private theorem twToCobarFun_innerComul {C : MonPreaddCat} {K : NonCounitalCoalg C} {A : NonUnitalAlg C}
    (τ : TwistingMor K A) :
    ∀ (n : Nat) (i : Fin (n + 1)),
      C.comp (twToCobarFun τ.toHom (n + 1)) (innerComulCoface K.comul (n + 1) i) =
        C.zero (tensorPow C K.obj (n + 1)) A.obj := by
  intro n
  induction n with
  | zero =>
    intro i
    change C.comp (C.comp A.mul (C.tensorMap (C.comp τ.toHom (C.lUnitor K.obj).hom) τ.toHom))
        (C.comp (C.tensorMap (C.lUnitor K.obj).inv (C.id K.obj)) (C.comp K.comul (C.lUnitor K.obj).hom)) =
      C.zero (C.tensor C.unit K.obj) A.obj
    rw [C.assoc A.mul, ← C.assoc (C.tensorMap (C.comp τ.toHom (C.lUnitor K.obj).hom) τ.toHom),
        ← C.tensorMap_comp, C.assoc τ.toHom, (C.lUnitor K.obj).hom_inv, C.comp_id,
        ← C.assoc A.mul, C.assoc A.mul, ← C.assoc (C.tensorMap τ.toHom τ.toHom),
        ← C.assoc A.mul, τ.mc, comp_zero_left]
  | succ n ih =>
    intro i
    by_cases hi : i.val = n + 1
    · rw [innerComulCoface_last K.comul n i hi]
      change C.comp (C.comp A.mul (C.tensorMap (C.comp A.mul (C.tensorMap (twToCobarFun τ.toHom n) τ.toHom)) τ.toHom))
          (C.comp (C.α (tensorPow C K.obj (n + 1)) K.obj K.obj).inv (C.tensorMap (C.id (tensorPow C K.obj (n + 1))) K.comul)) = _
      have htm1 : C.tensorMap (C.comp A.mul (C.tensorMap (twToCobarFun τ.toHom n) τ.toHom)) τ.toHom =
          C.comp (C.tensorMap A.mul (C.id A.obj))
            (C.tensorMap (C.tensorMap (twToCobarFun τ.toHom n) τ.toHom) τ.toHom) := by
        rw [← C.tensorMap_comp, C.id_comp]
      rw [htm1, ← C.assoc A.mul, A.mul_assoc, C.assoc A.mul, C.assoc A.mul,
          C.assoc (C.tensorMap (C.id A.obj) A.mul), C.assoc (C.tensorMap (C.id A.obj) A.mul),
          C.α_nat (twToCobarFun τ.toHom n) τ.toHom τ.toHom,
          C.assoc (C.tensorMap (twToCobarFun τ.toHom n) (C.tensorMap τ.toHom τ.toHom)),
          ← C.assoc (C.α _ _ _).hom, (C.α _ _ _).hom_inv, C.id_comp,
          ← C.assoc (C.tensorMap (C.id A.obj) A.mul), ← C.tensorMap_comp,
          ← C.tensorMap_comp, C.id_comp, C.comp_id,
          C.assoc A.mul, τ.mc, tensorMap_zero_right, comp_zero_right]; rfl
    · have hilt : i.val < n + 1 := by have := i.isLt; omega
      rw [innerComulCoface_lt K.comul n i hilt]
      change C.comp (C.comp A.mul (C.tensorMap (twToCobarFun τ.toHom (n + 1)) τ.toHom))
          (C.tensorMap (innerComulCoface K.comul (n + 1) ⟨i.val, hilt⟩) (C.id K.obj)) = _
      rw [C.assoc A.mul, ← C.tensorMap_comp, ih ⟨i.val, hilt⟩, C.comp_id,
          tensorMap_zero_left, comp_zero_right]; rfl

private theorem cobar_tw_bijection {C : MonPreaddCat} (K : NonCounitalCoalg C) (A : NonUnitalAlg C) :
    ∃ (toTw : CobarAlgMor K A → TwistingMor K A) (fromTw : TwistingMor K A → CobarAlgMor K A),
      (∀ f, fromTw (toTw f) = f) ∧ (∀ τ, toTw (fromTw τ) = τ) := by
  let toTw : CobarAlgMor K A → TwistingMor K A := fun f => {
    toHom := C.comp (f.comp_n 0) (C.lUnitor K.obj).inv
    mc := by
      have hc := f.chain_map 0
      dsimp only [cobarDiff, homSum] at hc
      rw [C.zero_add, signHom_zero] at hc
      have hm : C.comp (f.comp_n 1)
          (C.tensorMap (C.id (tensorPow C K.obj 1)) (C.lUnitor K.obj).hom) =
        C.comp A.mul (C.tensorMap (f.comp_n 0) (f.comp_n 0)) := by
        have h0 := f.pres_mul 0 0
        rw [← tri_concat_unit (tensorPow C K.obj 1) K.obj]
        exact h0
      have h1 := congrArg (fun u => C.comp u (C.comp (C.tensorMap (C.lUnitor K.obj).inv (C.lUnitor K.obj).inv) K.comul)) hm
      have hL : C.comp (C.comp (f.comp_n 1) (C.tensorMap (C.id (tensorPow C K.obj 1)) (C.lUnitor K.obj).hom))
          (C.comp (C.tensorMap (C.lUnitor K.obj).inv (C.lUnitor K.obj).inv) K.comul) =
          C.comp (f.comp_n 1) (C.comp (C.tensorMap (C.lUnitor K.obj).inv (C.id K.obj)) K.comul) := by
        refine (C.assoc _ _ _).trans (congrArg (C.comp (f.comp_n 1)) ?_)
        refine (C.assoc _ _ _).symm.trans (congrArg (fun u => C.comp u K.comul) ?_)
        exact (C.tensorMap_comp _ _ _ _).symm.trans
          ((congrFun (congrArg C.tensorMap (C.id_comp _)) _).trans (congrArg (C.tensorMap _) (C.lUnitor K.obj).hom_inv))
      have hR : C.comp (C.comp A.mul (C.tensorMap (f.comp_n 0) (f.comp_n 0)))
          (C.comp (C.tensorMap (C.lUnitor K.obj).inv (C.lUnitor K.obj).inv) K.comul) =
          C.comp A.mul (C.comp (C.tensorMap (C.comp (f.comp_n 0) (C.lUnitor K.obj).inv)
            (C.comp (f.comp_n 0) (C.lUnitor K.obj).inv)) K.comul) := by
        refine (C.assoc _ _ _).trans (congrArg (C.comp A.mul) ?_)
        refine (C.assoc _ _ _).symm.trans (congrArg (fun u => C.comp u K.comul) ?_)
        exact (C.tensorMap_comp _ _ _ _).symm
      have h1' : C.comp (f.comp_n 1) (C.comp (C.tensorMap (C.lUnitor K.obj).inv (C.id K.obj)) K.comul) =
          C.comp A.mul (C.comp (C.tensorMap (C.comp (f.comp_n 0) (C.lUnitor K.obj).inv)
            (C.comp (f.comp_n 0) (C.lUnitor K.obj).inv)) K.comul) :=
        hL.symm.trans (h1.trans hR)
      have h2 := congrArg (fun u => C.comp u (C.lUnitor K.obj).inv) hc
      have h2L : C.comp (C.comp (f.comp_n 1) (C.comp (C.tensorMap (C.lUnitor K.obj).inv (C.id K.obj))
            (C.comp K.comul (C.lUnitor K.obj).hom))) (C.lUnitor K.obj).inv =
          C.comp (f.comp_n 1) (C.comp (C.tensorMap (C.lUnitor K.obj).inv (C.id K.obj)) K.comul) := by
        refine (C.assoc _ _ _).trans (congrArg (C.comp (f.comp_n 1)) ?_)
        refine (C.assoc _ _ _).trans (congrArg (C.comp _) ?_)
        refine (C.assoc _ _ _).trans ?_
        rw [(C.lUnitor K.obj).hom_inv, C.comp_id]
      have h2R : C.comp (C.zero (tensorPow C K.obj 1) A.obj) (C.lUnitor K.obj).inv = C.zero K.obj A.obj :=
        comp_zero_left _
      exact h1'.symm.trans (h2L.symm.trans (h2.trans h2R))
  }
  let fromTw : TwistingMor K A → CobarAlgMor K A := fun τ => {
    comp_n := twToCobarFun τ.toHom
    pres_mul := twToCobarFun_pres_mul τ.toHom
    chain_map := fun n => by
      dsimp only [cobarDiff]
      rw [comp_homSum_right]
      exact homSum_zero (n + 1) _ (fun i => by
        rw [signHom_comp_right, twToCobarFun_innerComul τ n i, signHom_zero_hom])
  }
  refine ⟨toTw, fromTw, ?_, ?_⟩
  · intro f
    cases f with
    | mk comp_n pres_mul chain_map =>
      dsimp only [fromTw, toTw]
      congr 1
      funext n
      induction n with
      | zero =>
        dsimp only [twToCobarFun]
        refine (C.assoc (comp_n 0) (C.lUnitor K.obj).inv (C.lUnitor K.obj).hom).trans ?_
        have hinv : C.comp (C.lUnitor K.obj).inv (C.lUnitor K.obj).hom = C.id (tensorPow C K.obj 1) :=
          (C.lUnitor K.obj).inv_hom
        exact (congrArg (C.comp (comp_n 0)) hinv).trans (C.comp_id (comp_n 0))
      | succ n ih =>
        dsimp only [twToCobarFun]
        rw [ih]
        have hm : C.comp (comp_n (n + 1))
            (C.tensorMap (C.id (tensorPow C K.obj (n + 1))) (C.lUnitor K.obj).hom) =
          C.comp A.mul (C.tensorMap (comp_n n) (comp_n 0)) := by
          rw [← tri_concat_unit (tensorPow C K.obj (n + 1)) K.obj]
          exact pres_mul n 0
        have h1 := congrArg (fun u => C.comp u (C.tensorMap (C.id (tensorPow C K.obj (n + 1))) (C.lUnitor K.obj).inv)) hm
        have hL : C.comp (C.comp (comp_n (n + 1))
            (C.tensorMap (C.id (tensorPow C K.obj (n + 1))) (C.lUnitor K.obj).hom))
            (C.tensorMap (C.id (tensorPow C K.obj (n + 1))) (C.lUnitor K.obj).inv) = comp_n (n + 1) := by
          refine (C.assoc _ _ _).trans ?_
          have hid : C.comp (C.tensorMap (C.id (tensorPow C K.obj (n + 1))) (C.lUnitor K.obj).hom)
              (C.tensorMap (C.id (tensorPow C K.obj (n + 1))) (C.lUnitor K.obj).inv) =
              C.id (tensorPow C K.obj (n + 2)) := by
            rw [← C.tensorMap_comp, C.id_comp, (C.lUnitor K.obj).hom_inv, C.tensorMap_id]; rfl
          exact (congrArg (C.comp (comp_n (n + 1))) hid).trans (C.comp_id (comp_n (n + 1)))
        have hR : C.comp (C.comp A.mul (C.tensorMap (comp_n n) (comp_n 0)))
            (C.tensorMap (C.id (tensorPow C K.obj (n + 1))) (C.lUnitor K.obj).inv) =
            C.comp A.mul (C.tensorMap (comp_n n) (C.comp (comp_n 0) (C.lUnitor K.obj).inv)) := by
          refine (C.assoc _ _ _).trans (congrArg (C.comp A.mul) ?_)
          exact (C.tensorMap_comp _ _ _ _).symm.trans (congrFun (congrArg C.tensorMap (C.comp_id _)) _)
        exact (hL.symm.trans (h1.trans hR)).symm
  · intro τ
    cases τ with
    | mk toHom mc =>
      dsimp only [toTw, fromTw, twToCobarFun, tensorPow]
      congr 1
      rw [C.assoc toHom, (C.lUnitor K.obj).hom_inv, C.comp_id]

private def twToBarFun {C : MonPreaddCat} {K : NonCounitalCoalg C} {A : NonUnitalAlg C}
    (τ : C.Hom K.obj A.obj) : (n : Nat) → C.Hom K.obj (tensorPow C A.obj (n + 1))
  | 0 => C.comp (C.lUnitor A.obj).inv τ
  | n + 1 => C.comp (C.tensorMap (twToBarFun τ n) τ) K.comul

private theorem twToBarFun_pres_comul {C : MonPreaddCat} {K : NonCounitalCoalg C} {A : NonUnitalAlg C}
    (τ : C.Hom K.obj A.obj) (p q : Nat) :
    C.comp (deconcat C A.obj (p + 1) (q + 1)) (twToBarFun τ (p + 1 + q)) =
      C.comp (C.tensorMap (twToBarFun τ p) (twToBarFun τ q)) K.comul := by
  induction q with
  | zero =>
    change C.comp (C.comp (C.α (tensorPow C A.obj (p + 1)) C.unit A.obj).hom
          (C.tensorMap (C.rUnitor (tensorPow C A.obj (p + 1))).inv (C.id A.obj)))
        (C.comp (C.tensorMap (twToBarFun τ p) τ) K.comul) =
      C.comp (C.tensorMap (twToBarFun τ p) (C.comp (C.lUnitor A.obj).inv τ)) K.comul
    rw [tri_deconcat_unit, ← C.assoc, ← C.tensorMap_comp, C.id_comp]
  | succ q ih =>
    change C.comp (C.comp (C.α (tensorPow C A.obj (p + 1)) (tensorPow C A.obj (q + 1)) A.obj).hom
          (C.tensorMap (deconcat C A.obj (p + 1) (q + 1)) (C.id A.obj)))
        (C.comp (C.tensorMap (twToBarFun τ (p + 1 + q)) τ) K.comul) =
      C.comp (C.tensorMap (twToBarFun τ p) (C.comp (C.tensorMap (twToBarFun τ q) τ) K.comul)) K.comul
    have htm1 : C.tensorMap (C.comp (C.tensorMap (twToBarFun τ p) (twToBarFun τ q)) K.comul) τ =
        C.comp (C.tensorMap (C.tensorMap (twToBarFun τ p) (twToBarFun τ q)) τ)
          (C.tensorMap K.comul (C.id K.obj)) := by
      rw [← C.tensorMap_comp, C.comp_id]
    rw [← C.assoc, C.assoc (C.α _ _ _).hom, ← C.tensorMap_comp, ih, C.id_comp, htm1,
        ← C.assoc (C.α _ _ _).hom, C.α_nat (twToBarFun τ p) (twToBarFun τ q) τ,
        C.assoc (C.tensorMap (twToBarFun τ p) (C.tensorMap (twToBarFun τ q) τ)),
        C.assoc (C.tensorMap (twToBarFun τ p) (C.tensorMap (twToBarFun τ q) τ)),
        C.assoc (C.α K.obj K.obj K.obj).hom,
        K.comul_coassoc,
        ← C.assoc (C.tensorMap (twToBarFun τ p) _), ← C.tensorMap_comp, C.comp_id]

private theorem twToBarFun_innerMul {C : MonPreaddCat} {K : NonCounitalCoalg C} {A : NonUnitalAlg C}
    (τ : TwistingMor K A) :
    ∀ (n : Nat) (i : Fin (n + 1)),
      C.comp (innerMulFace A.mul (n + 1) i) (twToBarFun τ.toHom (n + 1)) =
        C.zero K.obj (tensorPow C A.obj (n + 1)) := by
  intro n
  induction n with
  | zero =>
    intro i
    change C.comp (C.comp (C.lUnitor A.obj).inv (C.comp A.mul (C.tensorMap (C.lUnitor A.obj).hom (C.id A.obj))))
        (C.comp (C.tensorMap (C.comp (C.lUnitor A.obj).inv τ.toHom) τ.toHom) K.comul) = _
    rw [C.assoc (C.lUnitor A.obj).inv, C.assoc A.mul,
        ← C.assoc (C.tensorMap (C.lUnitor A.obj).hom (C.id A.obj)),
        ← C.tensorMap_comp, ← C.assoc (C.lUnitor A.obj).hom, (C.lUnitor A.obj).hom_inv,
        C.id_comp, τ.mc]
    exact comp_zero_right _
  | succ n ih =>
    intro i
    by_cases hi : i.val = n + 1
    · rw [innerMulFace_last A.mul n i hi]
      change C.comp (C.comp (C.tensorMap (C.id (tensorPow C A.obj (n + 1))) A.mul)
            (C.α (tensorPow C A.obj (n + 1)) A.obj A.obj).hom)
          (C.comp (C.tensorMap (C.comp (C.tensorMap (twToBarFun τ.toHom n) τ.toHom) K.comul) τ.toHom) K.comul) = _
      have htm1 : C.tensorMap (C.comp (C.tensorMap (twToBarFun τ.toHom n) τ.toHom) K.comul) τ.toHom =
          C.comp (C.tensorMap (C.tensorMap (twToBarFun τ.toHom n) τ.toHom) τ.toHom)
            (C.tensorMap K.comul (C.id K.obj)) := by
        rw [← C.tensorMap_comp, C.comp_id]
      rw [htm1, C.assoc, ← C.assoc (C.α _ _ _).hom, ← C.assoc (C.α _ _ _).hom,
          C.α_nat (twToBarFun τ.toHom n) τ.toHom τ.toHom,
          C.assoc (C.tensorMap (twToBarFun τ.toHom n) (C.tensorMap τ.toHom τ.toHom)),
          C.assoc (C.tensorMap (twToBarFun τ.toHom n) (C.tensorMap τ.toHom τ.toHom)),
          C.assoc (C.α K.obj K.obj K.obj).hom, K.comul_coassoc,
          ← C.assoc (C.tensorMap (C.id _) A.mul),
          ← C.tensorMap_comp, C.id_comp,
          ← C.assoc (C.tensorMap (twToBarFun τ.toHom n) _), ← C.tensorMap_comp, C.comp_id,
          C.assoc A.mul, τ.mc, tensorMap_zero_right, comp_zero_left]; rfl
    · have hilt : i.val < n + 1 := by have := i.isLt; omega
      rw [innerMulFace_lt A.mul n i hilt]
      change C.comp (C.tensorMap (innerMulFace A.mul (n + 1) ⟨i.val, hilt⟩) (C.id A.obj))
          (C.comp (C.tensorMap (twToBarFun τ.toHom (n + 1)) τ.toHom) K.comul) = _
      rw [← C.assoc, ← C.tensorMap_comp, ih ⟨i.val, hilt⟩, C.id_comp,
          tensorMap_zero_left, comp_zero_left]; rfl

private theorem bar_tw_bijection {C : MonPreaddCat} (K : NonCounitalCoalg C) (A : NonUnitalAlg C) :
    ∃ (toTw : BarCoalgMor K A → TwistingMor K A) (fromTw : TwistingMor K A → BarCoalgMor K A),
      (∀ g, fromTw (toTw g) = g) ∧ (∀ τ, toTw (fromTw τ) = τ) := by
  let toTw : BarCoalgMor K A → TwistingMor K A := fun g => {
    toHom := C.comp (C.lUnitor A.obj).hom (g.comp_n 0)
    mc := by
      have hc := g.chain_map 0
      dsimp only [barDiff, homSum] at hc
      rw [C.zero_add, signHom_zero] at hc
      have hm : C.comp (C.tensorMap (C.id (tensorPow C A.obj 1)) (C.lUnitor A.obj).inv) (g.comp_n 1) =
        C.comp (C.tensorMap (g.comp_n 0) (g.comp_n 0)) K.comul := by
        rw [← tri_deconcat_unit (tensorPow C A.obj 1) A.obj]
        exact g.pres_comul 0 0
      have h1 : C.comp A.mul (C.comp (C.tensorMap (C.lUnitor A.obj).hom (C.id A.obj)) (g.comp_n 1)) =
        C.comp A.mul (C.comp (C.tensorMap (C.comp (C.lUnitor A.obj).hom (g.comp_n 0)) (C.comp (C.lUnitor A.obj).hom (g.comp_n 0))) K.comul) := by
        have h1' := congrArg (fun u => C.comp A.mul (C.comp (C.tensorMap (C.lUnitor A.obj).hom (C.lUnitor A.obj).hom) u)) hm
        have hL : C.comp (C.tensorMap (C.lUnitor A.obj).hom (C.lUnitor A.obj).hom)
            (C.comp (C.tensorMap (C.id (tensorPow C A.obj 1)) (C.lUnitor A.obj).inv) (g.comp_n 1)) =
            C.comp (C.tensorMap (C.lUnitor A.obj).hom (C.id A.obj)) (g.comp_n 1) := by
          refine (C.assoc _ _ _).symm.trans (congrArg (fun u => C.comp u (g.comp_n 1)) ?_)
          exact (C.tensorMap_comp _ _ _ _).symm.trans
            ((congrFun (congrArg C.tensorMap (C.comp_id _)) _).trans (congrArg (C.tensorMap _) (C.lUnitor A.obj).hom_inv))
        have hR : C.comp (C.tensorMap (C.lUnitor A.obj).hom (C.lUnitor A.obj).hom)
            (C.comp (C.tensorMap (g.comp_n 0) (g.comp_n 0)) K.comul) =
            C.comp (C.tensorMap (C.comp (C.lUnitor A.obj).hom (g.comp_n 0)) (C.comp (C.lUnitor A.obj).hom (g.comp_n 0))) K.comul := by
          refine (C.assoc _ _ _).symm.trans (congrArg (fun u => C.comp u K.comul) ?_)
          exact (C.tensorMap_comp _ _ _ _).symm
        exact (congrArg (C.comp A.mul) hL).symm.trans (h1'.trans (congrArg (C.comp A.mul) hR))
      have h2 := congrArg (C.comp (C.lUnitor A.obj).hom) hc
      have h2L : C.comp (C.lUnitor A.obj).hom
          (C.comp (C.comp (C.lUnitor A.obj).inv (C.comp A.mul (C.tensorMap (C.lUnitor A.obj).hom (C.id A.obj)))) (g.comp_n 1)) =
          C.comp A.mul (C.comp (C.tensorMap (C.lUnitor A.obj).hom (C.id A.obj)) (g.comp_n 1)) := by
        refine (C.assoc _ _ _).symm.trans ?_
        refine (congrArg (fun u => C.comp u (g.comp_n 1)) ((C.assoc _ _ _).symm.trans
          ((congrArg (fun u => C.comp u _) (C.lUnitor A.obj).hom_inv).trans (C.id_comp _)))).trans ?_
        exact C.assoc _ _ _
      have h2R : C.comp (C.lUnitor A.obj).hom (C.zero K.obj (tensorPow C A.obj 1)) = C.zero K.obj A.obj :=
        comp_zero_right _
      change C.comp (C.lUnitor A.obj).hom
          (C.comp (C.comp (C.lUnitor A.obj).inv (C.comp A.mul (C.tensorMap (C.lUnitor A.obj).hom (C.id A.obj)))) (g.comp_n 1)) =
          C.comp (C.lUnitor A.obj).hom (C.zero K.obj (tensorPow C A.obj 1)) at h2
      rw [← h1, ← h2L, h2, h2R]
  }
  let fromTw : TwistingMor K A → BarCoalgMor K A := fun τ => {
    comp_n := twToBarFun τ.toHom
    pres_comul := twToBarFun_pres_comul τ.toHom
    chain_map := fun n => by
      dsimp only [barDiff]
      rw [comp_homSum_left]
      exact homSum_zero (n + 1) _ (fun i => by
        rw [signHom_comp_left, twToBarFun_innerMul τ n i, signHom_zero_hom])
  }
  refine ⟨toTw, fromTw, ?_, ?_⟩
  · intro g
    cases g with
    | mk comp_n pres_comul chain_map =>
      dsimp only [fromTw, toTw]
      congr 1
      funext n
      induction n with
      | zero =>
        dsimp only [twToBarFun]
        refine (C.assoc (C.lUnitor A.obj).inv (C.lUnitor A.obj).hom (comp_n 0)).symm.trans ?_
        have hinv : C.comp (C.lUnitor A.obj).inv (C.lUnitor A.obj).hom = C.id (tensorPow C A.obj 1) :=
          (C.lUnitor A.obj).inv_hom
        exact (congrArg (fun u => C.comp u (comp_n 0)) hinv).trans (C.id_comp (comp_n 0))
      | succ n ih =>
        dsimp only [twToBarFun]
        rw [ih]
        have hm : C.comp (C.tensorMap (C.id (tensorPow C A.obj (n + 1))) (C.lUnitor A.obj).inv) (comp_n (n + 1)) =
          C.comp (C.tensorMap (comp_n n) (comp_n 0)) K.comul := by
          rw [← tri_deconcat_unit (tensorPow C A.obj (n + 1)) A.obj]
          exact pres_comul n 0
        have h1 := congrArg (C.comp (C.tensorMap (C.id (tensorPow C A.obj (n + 1))) (C.lUnitor A.obj).hom)) hm
        have hL : C.comp (C.tensorMap (C.id (tensorPow C A.obj (n + 1))) (C.lUnitor A.obj).hom)
            (C.comp (C.tensorMap (C.id (tensorPow C A.obj (n + 1))) (C.lUnitor A.obj).inv) (comp_n (n + 1))) =
            comp_n (n + 1) := by
          refine (C.assoc _ _ _).symm.trans ?_
          have hid : C.comp (C.tensorMap (C.id (tensorPow C A.obj (n + 1))) (C.lUnitor A.obj).hom)
              (C.tensorMap (C.id (tensorPow C A.obj (n + 1))) (C.lUnitor A.obj).inv) =
              C.id (tensorPow C A.obj (n + 2)) := by
            rw [← C.tensorMap_comp, C.id_comp, (C.lUnitor A.obj).hom_inv, C.tensorMap_id]; rfl
          exact (congrArg (fun u => C.comp u (comp_n (n + 1))) hid).trans (C.id_comp (comp_n (n + 1)))
        have hR : C.comp (C.tensorMap (C.id (tensorPow C A.obj (n + 1))) (C.lUnitor A.obj).hom)
            (C.comp (C.tensorMap (comp_n n) (comp_n 0)) K.comul) =
            C.comp (C.tensorMap (comp_n n) (C.comp (C.lUnitor A.obj).hom (comp_n 0))) K.comul := by
          refine (C.assoc _ _ _).symm.trans (congrArg (fun u => C.comp u K.comul) ?_)
          exact (C.tensorMap_comp _ _ _ _).symm.trans (by rw [C.id_comp])
        exact (hL.symm.trans (h1.trans hR)).symm
  · intro τ
    cases τ with
    | mk toHom mc =>
      dsimp only [toTw, fromTw, twToBarFun, tensorPow]
      congr 1
      rw [← C.assoc (C.lUnitor A.obj).hom, (C.lUnitor A.obj).hom_inv, C.id_comp]

/-! ## 4. Part 3: Bar-Cobar Strong Deformation Retract via Basic Perturbation Lemma -/

private theorem cutEq_true_iff (m : Nat) (S T : Fin m → Bool) :
    cutEq m S T = true ↔ S = T := by
  induction m with
  | zero =>
    constructor
    · intro _; funext i; exact Fin.elim0 i
    · intro _; rfl
  | succ m ih =>
    dsimp only [cutEq]
    rw [Bool.and_eq_true, beq_iff_eq, ih]
    constructor
    · rintro ⟨hlast, hprev⟩
      funext i
      by_cases hi : i.val = m
      · have heq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hi
        rw [heq]; exact hlast
      · have hlt : i.val < m := by omega
        exact congrFun hprev ⟨i.val, hlt⟩
    · intro h
      subst h
      exact ⟨rfl, rfl⟩

private theorem cutEq_refl (m : Nat) (S : Fin m → Bool) : cutEq m S S = true :=
  (cutEq_true_iff m S S).mpr rfl

private theorem cutEq_symm (m : Nat) (S T : Fin m → Bool) : cutEq m S T = cutEq m T S := by
  cases h : cutEq m S T
  · cases h2 : cutEq m T S
    · rfl
    · have heq := (cutEq_true_iff m T S).mp h2
      rw [heq, cutEq_refl] at h
      exact Bool.noConfusion h
  · have heq := (cutEq_true_iff m S T).mp h
    rw [heq, cutEq_refl]

private theorem listHomSum_allCutSets_single {C : MonPreaddCat} {X Y : C.Obj}
    (m : Nat) (S₀ : Fin m → Bool) (f : (Fin m → Bool) → C.Hom X Y)
    (hzero : ∀ U, U ≠ S₀ → f U = C.zero X Y) :
    listHomSum ((allCutSets m).map f) = f S₀ := by
  induction m with
  | zero =>
    dsimp only [allCutSets, List.map, listHomSum]
    rw [add_zero_hom]
    have hfun : (fun i : Fin 0 => Fin.elim0 i) = S₀ := by funext i; exact Fin.elim0 i
    rw [hfun]
  | succ m ih =>
    dsimp only [allCutSets]
    rw [List.map_append, listHomSum_append, List.map_map, List.map_map]
    let S₀' : Fin m → Bool := fun i => S₀ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    cases hlast : S₀ ⟨m, Nat.lt_succ_self m⟩
    · -- S₀ m = false: right list is all zero!
      have hR : listHomSum ((allCutSets m).map (f ∘ fun S i => if h : i.val < m then S ⟨i.val, h⟩ else true)) =
          C.zero X Y := by
        apply listHomSum_zero
        intro S _
        apply hzero
        intro heq
        have hv := congrFun heq ⟨m, Nat.lt_succ_self m⟩
        dsimp only at hv
        have hnot : ¬ (m < m) := Nat.lt_irrefl m
        simp only [hnot, ↓reduceDIte, hlast] at hv
        exact Bool.noConfusion hv
      rw [hR, add_zero_hom]
      have hL := ih S₀' (f ∘ fun S i => if h : i.val < m then S ⟨i.val, h⟩ else false) (by
        intro U hne
        apply hzero
        intro heq
        apply hne
        funext i
        have hv := congrFun heq ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        dsimp only at hv
        simp only [i.isLt, ↓reduceDIte] at hv
        exact hv)
      rw [hL]
      dsimp only [Function.comp]
      congr 1
      funext i
      by_cases hi : i.val < m
      · simp only [hi, ↓reduceDIte, S₀']
      · simp only [hi, ↓reduceDIte]
        have heq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by have := i.isLt; dsimp only; omega)
        rw [heq, hlast]
    · -- S₀ m = true: left list is all zero!
      have hL : listHomSum ((allCutSets m).map (f ∘ fun S i => if h : i.val < m then S ⟨i.val, h⟩ else false)) =
          C.zero X Y := by
        apply listHomSum_zero
        intro S _
        apply hzero
        intro heq
        have hv := congrFun heq ⟨m, Nat.lt_succ_self m⟩
        dsimp only at hv
        have hnot : ¬ (m < m) := Nat.lt_irrefl m
        simp only [hnot, ↓reduceDIte, hlast] at hv
        exact Bool.noConfusion hv
      rw [hL, C.zero_add]
      have hR := ih S₀' (f ∘ fun S i => if h : i.val < m then S ⟨i.val, h⟩ else true) (by
        intro U hne
        apply hzero
        intro heq
        apply hne
        funext i
        have hv := congrFun heq ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        dsimp only at hv
        simp only [i.isLt, ↓reduceDIte] at hv
        exact hv)
      rw [hR]
      dsimp only [Function.comp]
      congr 1
      funext i
      by_cases hi : i.val < m
      · simp only [hi, ↓reduceDIte, S₀']
      · simp only [hi, ↓reduceDIte]
        have heq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by have := i.isLt; dsimp only; omega)
        rw [heq, hlast]

private theorem homSum_cast {C : MonPreaddCat} {X Y : C.Obj} {n m : Nat} (h : n = m)
    (f : Fin n → C.Hom X Y) :
    homSum n f = homSum m (fun i => f ⟨i.val, h ▸ i.isLt⟩) := by
  subst h; exact homSum_congr (fun _ => rfl)

private def bcZero {C : MonPreaddCat} (A : NonUnitalAlg C) : BCEnd A :=
  fun m₁ m₂ _ _ => C.zero (tensorPow C A.obj (m₁ + 1)) (tensorPow C A.obj (m₂ + 1))

private def bcNeg {C : MonPreaddCat} {A : NonUnitalAlg C} (F : BCEnd A) : BCEnd A :=
  fun m₁ m₂ S T => C.neg (F m₁ m₂ S T)

private def IsLenNonInc {C : MonPreaddCat} {A : NonUnitalAlg C} (F : BCEnd A) : Prop :=
  ∀ m₁ m₂ S T, m₁ < m₂ → F m₁ m₂ S T = C.zero (tensorPow C A.obj (m₁ + 1)) (tensorPow C A.obj (m₂ + 1))

private theorem bcId_nonInc {C : MonPreaddCat} (A : NonUnitalAlg C) : IsLenNonInc (bcId A) := by
  intro m₁ m₂ S T hlt
  dsimp only [bcId]
  have hne : m₁ ≠ m₂ := by omega
  simp only [hne, ↓reduceDIte]

private theorem bcDiffCobar_nonInc {C : MonPreaddCat} (A : NonUnitalAlg C) :
    IsLenNonInc (bcDiffCobar A) := by
  intro m₁ m₂ S T hlt
  dsimp only [bcDiffCobar]
  have hne : m₁ ≠ m₂ := by omega
  simp only [hne, ↓reduceDIte]

private theorem bcDiffBar_nonInc {C : MonPreaddCat} (A : NonUnitalAlg C) :
    IsLenNonInc (bcDiffBar A) := by
  intro m₁ m₂ S T hlt
  dsimp only [bcDiffBar]
  have hne : m₁ ≠ m₂ + 1 := by omega
  simp only [hne, ↓reduceDIte]

private theorem bcAdd_nonInc {C : MonPreaddCat} {A : NonUnitalAlg C} {F G : BCEnd A}
    (hF : IsLenNonInc F) (hG : IsLenNonInc G) : IsLenNonInc (bcAdd F G) := by
  intro m₁ m₂ S T hlt
  dsimp only [bcAdd]
  rw [hF m₁ m₂ S T hlt, hG m₁ m₂ S T hlt, C.zero_add]

private theorem bcNeg_nonInc {C : MonPreaddCat} {A : NonUnitalAlg C} {F : BCEnd A}
    (hF : IsLenNonInc F) : IsLenNonInc (bcNeg F) := by
  intro m₁ m₂ S T hlt
  dsimp only [bcNeg]
  rw [hF m₁ m₂ S T hlt, neg_zero_hom]

private theorem bcComp_nonInc {C : MonPreaddCat} {A : NonUnitalAlg C} {G F : BCEnd A}
    (hG : IsLenNonInc G) : IsLenNonInc (bcComp G F) := by
  intro m₁ m₂ S T hlt
  dsimp only [bcComp]
  apply homSum_zero
  intro k
  apply listHomSum_zero
  intro U _
  rw [hG k.val m₂ U T (by omega), comp_zero_left]

private theorem bcEnd_ext {C : MonPreaddCat} {A : NonUnitalAlg C} {F G : BCEnd A}
    (h : ∀ m₁ m₂ S T, F m₁ m₂ S T = G m₁ m₂ S T) : F = G := by
  funext m₁ m₂ S T
  exact h m₁ m₂ S T

private theorem bcComp_add_left {C : MonPreaddCat} {A : NonUnitalAlg C} (G₁ G₂ F : BCEnd A) :
    bcComp (bcAdd G₁ G₂) F = bcAdd (bcComp G₁ F) (bcComp G₂ F) := by
  apply bcEnd_ext; intro m₁ m₂ S T
  dsimp only [bcComp, bcAdd]
  rw [← homSum_add]
  apply homSum_congr; intro k
  rw [← listHomSum_add]
  apply listHomSum_congr; intro U
  exact C.comp_add_left _ _ _

private theorem bcComp_add_right {C : MonPreaddCat} {A : NonUnitalAlg C} (G F₁ F₂ : BCEnd A) :
    bcComp G (bcAdd F₁ F₂) = bcAdd (bcComp G F₁) (bcComp G F₂) := by
  apply bcEnd_ext; intro m₁ m₂ S T
  dsimp only [bcComp, bcAdd]
  rw [← homSum_add]
  apply homSum_congr; intro k
  rw [← listHomSum_add]
  apply listHomSum_congr; intro U
  exact C.comp_add_right _ _ _

private theorem bcComp_neg_left {C : MonPreaddCat} {A : NonUnitalAlg C} (G F : BCEnd A) :
    bcComp (bcNeg G) F = bcNeg (bcComp G F) := by
  apply bcEnd_ext; intro m₁ m₂ S T
  dsimp only [bcComp, bcNeg]
  rw [← homSum_neg]
  apply homSum_congr; intro k
  rw [← listHomSum_neg]
  apply listHomSum_congr; intro U
  exact comp_neg_left _ _

private theorem bcComp_neg_right {C : MonPreaddCat} {A : NonUnitalAlg C} (G F : BCEnd A) :
    bcComp G (bcNeg F) = bcNeg (bcComp G F) := by
  apply bcEnd_ext; intro m₁ m₂ S T
  dsimp only [bcComp, bcNeg]
  rw [← homSum_neg]
  apply homSum_congr; intro k
  rw [← listHomSum_neg]
  apply listHomSum_congr; intro U
  exact comp_neg_right _ _

private theorem bcComp_id_left {C : MonPreaddCat} {A : NonUnitalAlg C} (F : BCEnd A)
    (hF : IsLenNonInc F) : bcComp (bcId A) F = F := by
  apply bcEnd_ext; intro m₁ m₂ S T
  dsimp only [bcComp]
  by_cases hle : m₂ ≤ m₁
  · rw [homSum_single (m₁ + 1) ⟨m₂, by omega⟩]
    · rw [listHomSum_allCutSets_single m₂ T]
      · dsimp only [bcId]
        simp only [↓reduceDIte, cutEq_refl, ↓reduceIte]
        exact C.id_comp _
      · intro U hne
        dsimp only [bcId]
        simp only [↓reduceDIte]
        have hfalse : cutEq m₂ U T = false := by
          cases h : cutEq m₂ U T
          · rfl
          · exact False.elim (hne ((cutEq_true_iff m₂ U T).mp h))
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
        exact comp_zero_left _
    · intro k hne
      apply listHomSum_zero; intro U _
      dsimp only [bcId]
      have hne' : k.val ≠ m₂ := hne
      simp only [hne', ↓reduceDIte, comp_zero_left]
  · rw [hF m₁ m₂ S T (by omega)]
    apply homSum_zero; intro k
    apply listHomSum_zero; intro U _
    dsimp only [bcId]
    have hne : k.val ≠ m₂ := by omega
    simp only [hne, ↓reduceDIte, comp_zero_left]

private theorem bcComp_id_right {C : MonPreaddCat} {A : NonUnitalAlg C} (G : BCEnd A) :
    bcComp G (bcId A) = G := by
  apply bcEnd_ext; intro m₁ m₂ S T
  dsimp only [bcComp]
  rw [homSum_single (m₁ + 1) ⟨m₁, Nat.lt_succ_self m₁⟩]
  · rw [listHomSum_allCutSets_single m₁ S]
    · dsimp only [bcId]
      simp only [↓reduceDIte, cutEq_refl, ↓reduceIte]
      exact C.comp_id _
    · intro U hne
      dsimp only [bcId]
      simp only [↓reduceDIte]
      have hfalse : cutEq m₁ S U = false := by
        cases h : cutEq m₁ S U
        · rfl
        · exact False.elim (hne ((cutEq_true_iff m₁ S U).mp h).symm)
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
      exact comp_zero_right _
  · intro k hne
    apply listHomSum_zero; intro U _
    dsimp only [bcId]
    have hne' : m₁ ≠ k.val := fun h => hne h.symm
    simp only [hne', ↓reduceDIte, comp_zero_right]

private theorem bcComp_assoc {C : MonPreaddCat} {A : NonUnitalAlg C} (H G F : BCEnd A)
    (hG : IsLenNonInc G) :
    bcComp (bcComp H G) F = bcComp H (bcComp G F) := by
  apply bcEnd_ext; intro m₁ m₂ S T
  dsimp only [bcComp]
  -- Expand LHS: sum over j ≤ m₁, U : CutSet j, i ≤ j, V : CutSet i
  -- Expand RHS: sum over i ≤ m₁, V : CutSet i, j ≤ m₁, U : CutSet j
  -- Since G j i U V = 0 when j < i, restricting i ≤ j vs i ≤ m₁ gives the exact same sum!
  have hL : homSum (m₁ + 1) (fun j =>
      listHomSum ((allCutSets j.val).map (fun U =>
        C.comp (homSum (j.val + 1) (fun i =>
          listHomSum ((allCutSets i.val).map (fun V => C.comp (H i.val m₂ V T) (G j.val i.val U V)))))
          (F m₁ j.val S U)))) =
      homSum (m₁ + 1) (fun j =>
        homSum (m₁ + 1) (fun i =>
          listHomSum ((allCutSets j.val).map (fun U =>
            listHomSum ((allCutSets i.val).map (fun V =>
              C.comp (H i.val m₂ V T) (C.comp (G j.val i.val U V) (F m₁ j.val S U)))))))) := by
    apply homSum_congr; intro j
    rw [← listHomSum_homSum_swap]
    apply listHomSum_congr; intro U
    rw [comp_homSum_left]
    -- Extend sum over i < j.val + 1 to i < m₁ + 1 using G j i = 0 for i > j
    have hpad : homSum (j.val + 1) (fun i =>
        C.comp (listHomSum ((allCutSets i.val).map (fun V => C.comp (H i.val m₂ V T) (G j.val i.val U V))))
          (F m₁ j.val S U)) =
        homSum (m₁ + 1) (fun i =>
          listHomSum ((allCutSets i.val).map (fun V =>
            C.comp (H i.val m₂ V T) (C.comp (G j.val i.val U V) (F m₁ j.val S U))))) := by
      have hlen : m₁ + 1 = (j.val + 1) + (m₁ - j.val) := by omega
      have hzero_tail : homSum (m₁ - j.val) (fun t =>
          listHomSum ((allCutSets (j.val + 1 + t.val)).map (fun V =>
            C.comp (H (j.val + 1 + t.val) m₂ V T) (C.comp (G j.val (j.val + 1 + t.val) U V) (F m₁ j.val S U))))) =
          C.zero _ _ := by
        apply homSum_zero; intro t
        apply listHomSum_zero; intro V _
        rw [hG j.val (j.val + 1 + t.val) U V (by omega), comp_zero_left, comp_zero_right]
      have hsp := homSum_split (j.val + 1) (m₁ - j.val) (fun i =>
          listHomSum ((allCutSets i.val).map (fun V =>
            C.comp (H i.val m₂ V T) (C.comp (G j.val i.val U V) (F m₁ j.val S U)))))
      rw [hzero_tail, add_zero_hom] at hsp
      have hcast : homSum (m₁ + 1) (fun i =>
          listHomSum ((allCutSets i.val).map (fun V =>
            C.comp (H i.val m₂ V T) (C.comp (G j.val i.val U V) (F m₁ j.val S U))))) =
          homSum ((j.val + 1) + (m₁ - j.val)) (fun i =>
            listHomSum ((allCutSets i.val).map (fun V =>
              C.comp (H i.val m₂ V T) (C.comp (G j.val i.val U V) (F m₁ j.val S U))))) :=
        homSum_cast hlen _
      rw [hcast, hsp]
      apply homSum_congr; intro i
      rw [comp_listHomSum_left]
      apply listHomSum_congr; intro V
      exact C.assoc _ _ _
    exact hpad
  rw [hL, homSum_swap]
  apply homSum_congr; intro i
  rw [homSum_congr (fun j => listHomSum_swap (allCutSets j.val) (allCutSets i.val) _)]
  rw [← listHomSum_homSum_swap]
  apply listHomSum_congr; intro V
  rw [comp_homSum_right]
  apply homSum_congr; intro j
  rw [comp_listHomSum_right]

/-! ### Exact Matrix Evaluation of `bcDiffCobar`, `bcDiffBar`, and Unperturbed Homotopy `bcH0` -/

private theorem countFalseBefore_setCutTrue {m : Nat} (S : Fin m → Bool) (i : Fin m)
    (hi : S i = false) (k : Nat) :
    countFalseBefore m (setCutTrue S i) k =
      if i.val < k then countFalseBefore m S k - 1 else countFalseBefore m S k := by
  induction k with
  | zero =>
    dsimp only [countFalseBefore]
    have hnot : ¬ (i.val < 0) := Nat.not_lt_zero _
    simp only [hnot, ↓reduceIte]
  | succ k ih =>
    dsimp only [countFalseBefore]
    rw [ih]
    by_cases hlt : i.val < k
    · have hlt' : i.val < k + 1 := by omega
      have hne : k ≠ i.val := by omega
      have hpos : 1 ≤ countFalseBefore m S k := by
        have hlem : ∀ n, i.val < n → 1 ≤ countFalseBefore m S n := by
          intro n
          induction n with
          | zero => intro h; omega
          | succ n ihn =>
            intro h
            dsimp only [countFalseBefore]
            by_cases hni : n = i.val
            · have hnm : n < m := by omega
              have hfin : (⟨n, hnm⟩ : Fin m) = i := Fin.ext hni
              simp only [hnm, ↓reduceDIte, hfin, hi, Bool.false_eq_true, ↓reduceIte]
              omega
            · have := ihn (by omega); omega
        exact hlem k hlt
      simp only [hlt, hlt', ↓reduceIte]
      by_cases hkm : k < m
      · simp only [hkm, ↓reduceDIte, setCutTrue, hne, ↓reduceIte]
        omega
      · simp only [hkm, ↓reduceDIte]
        omega
    · by_cases heq : i.val = k
      · have hlt' : i.val < k + 1 := by omega
        have hkm : k < m := by omega
        have hfin : (⟨k, hkm⟩ : Fin m) = i := Fin.ext heq.symm
        simp only [hkm, ↓reduceDIte, setCutTrue, hfin, hi, Bool.false_eq_true]
        rw [if_neg hlt, if_pos hlt', if_pos heq.symm, if_pos rfl,
            if_neg (by decide : ¬ False)]
        omega
      · have hlt' : ¬ (i.val < k + 1) := by omega
        have hne : k ≠ i.val := by omega
        simp only [hlt, hlt', ↓reduceIte]
        by_cases hkm : k < m
        · simp only [hkm, ↓reduceDIte, setCutTrue, hne, ↓reduceIte]
        · simp only [hkm, ↓reduceDIte]

private theorem countFalseBefore_deleteCut {m : Nat} (S : Fin (m + 1) → Bool) (i : Fin (m + 1))
    (hi : S i = false) (k : Nat) :
    countFalseBefore m (deleteCut m S i) k =
      if k ≤ i.val then countFalseBefore (m + 1) S k
      else countFalseBefore (m + 1) S (k + 1) - 1 := by
  induction k with
  | zero =>
    dsimp only [countFalseBefore]
    have hle : 0 ≤ i.val := Nat.zero_le _
    simp only [hle, ↓reduceIte]
  | succ k ih =>
    dsimp only [countFalseBefore]
    rw [ih]
    by_cases hk : k + 1 ≤ i.val
    · have hk0 : k ≤ i.val := by omega
      have hkm : k < m := by omega
      have hkm1 : k < m + 1 := by omega
      have hki : k < i.val := by omega
      simp only [hk, hk0, hkm, hkm1, ↓reduceIte, ↓reduceDIte, deleteCut, hki]
    · by_cases hkeq : k = i.val
      · have hk0 : k ≤ i.val := by omega
        have hkm1 : k < m + 1 := by omega
        have hfin : (⟨k, hkm1⟩ : Fin (m + 1)) = i := Fin.ext hkeq
        simp only [hk, hk0, ↓reduceIte, hkm1, ↓reduceDIte, hfin, hi, Bool.false_eq_true]
        by_cases hkm : k < m
        · have hkm2 : k + 1 < m + 1 := by omega
          have hnot : ¬ (k < i.val) := by omega
          simp only [hkm, hkm2, ↓reduceDIte, deleteCut, hnot]
          cases S ⟨k + 1, hkm2⟩ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
        · have hkm2 : ¬ (k + 1 < m + 1) := by omega
          simp only [hkm, hkm2, ↓reduceDIte]
          omega
      · have hk0 : ¬ (k ≤ i.val) := by omega
        have hpos : 1 ≤ countFalseBefore (m + 1) S (k + 1) := by
          have hlem : ∀ n, i.val < n → 1 ≤ countFalseBefore (m + 1) S n := by
            intro n
            induction n with
            | zero => intro h; omega
            | succ n ihn =>
              intro h
              dsimp only [countFalseBefore]
              by_cases hni : n = i.val
              · have hnm : n < m + 1 := by omega
                have hfin : (⟨n, hnm⟩ : Fin (m + 1)) = i := Fin.ext hni
                simp only [hnm, ↓reduceDIte, hfin, hi, Bool.false_eq_true, ↓reduceIte]
                omega
              · have := ihn (by omega); omega
          exact hlem (k + 1) (by omega)
        simp only [hk, hk0, ↓reduceIte]
        have hstep : countFalseBefore (m + 1) S (k + 1) =
            countFalseBefore (m + 1) S k + (if h : k < m + 1 then if S ⟨k, h⟩ = true then 0 else 1 else 0) := rfl
        by_cases hkm : k < m
        · have hkm2 : k + 1 < m + 1 := by omega
          have hnot : ¬ (k < i.val) := by omega
          simp only [hkm, hkm2, ↓reduceDIte, deleteCut, hnot]
          cases S ⟨k + 1, hkm2⟩ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
        · have hkm2 : ¬ (k + 1 < m + 1) := by omega
          simp only [hkm, hkm2, ↓reduceDIte]
          omega

private theorem setCutTrue_comm {m : Nat} (S : Fin m → Bool) (i j : Fin m) :
    setCutTrue (setCutTrue S i) j = setCutTrue (setCutTrue S j) i := by
  funext t
  dsimp only [setCutTrue]
  by_cases h1 : t.val = j.val
  · by_cases h2 : t.val = i.val
    · rw [if_pos h1, if_pos h2]
    · rw [if_pos h1, if_neg h2, if_pos h1]
  · by_cases h2 : t.val = i.val
    · rw [if_neg h1, if_pos h2, if_pos h2]
    · rw [if_neg h1, if_neg h2, if_neg h2, if_neg h1]

private theorem deleteCut_deleteCut {m : Nat} (S : Fin (m + 2) → Bool)
    (i : Fin (m + 1)) (j : Fin (m + 2)) (hlt : i.val < j.val) :
    deleteCut m (deleteCut (m + 1) S j) i =
      deleteCut m (deleteCut (m + 1) S ⟨i.val, by omega⟩) ⟨j.val - 1, by omega⟩ := by
  funext t
  dsimp only [deleteCut]
  by_cases h1 : t.val < i.val
  · have h2 : t.val < j.val := by omega
    have h3 : t.val < j.val - 1 := by omega
    simp only [h1, h2, h3, ↓reduceDIte]
  · by_cases h2 : t.val < j.val - 1
    · have h3 : t.val + 1 < j.val := by omega
      simp only [h1, h2, h3, ↓reduceDIte]
    · have h3 : ¬ (t.val + 1 < j.val) := by omega
      have h4 : ¬ (t.val + 1 < i.val) := by omega
      simp only [h1, h2, h3, h4, ↓reduceDIte]

private theorem deleteCut_setCutTrue_lt {m : Nat} (S : Fin (m + 1) → Bool)
    (i j : Fin (m + 1)) (hlt : i.val < j.val) :
    deleteCut m (setCutTrue S j) i = setCutTrue (deleteCut m S i) ⟨j.val - 1, by omega⟩ := by
  funext t
  dsimp only [deleteCut, setCutTrue]
  by_cases h1 : t.val < i.val
  · have hne1 : t.val ≠ j.val := by omega
    have hne2 : t.val ≠ j.val - 1 := by omega
    simp only [h1, hne1, hne2, ↓reduceDIte, ↓reduceIte]
  · by_cases h2 : t.val = j.val - 1
    · have heq : t.val + 1 = j.val := by omega
      rw [dif_neg h1, if_pos heq, if_pos h2]
    · have hne : t.val + 1 ≠ j.val := by omega
      rw [dif_neg h1, if_neg hne, if_neg h2, dif_neg h1]

private theorem deleteCut_setCutTrue_gt {m : Nat} (S : Fin (m + 1) → Bool)
    (i j : Fin (m + 1)) (hgt : j.val < i.val) :
    deleteCut m (setCutTrue S j) i = setCutTrue (deleteCut m S i) ⟨j.val, by omega⟩ := by
  funext t
  dsimp only [deleteCut, setCutTrue]
  by_cases h1 : t.val < i.val
  · by_cases h2 : t.val = j.val
    · rw [dif_pos h1, if_pos h2, if_pos h2]
    · rw [dif_pos h1, if_neg h2, if_neg h2, dif_pos h1]
  · have hne1 : t.val + 1 ≠ j.val := by omega
    have hne2 : t.val ≠ j.val := by omega
    simp only [h1, hne1, hne2, ↓reduceDIte, ↓reduceIte]

private theorem bcComp_diffCobar_right {C : MonPreaddCat} {A : NonUnitalAlg C}
    (G : BCEnd A) (m₁ m₂ : Nat) (S : Fin m₁ → Bool) (T : Fin m₂ → Bool) :
    bcComp G (bcDiffCobar A) m₁ m₂ S T =
      homSum m₁ (fun i =>
        if S i = false then
          signHom (countFalseBefore m₁ S i.val) (G m₁ m₂ (setCutTrue S i) T)
        else
          C.zero (tensorPow C A.obj (m₁ + 1)) (tensorPow C A.obj (m₂ + 1))) := by
  dsimp only [bcComp]
  rw [homSum_single (m₁ + 1) ⟨m₁, Nat.lt_succ_self m₁⟩]
  · dsimp only [bcDiffCobar]
    simp only [↓reduceDIte]
    have hcongr : listHomSum ((allCutSets m₁).map (fun U =>
        C.comp (G m₁ m₂ U T) (homSum m₁ (fun i =>
          if S i = false ∧ cutEq m₁ U (setCutTrue S i) = true then
            signHom (countFalseBefore m₁ S i.val) (C.id (tensorPow C A.obj (m₁ + 1)))
          else C.zero (tensorPow C A.obj (m₁ + 1)) (tensorPow C A.obj (m₁ + 1)))))) =
        listHomSum ((allCutSets m₁).map (fun U => homSum m₁ (fun i =>
          C.comp (G m₁ m₂ U T) (if S i = false ∧ cutEq m₁ U (setCutTrue S i) = true then
            signHom (countFalseBefore m₁ S i.val) (C.id (tensorPow C A.obj (m₁ + 1)))
          else C.zero (tensorPow C A.obj (m₁ + 1)) (tensorPow C A.obj (m₁ + 1)))))) :=
      by apply listHomSum_congr; intro U; exact comp_homSum_right m₁ _ _
    refine hcongr.trans ?_
    rw [listHomSum_homSum_swap]
    apply homSum_congr; intro i
    by_cases hi : S i = false
    · simp only [hi, true_and, ↓reduceIte]
      rw [listHomSum_allCutSets_single m₁ (setCutTrue S i)]
      · simp only [cutEq_refl, ↓reduceIte, signHom_comp_right, C.comp_id]
      · intro U hne
        have hf : cutEq m₁ U (setCutTrue S i) = false := by
          cases h : cutEq m₁ U (setCutTrue S i)
          · rfl
          · exact False.elim (hne ((cutEq_true_iff m₁ U _).mp h))
        simp only [hf, Bool.false_eq_true, ↓reduceIte, comp_zero_right]
    · rw [if_neg hi]
      exact listHomSum_zero (allCutSets m₁) _ (fun _ _ => by rw [if_neg (fun h => hi h.1), comp_zero_right])
  · intro k hne
    apply listHomSum_zero; intro U _
    dsimp only [bcDiffCobar]
    have hne' : m₁ ≠ k.val := fun h => hne h.symm
    simp only [hne', ↓reduceDIte, comp_zero_right]

private theorem bcComp_diffBar_right {C : MonPreaddCat} {A : NonUnitalAlg C}
    (G : BCEnd A) (m₁ m₂ : Nat) (S : Fin m₁ → Bool) (T : Fin m₂ → Bool) :
    bcComp G (bcDiffBar A) m₁ m₂ S T =
      match m₁, S with
      | 0, _ => C.zero (tensorPow C A.obj 1) (tensorPow C A.obj (m₂ + 1))
      | m + 1, S =>
        homSum (m + 1) (fun i =>
          if S i = false then
            C.neg (signHom (countFalseBefore (m + 1) S i.val)
              (C.comp (G m m₂ (deleteCut m S i) T) (innerMulFace A.mul (m + 1) i)))
          else
            C.zero (tensorPow C A.obj (m + 2)) (tensorPow C A.obj (m₂ + 1))) := by
  cases m₁ with
  | zero =>
    dsimp only [bcComp, homSum]
    rw [C.zero_add]
    apply listHomSum_zero; intro U _
    dsimp only [bcDiffBar]
    exact comp_zero_right _
  | succ m =>
    dsimp only [bcComp]
    rw [homSum_single (m + 2) ⟨m, by omega⟩]
    · dsimp only [bcDiffBar]
      simp only [↓reduceDIte]
      have hcongr : listHomSum ((allCutSets m).map (fun U =>
          C.comp (G m m₂ U T) (homSum (m + 1) (fun i =>
            if S i = false ∧ cutEq m U (deleteCut m S i) = true then
              C.neg (signHom (countFalseBefore (m + 1) S i.val) (innerMulFace A.mul (m + 1) i))
            else C.zero (tensorPow C A.obj (m + 2)) (tensorPow C A.obj (m + 1)))))) =
          listHomSum ((allCutSets m).map (fun U => homSum (m + 1) (fun i =>
            C.comp (G m m₂ U T) (if S i = false ∧ cutEq m U (deleteCut m S i) = true then
              C.neg (signHom (countFalseBefore (m + 1) S i.val) (innerMulFace A.mul (m + 1) i))
            else C.zero (tensorPow C A.obj (m + 2)) (tensorPow C A.obj (m + 1)))))) :=
        by apply listHomSum_congr; intro U; exact comp_homSum_right (m + 1) _ _
      refine hcongr.trans ?_
      rw [listHomSum_homSum_swap]
      apply homSum_congr; intro i
      by_cases hi : S i = false
      · simp only [hi, true_and, ↓reduceIte]
        rw [listHomSum_allCutSets_single m (deleteCut m S i)]
        · simp only [cutEq_refl, ↓reduceIte, comp_neg_right, signHom_comp_right]
        · intro U hne
          have hf : cutEq m U (deleteCut m S i) = false := by
            cases h : cutEq m U (deleteCut m S i)
            · rfl
            · exact False.elim (hne ((cutEq_true_iff m U _).mp h))
          simp only [hf, Bool.false_eq_true, ↓reduceIte, comp_zero_right]
      · rw [if_neg hi]
        exact listHomSum_zero (allCutSets m) _ (fun _ _ => by rw [if_neg (fun h => hi h.1), comp_zero_right])
    · intro k hne
      apply listHomSum_zero; intro U _
      dsimp only [bcDiffBar]
      have hne' : m + 1 ≠ k.val + 1 := fun h => hne (Nat.succ.inj h).symm
      simp only [hne', ↓reduceDIte, comp_zero_right]

private theorem bcDiffCobar_sq_zero {C : MonPreaddCat} (A : NonUnitalAlg C) :
    bcComp (bcDiffCobar A) (bcDiffCobar A) = bcZero A := by
  apply bcEnd_ext; intro m₁ m₂ S T
  rw [bcComp_diffCobar_right]
  by_cases hm : m₁ = m₂
  · subst hm
    dsimp only [bcDiffCobar, bcZero]
    simp only [↓reduceDIte]
    -- Double sum over i, j : Fin m₁; for i = j, (setCutTrue S i) i = true so term is 0;
    -- for i ≠ j, terms (i, j) and (j, i) have opposite signs!
    let term : Fin m₁ → Fin m₁ → C.Hom (tensorPow C A.obj (m₁ + 1)) (tensorPow C A.obj (m₁ + 1)) :=
      fun i j =>
        if S i = false ∧ S j = false ∧ i.val ≠ j.val ∧ cutEq m₁ T (setCutTrue (setCutTrue S i) j) = true then
          signHom (countFalseBefore m₁ S i.val)
            (signHom (countFalseBefore m₁ (setCutTrue S i) j.val) (C.id _))
        else C.zero _ _
    have hrew : homSum m₁ (fun i =>
        if S i = false then
          signHom (countFalseBefore m₁ S i.val)
            (homSum m₁ (fun j =>
              if setCutTrue S i j = false ∧ cutEq m₁ T (setCutTrue (setCutTrue S i) j) = true then
                signHom (countFalseBefore m₁ (setCutTrue S i) j.val) (C.id _)
              else C.zero _ _))
        else C.zero _ _) =
        homSum m₁ (fun i => homSum m₁ (fun j => term i j)) := by
      apply homSum_congr; intro i
      by_cases hi : S i = false
      · simp only [hi, ↓reduceIte, signHom_homSum]
        apply homSum_congr; intro j
        dsimp only [term]
        by_cases hij : i.val = j.val
        · have hs : setCutTrue S i j = true := by
            dsimp only [setCutTrue]; simp only [hij.symm, ↓reduceIte]
          simp only [hs, Bool.true_eq_false, false_and, ↓reduceIte, signHom_zero_hom, hij, ne_eq, not_true_eq_false, and_false]
        · have hs : setCutTrue S i j = S j := by
            dsimp only [setCutTrue]
            have hne : j.val ≠ i.val := fun h => hij h.symm
            simp only [hne, ↓reduceIte]
          rw [hs]
          by_cases hj : S j = false
          · by_cases hcut : cutEq m₁ T (setCutTrue (setCutTrue S i) j) = true
            · simp only [hi, hj, hij, hcut, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
            · rw [if_neg (fun h => hcut h.2), if_neg (fun h => hcut h.2.2.2), signHom_zero_hom]
          · rw [if_neg (fun h => hj h.1), if_neg (fun h => hj h.2.1), signHom_zero_hom]
      · rw [if_neg hi]
        exact (homSum_zero m₁ _ (fun j => by dsimp only [term]; rw [if_neg (fun h => hi h.1)])).symm
    refine hrew.trans ?_
    -- Show term i j + term j i = 0, so double sum = 0 (split into i < j and i ≥ j)
    have hanti : ∀ i j : Fin m₁, term i j = C.neg (term j i) := by
      intro i j
      dsimp only [term]
      by_cases hcond : S i = false ∧ S j = false ∧ i.val ≠ j.val ∧ cutEq m₁ T (setCutTrue (setCutTrue S i) j) = true
      · rcases hcond with ⟨hi, hj, hne, hcut⟩
        have hcut' : cutEq m₁ T (setCutTrue (setCutTrue S j) i) = true := by
          rw [setCutTrue_comm]; exact hcut
        have hne' : j.val ≠ i.val := fun h => hne h.symm
        simp only [hi, hj, hne, hne', hcut, hcut', ne_eq, not_false_eq_true, and_self, ↓reduceIte]
        rw [countFalseBefore_setCutTrue S i hi j.val, countFalseBefore_setCutTrue S j hj i.val,
            ← signHom_add_idx, ← signHom_add_idx]
        by_cases hlt : i.val < j.val
        · have hgt : ¬ (j.val < i.val) := by omega
          simp only [hlt, hgt, ↓reduceIte]
          have hpos : 1 ≤ countFalseBefore m₁ S j.val := by
            have hlem : ∀ n, i.val < n → 1 ≤ countFalseBefore m₁ S n := by
              intro n; induction n with
              | zero => intro h; omega
              | succ n ihn =>
                intro h; dsimp only [countFalseBefore]
                by_cases hni : n = i.val
                · have hnm : n < m₁ := by omega
                  have hfin : (⟨n, hnm⟩ : Fin m₁) = i := Fin.ext hni
                  simp only [hnm, ↓reduceDIte, hfin, hi, Bool.false_eq_true, ↓reduceIte]; omega
                · have := ihn (by omega); omega
            exact hlem j.val hlt
          have hidx : countFalseBefore m₁ S j.val + countFalseBefore m₁ S i.val =
              (countFalseBefore m₁ S i.val + (countFalseBefore m₁ S j.val - 1)) + 1 := by omega
          rw [hidx, signHom_succ, neg_neg_hom]
        · have hgt : j.val < i.val := by omega
          simp only [hlt, hgt, ↓reduceIte]
          have hpos : 1 ≤ countFalseBefore m₁ S i.val := by
            have hlem : ∀ n, j.val < n → 1 ≤ countFalseBefore m₁ S n := by
              intro n; induction n with
              | zero => intro h; omega
              | succ n ihn =>
                intro h; dsimp only [countFalseBefore]
                by_cases hni : n = j.val
                · have hnm : n < m₁ := by omega
                  have hfin : (⟨n, hnm⟩ : Fin m₁) = j := Fin.ext hni
                  simp only [hnm, ↓reduceDIte, hfin, hj, Bool.false_eq_true, ↓reduceIte]; omega
                · have := ihn (by omega); omega
            exact hlem i.val hgt
          have hidx : countFalseBefore m₁ S i.val + countFalseBefore m₁ S j.val =
              (countFalseBefore m₁ S j.val + (countFalseBefore m₁ S i.val - 1)) + 1 := by omega
          rw [hidx, signHom_succ]
      · have hcond' : ¬ (S j = false ∧ S i = false ∧ j.val ≠ i.val ∧ cutEq m₁ T (setCutTrue (setCutTrue S j) i) = true) := by
          intro ⟨hj, hi, hne', hcut'⟩
          apply hcond
          refine ⟨hi, hj, fun h => hne' h.symm, ?_⟩
          rw [setCutTrue_comm]; exact hcut'
        simp only [hcond, hcond', ↓reduceIte, neg_zero_hom]
    -- Split double sum into i < j and i ≥ j
    let lo : Fin m₁ → Fin m₁ → C.Hom _ _ := fun i j => if i.val < j.val then term i j else C.zero _ _
    let hi : Fin m₁ → Fin m₁ → C.Hom _ _ := fun i j => if i.val < j.val then C.zero _ _ else term i j
    have hsp : ∀ i j, term i j = C.add (lo i j) (hi i j) := by
      intro i j; dsimp only [lo, hi]; split
      · exact (add_zero_hom _).symm
      · exact (C.zero_add _).symm
    rw [homSum_congr (fun i => homSum_congr (fun j => hsp i j)),
        homSum_congr (fun i => homSum_add m₁ (lo i) (hi i)), homSum_add]
    have hswap : homSum m₁ (fun i => homSum m₁ (lo i)) =
        C.neg (homSum m₁ (fun i => homSum m₁ (hi i))) := by
      rw [homSum_swap, ← homSum_neg]
      apply homSum_congr; intro i
      rw [← homSum_neg]
      apply homSum_congr; intro j
      dsimp only [lo, hi]
      by_cases hlt : j.val < i.val
      · have hnot : ¬ (i.val < j.val) := by omega
        simp only [hlt, hnot, ↓reduceIte]
        exact hanti j i
      · by_cases heq : i.val = j.val
        · have hnot : ¬ (i.val < j.val) := by omega
          simp only [hlt, hnot, ↓reduceIte]
          dsimp only [term]
          simp only [heq, ne_eq, not_true_eq_false, false_and, and_false, ↓reduceIte, neg_zero_hom]
        · have hgt : i.val < j.val := by omega
          simp only [hlt, hgt, ↓reduceIte, neg_zero_hom]
    rw [hswap, neg_add_hom]
  · dsimp only [bcDiffCobar, bcZero]
    simp only [hm, ↓reduceDIte]
    apply homSum_zero; intro i
    split
    · exact signHom_zero_hom _ _ _
    · rfl

private theorem bcDiffBar_sq_zero {C : MonPreaddCat} (A : NonUnitalAlg C) :
    bcComp (bcDiffBar A) (bcDiffBar A) = bcZero A := by
  apply bcEnd_ext; intro m₁ m₂ S T
  rw [bcComp_diffBar_right]
  cases m₁ with
  | zero => rfl
  | succ m =>
    by_cases hm : m = m₂ + 1
    · subst hm
      dsimp only [bcDiffBar, bcZero]
      simp only [↓reduceDIte]
      -- Expand double sum over j : Fin (m₂ + 2) and i : Fin (m₂ + 1)
      let g : Fin (m₂ + 1) → Fin (m₂ + 2) → C.Hom (tensorPow C A.obj (m₂ + 3)) (tensorPow C A.obj (m₂ + 1)) :=
        fun i j =>
          if h1 : S j = false ∧ deleteCut (m₂ + 1) S j i = false ∧
              cutEq m₂ T (deleteCut m₂ (deleteCut (m₂ + 1) S j) i) = true then
            signHom (countFalseBefore (m₂ + 2) S j.val)
              (signHom (countFalseBefore (m₂ + 1) (deleteCut (m₂ + 1) S j) i.val)
                (C.comp (innerMulFace A.mul (m₂ + 1) i) (innerMulFace A.mul (m₂ + 2) j)))
          else C.zero _ _
      have hrew : homSum (m₂ + 2) (fun j =>
          if S j = false then
            C.neg (signHom (countFalseBefore (m₂ + 2) S j.val)
              (C.comp (homSum (m₂ + 1) (fun i =>
                if deleteCut (m₂ + 1) S j i = false ∧ cutEq m₂ T (deleteCut m₂ (deleteCut (m₂ + 1) S j) i) = true then
                  C.neg (signHom (countFalseBefore (m₂ + 1) (deleteCut (m₂ + 1) S j) i.val) (innerMulFace A.mul (m₂ + 1) i))
                else C.zero _ _)) (innerMulFace A.mul (m₂ + 2) j)))
          else C.zero _ _) =
          homSum (m₂ + 1) (fun i => homSum (m₂ + 2) (fun j => g i j)) := by
        rw [homSum_swap]
        apply homSum_congr; intro j
        by_cases hj : S j = false
        · simp only [hj, ↓reduceIte, comp_homSum_left, signHom_homSum, ← homSum_neg]
          apply homSum_congr; intro i
          dsimp only [g]
          by_cases hi : deleteCut (m₂ + 1) S j i = false
          · by_cases hcut : cutEq m₂ T (deleteCut m₂ (deleteCut (m₂ + 1) S j) i) = true
            · simp only [hj, hi, hcut, and_self, ↓reduceIte, ↓reduceDIte,
                comp_neg_left, signHom_neg_hom, neg_neg_hom, signHom_comp_left]
            · rw [if_neg (fun h => hcut h.2), dif_neg (fun h => hcut h.2.2),
                  comp_zero_left, signHom_zero_hom, neg_zero_hom]
          · rw [if_neg (fun h => hi h.1), dif_neg (fun h => hi h.2.1),
                comp_zero_left, signHom_zero_hom, neg_zero_hom]
        · rw [if_neg hj]
          exact (homSum_zero (m₂ + 1) _ (fun i => by dsimp only [g]; rw [dif_neg (fun h => hj h.1)])).symm
      refine hrew.trans ?_
      -- Split into i < j and i ≥ j, pairing (i, j) with (j - 1, i)
      let lo : Fin (m₂ + 1) → Fin (m₂ + 2) → C.Hom _ _ := fun i j => if i.val < j.val then g i j else C.zero _ _
      let hi : Fin (m₂ + 1) → Fin (m₂ + 2) → C.Hom _ _ := fun i j => if i.val < j.val then C.zero _ _ else g i j
      have hsp : ∀ i j, g i j = C.add (lo i j) (hi i j) := by
        intro i j; dsimp only [lo, hi]; split
        · exact (add_zero_hom _).symm
        · exact (C.zero_add _).symm
      rw [homSum_congr (fun i => homSum_congr (fun j => hsp i j)),
          homSum_congr (fun i => homSum_add (m₂ + 2) (lo i) (hi i)), homSum_add]
      have hcancel : homSum (m₂ + 1) (fun i => homSum (m₂ + 2) (lo i)) =
          C.neg (homSum (m₂ + 1) (fun i => homSum (m₂ + 2) (hi i))) := by
        rw [homSum_swap]
        have hpeel : ∀ (n : Nat) (f : Fin (n + 1) → C.Hom (tensorPow C A.obj (m₂ + 3)) (tensorPow C A.obj (m₂ + 1))),
            homSum (n + 1) f = C.add (f ⟨0, Nat.zero_lt_succ n⟩) (homSum n (fun j => f ⟨j.val + 1, by omega⟩)) := by
          intro n; induction n with
          | zero => intro f; dsimp only [homSum]; rw [C.zero_add, add_zero_hom]
          | succ n ihn =>
            intro f
            change C.add (homSum (n + 1) (fun j => f ⟨j.val, by omega⟩)) (f ⟨n + 1, by omega⟩) =
              C.add (f ⟨0, Nat.zero_lt_succ (n + 1)⟩)
                (C.add (homSum n (fun j => f ⟨j.val + 1, by omega⟩)) (f ⟨n + 1, by omega⟩))
            rw [ihn (fun j => f ⟨j.val, by omega⟩), C.add_assoc]
        have hfirst : homSum (m₂ + 1) (fun i => lo i ⟨0, Nat.zero_lt_succ _⟩) = C.zero _ _ :=
          homSum_zero _ _ (fun i => by dsimp only [lo]; split; { omega }; { rfl })
        have hshift : homSum (m₂ + 2) (fun j => homSum (m₂ + 1) (fun i => lo i j)) =
            homSum (m₂ + 1) (fun j => homSum (m₂ + 1) (fun i => lo i ⟨j.val + 1, by omega⟩)) := by
          rw [hpeel (m₂ + 1), hfirst, C.zero_add]
        rw [hshift, ← homSum_neg]
        apply homSum_congr; intro a
        have hlast : hi a ⟨m₂ + 1, Nat.lt_succ_self _⟩ = C.zero _ _ := by
          dsimp only [hi]; split; { rfl }; { omega }
        have hhi_split : homSum (m₂ + 2) (hi a) =
            C.add (homSum (m₂ + 1) (fun b => hi a ⟨b.val, by omega⟩)) (hi a ⟨m₂ + 1, Nat.lt_succ_self _⟩) := rfl
        rw [hhi_split, hlast, add_zero_hom, ← homSum_neg]
        apply homSum_congr; intro b
        dsimp only [lo, hi]
        by_cases hba : b.val ≤ a.val
        · have hlt : b.val < a.val + 1 := by omega
          have hnot : ¬ (a.val < b.val) := by omega
          simp only [hlt, hnot, ↓reduceIte]
          dsimp only [g]
          have hdb1 : deleteCut (m₂ + 1) S ⟨a.val + 1, by omega⟩ b = S ⟨b.val, by omega⟩ := by
            dsimp only [deleteCut]; simp only [hlt, ↓reduceDIte]
          have hdb2 : deleteCut (m₂ + 1) S ⟨b.val, by omega⟩ a = S ⟨a.val + 1, by omega⟩ := by
            dsimp only [deleteCut]; simp only [hnot, ↓reduceDIte]
          have hdd := deleteCut_deleteCut S b ⟨a.val + 1, by omega⟩ hlt
          have ha_eq : (⟨a.val + 1 - 1, by omega⟩ : Fin (m₂ + 1)) = a := Fin.ext (by dsimp only; omega)
          rw [ha_eq] at hdd
          by_cases hcond : S ⟨a.val + 1, by omega⟩ = false ∧ S ⟨b.val, by omega⟩ = false ∧
              cutEq m₂ T (deleteCut m₂ (deleteCut (m₂ + 1) S ⟨b.val, by omega⟩) a) = true
          · rcases hcond with ⟨ha, hb, hcut⟩
            have hcut1 : cutEq m₂ T (deleteCut m₂ (deleteCut (m₂ + 1) S ⟨a.val + 1, by omega⟩) b) = true := by
              rw [hdd]; exact hcut
            simp only [hdb1, hdb2, ha, hb, hcut, hcut1, and_self, ↓reduceDIte]
            rw [innerMulFace_comp A.mul A.mul_assoc (m₂ + 1) b ⟨a.val + 1, by omega⟩ hlt, ha_eq]
            rw [countFalseBefore_deleteCut S ⟨a.val + 1, by omega⟩ ha b.val,
                countFalseBefore_deleteCut S ⟨b.val, by omega⟩ hb a.val]
            have hle1 : b.val ≤ a.val + 1 := by omega
            have hle2 : ¬ (a.val ≤ b.val) ∨ a.val = b.val := by omega
            simp only [hle1, ↓reduceIte, ← signHom_add_idx]
            by_cases hab : a.val = b.val
            · have hle_ab : a.val ≤ b.val := by omega
              simp only [hle_ab, ↓reduceIte]
              -- countFalseBefore (m₂+2) S (a+1) = countFalseBefore (m₂+2) S a + 1 (since S a = S b = false!)
              have hstep : countFalseBefore (m₂ + 2) S (a.val + 1) = countFalseBefore (m₂ + 2) S a.val + 1 := by
                dsimp only [countFalseBefore]
                have ham : a.val < m₂ + 2 := by omega
                have hfin : (⟨a.val, ham⟩ : Fin (m₂ + 2)) = ⟨b.val, by omega⟩ := Fin.ext hab
                simp only [ham, ↓reduceDIte, hfin, hb, Bool.false_eq_true, ↓reduceIte]
              rw [hstep, congrArg (countFalseBefore (m₂ + 2) S) hab]
              have hidx : countFalseBefore (m₂ + 2) S b.val + 1 + countFalseBefore (m₂ + 2) S b.val =
                  (countFalseBefore (m₂ + 2) S b.val + countFalseBefore (m₂ + 2) S b.val) + 1 := by omega
              rw [hidx, signHom_succ]
            · have hnot_le : ¬ (a.val ≤ b.val) := by omega
              simp only [hnot_le, ↓reduceIte]
              have hpos : 1 ≤ countFalseBefore (m₂ + 2) S (a.val + 1) := by
                have hlem : ∀ n, b.val < n → 1 ≤ countFalseBefore (m₂ + 2) S n := by
                  intro n; induction n with
                  | zero => intro h; omega
                  | succ n ihn =>
                    intro h; dsimp only [countFalseBefore]
                    by_cases hni : n = b.val
                    · have hnm : n < m₂ + 2 := by omega
                      have hfin : (⟨n, hnm⟩ : Fin (m₂ + 2)) = ⟨b.val, by omega⟩ := Fin.ext hni
                      simp only [hnm, ↓reduceDIte, hfin, hb, Bool.false_eq_true, ↓reduceIte]; omega
                    · have := ihn (by omega); omega
                exact hlem (a.val + 1) (by omega)
              have hidx : countFalseBefore (m₂ + 2) S (a.val + 1) + countFalseBefore (m₂ + 2) S b.val =
                  (countFalseBefore (m₂ + 2) S b.val + (countFalseBefore (m₂ + 2) S (a.val + 1) - 1)) + 1 := by omega
              rw [hidx, signHom_succ]
          · have hc1 : ¬ (S ⟨a.val + 1, by omega⟩ = false ∧ deleteCut (m₂ + 1) S ⟨a.val + 1, by omega⟩ b = false ∧
                cutEq m₂ T (deleteCut m₂ (deleteCut (m₂ + 1) S ⟨a.val + 1, by omega⟩) b) = true) := by
              rw [hdb1, hdd]; intro ⟨h1, h2, h3⟩; exact hcond ⟨h1, h2, h3⟩
            have hc2 : ¬ (S ⟨b.val, by omega⟩ = false ∧ deleteCut (m₂ + 1) S ⟨b.val, by omega⟩ a = false ∧
                cutEq m₂ T (deleteCut m₂ (deleteCut (m₂ + 1) S ⟨b.val, by omega⟩) a) = true) := by
              rw [hdb2]; intro ⟨h1, h2, h3⟩; exact hcond ⟨h2, h1, h3⟩
            simp only [hc1, hc2, ↓reduceDIte, neg_zero_hom]
        · have hnot1 : ¬ (b.val < a.val + 1) := by omega
          have hlt2 : a.val < b.val := by omega
          simp only [hnot1, hlt2, ↓reduceIte, neg_zero_hom]
      rw [hcancel, neg_add_hom]
    · dsimp only [bcDiffBar, bcZero]
      have hne : ¬ (m = m₂ + 1) := hm
      simp only [hne, ↓reduceDIte]
      apply homSum_zero; intro i
      split
      · rw [comp_zero_left, signHom_zero_hom, neg_zero_hom]
      · rfl

private theorem bcDiff_anticomm {C : MonPreaddCat} (A : NonUnitalAlg C) :
    bcAdd (bcComp (bcDiffCobar A) (bcDiffBar A)) (bcComp (bcDiffBar A) (bcDiffCobar A)) = bcZero A := by
  apply bcEnd_ext; intro m₁ m₂ S T
  dsimp only [bcAdd, bcZero]
  rw [bcComp_diffBar_right, bcComp_diffCobar_right]
  cases m₁ with
  | zero =>
    dsimp only [homSum]
    exact C.zero_add _
  | succ m =>
    by_cases hm : m = m₂
    · subst hm
      dsimp only [bcDiffCobar, bcDiffBar]
      simp only [↓reduceDIte]
      -- First term: i contracts a non-cut, then j adds a cut in Fin m
      -- Second term: j' adds a cut in Fin (m + 1), then i contracts a non-cut
      -- Rewrite first term as double sum over (i : Fin (m + 1), j' : Fin (m + 1)) with i ≠ j'!
      let t1 : Fin (m + 1) → Fin (m + 1) → C.Hom (tensorPow C A.obj (m + 2)) (tensorPow C A.obj (m + 1)) :=
        fun i j =>
          if h : S i = false ∧ S j = false ∧ i.val ≠ j.val ∧
              cutEq m T (deleteCut m (setCutTrue S j) i) = true then
            C.neg (signHom (countFalseBefore (m + 1) S i.val)
              (signHom (countFalseBefore m (deleteCut m S i) (if i.val < j.val then j.val - 1 else j.val))
                (innerMulFace A.mul (m + 1) i)))
          else C.zero _ _
      let t2 : Fin (m + 1) → Fin (m + 1) → C.Hom (tensorPow C A.obj (m + 2)) (tensorPow C A.obj (m + 1)) :=
        fun i j =>
          if h : S i = false ∧ S j = false ∧ i.val ≠ j.val ∧
              cutEq m T (deleteCut m (setCutTrue S j) i) = true then
            C.neg (signHom (countFalseBefore (m + 1) S j.val)
              (signHom (countFalseBefore (m + 1) (setCutTrue S j) i.val)
                (innerMulFace A.mul (m + 1) i)))
          else C.zero _ _
      -- Step A: match first term to homSum i (homSum j (t1 i j))
      have hA : homSum (m + 1) (fun i =>
          if S i = false then
            C.neg (signHom (countFalseBefore (m + 1) S i.val)
              (C.comp (homSum m (fun k =>
                if deleteCut m S i k = false ∧ cutEq m T (setCutTrue (deleteCut m S i) k) = true then
                  signHom (countFalseBefore m (deleteCut m S i) k.val) (C.id _)
                else C.zero _ _)) (innerMulFace A.mul (m + 1) i)))
          else C.zero _ _) =
          homSum (m + 1) (fun i => homSum (m + 1) (fun j => t1 i j)) := by
        apply homSum_congr; intro i
        by_cases hi : S i = false
        · simp only [hi, ↓reduceIte, comp_homSum_left, signHom_homSum, ← homSum_neg]
          -- Split homSum (m + 1) over j into j < i, j = i (zero!), j > i!
          have hsplit_m : ∀ (f : Fin m → C.Hom (tensorPow C A.obj (m + 2)) (tensorPow C A.obj (m + 1)))
              (g : Fin (m + 1) → C.Hom (tensorPow C A.obj (m + 2)) (tensorPow C A.obj (m + 1))),
              g i = C.zero _ _ →
              (∀ k : Fin m, f k = if h : k.val < i.val then g ⟨k.val, by omega⟩ else g ⟨k.val + 1, by omega⟩) →
              homSum m f = homSum (m + 1) g := by
            intro f g hgi hfg
            have h1 : m = i.val + (m - i.val) := by omega
            have h2 : m + 1 = i.val + (1 + (m - i.val)) := by omega
            have hf1 : homSum m f = homSum (i.val + (m - i.val)) (fun k => f ⟨k.val, by omega⟩) :=
              homSum_cast h1 f
            have hg1 : homSum (m + 1) g = homSum (i.val + (1 + (m - i.val))) (fun k => g ⟨k.val, by omega⟩) :=
              homSum_cast h2 g
            rw [hf1, hg1, homSum_split i.val (m - i.val), homSum_split i.val (1 + (m - i.val)),
                homSum_split 1 (m - i.val)]
            have hmid : homSum 1 (fun k => g ⟨i.val + k.val, by omega⟩) = C.zero _ _ := by
              dsimp only [homSum]; rw [C.zero_add]
              have hfin : (⟨i.val + 0, by have := i.isLt; omega⟩ : Fin (m + 1)) = i := Fin.ext (by dsimp only; omega)
              rw [hfin]; exact hgi
            rw [hmid, C.zero_add]
            congr 1
            · apply homSum_congr; intro k
              rw [hfg ⟨k.val, by omega⟩]
              simp only [k.isLt, ↓reduceDIte]
            · apply homSum_congr; intro k
              rw [hfg ⟨i.val + k.val, by omega⟩]
              have hnot : ¬ (i.val + k.val < i.val) := by omega
              simp only [hnot, ↓reduceDIte]
              have hfin : (⟨i.val + k.val + 1, by omega⟩ : Fin (m + 1)) = ⟨i.val + (1 + k.val), by omega⟩ :=
                Fin.ext (by dsimp only; omega)
              rw [hfin]
          apply hsplit_m
          · dsimp only [t1]; simp only [ne_eq, not_true_eq_false, false_and, and_false, ↓reduceDIte]
          · intro k
            dsimp only [t1]
            by_cases hki : k.val < i.val
            · have hne : i.val ≠ k.val := by omega
              have hnot : ¬ (i.val < k.val) := by omega
              have hdel : deleteCut m S i k = S ⟨k.val, by omega⟩ := by
                dsimp only [deleteCut]; simp only [hki, ↓reduceDIte]
              have hset : deleteCut m (setCutTrue S ⟨k.val, by omega⟩) i = setCutTrue (deleteCut m S i) k := by
                exact deleteCut_setCutTrue_gt S i ⟨k.val, by omega⟩ hki
              simp only [hki, hnot, hdel, hset, ↓reduceDIte, ↓reduceIte]
              by_cases hk : S ⟨k.val, by omega⟩ = false
              · by_cases hcut : cutEq m T (setCutTrue (deleteCut m S i) k) = true
                · rw [if_pos ⟨hk, hcut⟩, dif_pos ⟨hi, hk, hne, hcut⟩, signHom_comp_left, C.id_comp]
                · rw [if_neg (fun h => hcut h.2), dif_neg (fun h => hcut h.2.2.2),
                      comp_zero_left, signHom_zero_hom, neg_zero_hom]
              · rw [if_neg (fun h => hk h.1), dif_neg (fun h => hk h.2.1),
                    comp_zero_left, signHom_zero_hom, neg_zero_hom]
            · have hlt : i.val < k.val + 1 := by omega
              have hne : i.val ≠ k.val + 1 := by omega
              have hsub : k.val + 1 - 1 = k.val := by omega
              have hdel : deleteCut m S i k = S ⟨k.val + 1, by omega⟩ := by
                dsimp only [deleteCut]; simp only [hki, ↓reduceDIte]
              have hset : deleteCut m (setCutTrue S ⟨k.val + 1, by omega⟩) i = setCutTrue (deleteCut m S i) k := by
                have h := deleteCut_setCutTrue_lt S i ⟨k.val + 1, by omega⟩ hlt
                have hfin : (⟨k.val + 1 - 1, by omega⟩ : Fin m) = k := Fin.ext hsub
                rw [hfin] at h; exact h
              simp only [hki, hlt, hsub, hdel, hset, ↓reduceDIte, ↓reduceIte]
              by_cases hk : S ⟨k.val + 1, by omega⟩ = false
              · by_cases hcut : cutEq m T (setCutTrue (deleteCut m S i) k) = true
                · rw [if_pos ⟨hk, hcut⟩, dif_pos ⟨hi, hk, hne, hcut⟩, signHom_comp_left, C.id_comp]
                · rw [if_neg (fun h => hcut h.2), dif_neg (fun h => hcut h.2.2.2),
                      comp_zero_left, signHom_zero_hom, neg_zero_hom]
              · rw [if_neg (fun h => hk h.1), dif_neg (fun h => hk h.2.1),
                    comp_zero_left, signHom_zero_hom, neg_zero_hom]
        · rw [if_neg hi]
          exact (homSum_zero (m + 1) _ (fun j => by dsimp only [t1]; rw [dif_neg (fun h => hi h.1)])).symm
      -- Step B: match second term to homSum i (homSum j (t2 i j))
      have hB : homSum (m + 1) (fun j =>
          if S j = false then
            signHom (countFalseBefore (m + 1) S j.val)
              (homSum (m + 1) (fun i =>
                if setCutTrue S j i = false ∧ cutEq m T (deleteCut m (setCutTrue S j) i) = true then
                  C.neg (signHom (countFalseBefore (m + 1) (setCutTrue S j) i.val) (innerMulFace A.mul (m + 1) i))
                else C.zero _ _))
          else C.zero _ _) =
          homSum (m + 1) (fun i => homSum (m + 1) (fun j => t2 i j)) := by
        rw [homSum_swap]
        apply homSum_congr; intro j
        by_cases hj : S j = false
        · simp only [hj, ↓reduceIte, signHom_homSum]
          apply homSum_congr; intro i
          dsimp only [t2]
          by_cases hij : i.val = j.val
          · have hs : setCutTrue S j i = true := by dsimp only [setCutTrue]; simp only [hij, ↓reduceIte]
            simp only [hs, Bool.true_eq_false, false_and, ↓reduceIte, signHom_zero_hom, hij,
                ne_eq, not_true_eq_false, and_false, ↓reduceDIte]
          · have hs : setCutTrue S j i = S i := by dsimp only [setCutTrue]; simp only [hij, ↓reduceIte]
            rw [hs]
            by_cases hi : S i = false
            · by_cases hcut : cutEq m T (deleteCut m (setCutTrue S j) i) = true
              · rw [if_pos ⟨hi, hcut⟩, dif_pos ⟨hi, hj, hij, hcut⟩, signHom_neg_hom]
              · rw [if_neg (fun h => hcut h.2), dif_neg (fun h => hcut h.2.2.2), signHom_zero_hom]
            · rw [if_neg (fun h => hi h.1), dif_neg (fun h => hi h.1), signHom_zero_hom]
        · rw [if_neg hj]
          exact (homSum_zero (m + 1) _ (fun i => by dsimp only [t2]; rw [dif_neg (fun h => hj h.2.1)])).symm
      refine (congrFun (congrArg C.add hA) _ |>.trans (congrArg (C.add _) hB)).trans ?_
      rw [← homSum_add]
      apply homSum_zero; intro i
      rw [← homSum_add]
      apply homSum_zero; intro j
      dsimp only [t1, t2]
      by_cases hcond : S i = false ∧ S j = false ∧ i.val ≠ j.val ∧
          cutEq m T (deleteCut m (setCutTrue S j) i) = true
      · rcases hcond with ⟨hi, hj, hne, hcut⟩
        simp only [hi, hj, hne, hcut, ne_eq, not_false_eq_true, and_self, ↓reduceDIte]
        rw [countFalseBefore_deleteCut S i hi, countFalseBefore_setCutTrue S j hj i.val,
            ← signHom_add_idx, ← signHom_add_idx]
        by_cases hlt : i.val < j.val
        · have hnot : ¬ (j.val < i.val) := by omega
          have hnot_le : ¬ (j.val - 1 ≤ i.val) ∨ j.val = i.val + 1 := by omega
          simp only [hlt, hnot, ↓reduceIte]
          by_cases hadj : j.val = i.val + 1
          · have hle : j.val - 1 ≤ i.val := by omega
            simp only [hle, ↓reduceIte]
            have hstep : countFalseBefore (m + 1) S j.val = countFalseBefore (m + 1) S i.val + 1 := by
              rw [hadj]; dsimp only [countFalseBefore]
              have him : i.val < m + 1 := i.isLt
              simp only [him, ↓reduceDIte, hi, Bool.false_eq_true, ↓reduceIte]
            have hsub : j.val - 1 = i.val := by omega
            rw [hsub, hstep]
            have hidx : countFalseBefore (m + 1) S i.val + 1 + countFalseBefore (m + 1) S i.val =
                (countFalseBefore (m + 1) S i.val + countFalseBefore (m + 1) S i.val) + 1 := by omega
            rw [hidx, signHom_succ, neg_neg_hom, neg_add_hom]
          · have hnot_le' : ¬ (j.val - 1 ≤ i.val) := by omega
            simp only [hnot_le', ↓reduceIte]
            have hsub : j.val - 1 + 1 = j.val := by omega
            rw [hsub]
            have hpos : 1 ≤ countFalseBefore (m + 1) S j.val := by
              have hlem : ∀ n, i.val < n → 1 ≤ countFalseBefore (m + 1) S n := by
                intro n; induction n with
                | zero => intro h; omega
                | succ n ihn =>
                  intro h; dsimp only [countFalseBefore]
                  by_cases hni : n = i.val
                  · have hnm : n < m + 1 := by omega
                    have hfin : (⟨n, hnm⟩ : Fin (m + 1)) = i := Fin.ext hni
                    simp only [hnm, ↓reduceDIte, hfin, hi, Bool.false_eq_true, ↓reduceIte]; omega
                  · have := ihn (by omega); omega
              exact hlem j.val hlt
            have hidx : countFalseBefore (m + 1) S j.val + countFalseBefore (m + 1) S i.val =
                (countFalseBefore (m + 1) S i.val + (countFalseBefore (m + 1) S j.val - 1)) + 1 := by omega
            rw [hidx, signHom_succ, neg_neg_hom, neg_add_hom]
        · have hgt : j.val < i.val := by omega
          have hle : j.val ≤ i.val := by omega
          simp only [hlt, hgt, hle, ↓reduceIte]
          have hpos : 1 ≤ countFalseBefore (m + 1) S i.val := by
            have hlem : ∀ n, j.val < n → 1 ≤ countFalseBefore (m + 1) S n := by
              intro n; induction n with
              | zero => intro h; omega
              | succ n ihn =>
                intro h; dsimp only [countFalseBefore]
                by_cases hni : n = j.val
                · have hnm : n < m + 1 := by omega
                  have hfin : (⟨n, hnm⟩ : Fin (m + 1)) = j := Fin.ext hni
                  simp only [hnm, ↓reduceDIte, hfin, hj, Bool.false_eq_true, ↓reduceIte]; omega
                · have := ihn (by omega); omega
            exact hlem i.val hgt
          have hidx : countFalseBefore (m + 1) S i.val + countFalseBefore (m + 1) S j.val =
              (countFalseBefore (m + 1) S j.val + (countFalseBefore (m + 1) S i.val - 1)) + 1 := by omega
          rw [hidx, signHom_succ, neg_neg_hom, C.add_neg]
      · simp only [hcond, ↓reduceDIte, C.zero_add]
    · dsimp only [bcDiffCobar, bcDiffBar]
      have hne1 : m ≠ m₂ := hm
      have hne2 : m + 1 ≠ m₂ + 1 := by omega
      simp only [hne1, hne2, ↓reduceDIte]
      have h1 : homSum (m + 1) (fun i =>
          if S i = false then
            C.neg (signHom (countFalseBefore (m + 1) S i.val)
              (C.comp (C.zero (tensorPow C A.obj (m + 1)) (tensorPow C A.obj (m₂ + 1))) (innerMulFace A.mul (m + 1) i)))
          else C.zero (tensorPow C A.obj (m + 2)) (tensorPow C A.obj (m₂ + 1))) =
          C.zero (tensorPow C A.obj (m + 2)) (tensorPow C A.obj (m₂ + 1)) :=
        homSum_zero _ _ (fun i => by split; { rw [comp_zero_left, signHom_zero_hom, neg_zero_hom] }; { rfl })
      have h2 : homSum (m + 1) (fun i =>
          if S i = false then signHom (countFalseBefore (m + 1) S i.val)
            (C.zero (tensorPow C A.obj (m + 2)) (tensorPow C A.obj (m₂ + 1)))
          else C.zero (tensorPow C A.obj (m + 2)) (tensorPow C A.obj (m₂ + 1))) =
          C.zero (tensorPow C A.obj (m + 2)) (tensorPow C A.obj (m₂ + 1)) :=
        homSum_zero _ _ (fun i => by split; { exact signHom_zero_hom _ _ _ }; { rfl })
      rw [h1, h2, C.zero_add]

private theorem bcDiff_sq_zero {C : MonPreaddCat} (A : NonUnitalAlg C) :
    bcComp (bcDiff A) (bcDiff A) = bcZero A := by
  dsimp only [bcDiff]
  rw [bcComp_add_left, bcComp_add_right, bcComp_add_right,
      bcDiffCobar_sq_zero A, bcDiffBar_sq_zero A]
  apply bcEnd_ext; intro m₁ m₂ S T
  have hac := congrFun (congrFun (congrFun (congrFun (bcDiff_anticomm A) m₁) m₂) S) T
  dsimp only [bcAdd, bcZero] at hac ⊢
  rw [C.zero_add, add_zero_hom]
  exact hac

/-! ### Unperturbed Contracting Homotopy `h` for `d_Δ` and Basic Perturbation Lemma -/

private def setCutFalse0 {m : Nat} (S : Fin m → Bool) : Fin m → Bool :=
  fun j => if j.val = 0 then false else S j

private def bcH0 {C : MonPreaddCat} (A : NonUnitalAlg C) : BCEnd A :=
  fun m₁ m₂ S T =>
    match m₁, m₂, S, T with
    | 0, _, _, _ => C.zero (tensorPow C A.obj 1) (tensorPow C A.obj (_ + 1))
    | m + 1, m₂, S, T =>
      if h : m + 1 = m₂ then
        by
          rw [h]
          let S' : Fin m₂ → Bool := h ▸ S
          exact if S' ⟨0, by omega⟩ = true ∧ cutEq m₂ T (setCutFalse0 S') = true then
            C.id (tensorPow C A.obj (m₂ + 1))
          else C.zero (tensorPow C A.obj (m₂ + 1)) (tensorPow C A.obj (m₂ + 1))
      else C.zero (tensorPow C A.obj (m + 2)) (tensorPow C A.obj (m₂ + 1))

private theorem bcH0_nonInc {C : MonPreaddCat} (A : NonUnitalAlg C) : IsLenNonInc (bcH0 A) := by
  intro m₁ m₂ S T hlt
  cases m₁ with
  | zero => rfl
  | succ m =>
    dsimp only [bcH0]
    have hne : m + 1 ≠ m₂ := by omega
    simp only [hne, ↓reduceDIte]

private def bcProj0 {C : MonPreaddCat} (A : NonUnitalAlg C) : BCEnd A :=
  fun m₁ m₂ _ _ =>
    match m₁, m₂ with
    | 0, 0 => C.id (tensorPow C A.obj 1)
    | _, _ => C.zero (tensorPow C A.obj (_ + 1)) (tensorPow C A.obj (_ + 1))

private theorem bcComp_H0_right {C : MonPreaddCat} {A : NonUnitalAlg C}
    (G : BCEnd A) (m₁ m₂ : Nat) (S : Fin m₁ → Bool) (T : Fin m₂ → Bool) :
    bcComp G (bcH0 A) m₁ m₂ S T =
      match m₁, S with
      | 0, _ => C.zero (tensorPow C A.obj 1) (tensorPow C A.obj (m₂ + 1))
      | m + 1, S =>
        if S ⟨0, Nat.zero_lt_succ m⟩ = true then
          G (m + 1) m₂ (setCutFalse0 S) T
        else C.zero (tensorPow C A.obj (m + 2)) (tensorPow C A.obj (m₂ + 1)) := by
  cases m₁ with
  | zero =>
    dsimp only [bcComp, homSum]
    rw [C.zero_add]
    exact listHomSum_zero (allCutSets 0) _ (fun _ _ => comp_zero_right _)
  | succ m =>
    dsimp only [bcComp]
    rw [homSum_single (m + 2) ⟨m + 1, Nat.lt_succ_self _⟩]
    · dsimp only [bcH0]
      simp only [↓reduceDIte]
      by_cases h0 : S ⟨0, Nat.zero_lt_succ m⟩ = true
      · simp only [h0, true_and, ↓reduceIte]
        rw [listHomSum_allCutSets_single (m + 1) (setCutFalse0 S)]
        · simp only [cutEq_refl, ↓reduceIte]
          exact C.comp_id _
        · intro U hne
          have hf : cutEq (m + 1) U (setCutFalse0 S) = false := by
            cases h : cutEq (m + 1) U (setCutFalse0 S)
            · rfl
            · exact False.elim (hne ((cutEq_true_iff (m + 1) U _).mp h))
          simp only [hf, Bool.false_eq_true, ↓reduceIte]
          exact comp_zero_right _
      · rw [if_neg h0]
        exact listHomSum_zero (allCutSets (m + 1)) _ (fun U _ => by
          rw [if_neg (fun h => h0 h.1)]; exact comp_zero_right _)
    · intro k hne
      apply listHomSum_zero; intro U _
      dsimp only [bcH0]
      have hne' : m + 1 ≠ k.val := fun h => hne h.symm
      simp only [hne', ↓reduceDIte, comp_zero_right]

private theorem bcDiffCobar_H0_contraction {C : MonPreaddCat} (A : NonUnitalAlg C) :
    bcAdd (bcComp (bcDiffCobar A) (bcH0 A)) (bcComp (bcH0 A) (bcDiffCobar A)) =
      bcAdd (bcId A) (bcNeg (bcProj0 A)) := by
  apply bcEnd_ext; intro m₁ m₂ S T
  dsimp only [bcAdd, bcNeg]
  rw [bcComp_H0_right, bcComp_diffCobar_right]
  cases m₁ with
  | zero =>
    cases m₂ with
    | zero =>
      have hST : S = T := funext (fun i => Fin.elim0 i)
      subst hST
      dsimp only [homSum, bcId, bcProj0]
      simp only [↓reduceDIte]
      rw [if_pos (cutEq_refl 0 S)]
      exact (C.zero_add _).trans (C.add_neg _).symm
    | succ m₂ =>
      dsimp only [homSum, bcId, bcProj0]
      have hne : (0 : Nat) ≠ m₂ + 1 := by omega
      simp only [hne, ↓reduceDIte, C.zero_add, neg_zero_hom]
  | succ m =>
    by_cases hm : m + 1 = m₂
    · subst hm
      dsimp only [bcDiffCobar, bcH0, bcId, bcProj0]
      simp only [↓reduceDIte, neg_zero_hom, add_zero_hom]
      -- Split both homSums into index 0 and indices > 0!
      have hpeel : ∀ (f : Fin (m + 1) → C.Hom (tensorPow C A.obj (m + 2)) (tensorPow C A.obj (m + 2))),
          homSum (m + 1) f = C.add (f ⟨0, Nat.zero_lt_succ m⟩)
            (homSum m (fun j => f ⟨j.val + 1, by omega⟩)) := by
        intro f
        have hlen : m + 1 = 1 + m := by omega
        have heq : homSum (m + 1) f = homSum (1 + m) (fun k => f ⟨k.val, by omega⟩) :=
          homSum_cast hlen f
        rw [heq, homSum_split 1 m]
        congr 1
        · dsimp only [homSum]; rw [C.zero_add]
        · apply homSum_congr; intro j
          have hf : (⟨1 + j.val, by omega⟩ : Fin (m + 1)) = ⟨j.val + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hf]
      by_cases h0 : S ⟨0, Nat.zero_lt_succ m⟩ = true
      · -- S 0 = true: first term has setCutFalse0 S (which has 0 -> false)
        rw [if_pos h0, hpeel, hpeel]
        have hS0f : setCutFalse0 S ⟨0, Nat.zero_lt_succ m⟩ = false := rfl
        have hS0ne : ¬ (S ⟨0, Nat.zero_lt_succ m⟩ = false) := by rw [h0]; decide
        have hset0 : setCutTrue (setCutFalse0 S) ⟨0, Nat.zero_lt_succ m⟩ = S := by
          funext j; dsimp only [setCutTrue, setCutFalse0]
          by_cases hj : j.val = 0
          · have hfin : j = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hj
            rw [if_pos hj, hfin, h0]
          · rw [if_neg hj, if_neg hj]
        rw [if_neg hS0ne, C.zero_add]
        simp only [hS0f, hset0, true_and, countFalseBefore, signHom_zero]
        rw [cutEq_symm (m + 1) T S]
        -- Remaining sums over j : Fin m cancel because countFalseBefore (setCutFalse0 S) (j+1) = countFalseBefore S (j+1) + 1!
        let ObjM := tensorPow C A.obj (m + 2)
        have htail : homSum m (fun j =>
            if setCutFalse0 S ⟨j.val + 1, by omega⟩ = false ∧ cutEq (m + 1) T (setCutTrue (setCutFalse0 S) ⟨j.val + 1, by omega⟩) = true then
              signHom (countFalseBefore (m + 1) (setCutFalse0 S) (j.val + 1)) (C.id ObjM)
            else C.zero ObjM ObjM) =
            C.neg (homSum m (fun j =>
              if S ⟨j.val + 1, by omega⟩ = false then
                signHom (countFalseBefore (m + 1) S (j.val + 1))
                  (if setCutTrue S ⟨j.val + 1, by omega⟩ ⟨0, by omega⟩ = true ∧ cutEq (m + 1) T (setCutFalse0 (setCutTrue S ⟨j.val + 1, by omega⟩)) = true then
                    C.id ObjM else C.zero ObjM ObjM)
              else C.zero ObjM ObjM)) := by
          rw [← homSum_neg]
          apply homSum_congr; intro j
          have hsj : setCutFalse0 S ⟨j.val + 1, by omega⟩ = S ⟨j.val + 1, by omega⟩ := by
            dsimp only [setCutFalse0]
            have hne : j.val + 1 ≠ 0 := by omega
            rw [if_neg hne]
          have hst0 : setCutTrue S ⟨j.val + 1, by omega⟩ ⟨0, by omega⟩ = true := by
            dsimp only [setCutTrue]
            have hne : (0 : Nat) ≠ j.val + 1 := by omega
            rw [if_neg hne]
            exact h0
          have hcomm : setCutFalse0 (setCutTrue S ⟨j.val + 1, by omega⟩) =
              setCutTrue (setCutFalse0 S) ⟨j.val + 1, by omega⟩ := by
            funext t; dsimp only [setCutFalse0, setCutTrue]
            by_cases ht0 : t.val = 0
            · have hne : t.val ≠ j.val + 1 := by omega
              rw [if_pos ht0, if_neg hne, if_pos ht0]
            · by_cases htj : t.val = j.val + 1
              · rw [if_neg ht0, if_pos htj, if_pos htj]
              · rw [if_neg ht0, if_neg htj, if_neg htj, if_neg ht0]
          have hcnt : countFalseBefore (m + 1) (setCutFalse0 S) (j.val + 1) =
              countFalseBefore (m + 1) S (j.val + 1) + 1 := by
            have hlem : ∀ k, 1 ≤ k → countFalseBefore (m + 1) (setCutFalse0 S) k =
                countFalseBefore (m + 1) S k + 1 := by
              intro k hk
              induction k with
              | zero => omega
              | succ k ihk =>
                cases k with
                | zero =>
                  dsimp only [countFalseBefore]
                  have hlt : 0 < m + 1 := Nat.zero_lt_succ m
                  simp only [hlt, ↓reduceDIte, hS0f, h0, Bool.false_eq_true, ↓reduceIte]
                | succ k =>
                  change countFalseBefore (m + 1) (setCutFalse0 S) (k + 1) +
                    (if h : k + 1 < m + 1 then if setCutFalse0 S ⟨k + 1, h⟩ = true then 0 else 1 else 0) =
                    (countFalseBefore (m + 1) S (k + 1) +
                    (if h : k + 1 < m + 1 then if S ⟨k + 1, h⟩ = true then 0 else 1 else 0)) + 1
                  rw [ihk (by omega)]
                  by_cases hkm : k + 1 < m + 1
                  · have hne : k + 1 ≠ 0 := by omega
                    simp only [hkm, ↓reduceDIte, setCutFalse0, hne, ↓reduceIte]; omega
                  · simp only [hkm, ↓reduceDIte]
            exact hlem (j.val + 1) (by omega)
          rw [hsj, hst0, hcomm, hcnt]
          by_cases hSj : S ⟨j.val + 1, by omega⟩ = false
          · by_cases hcut : cutEq (m + 1) T (setCutTrue (setCutFalse0 S) ⟨j.val + 1, by omega⟩) = true
            · rw [if_pos ⟨hSj, hcut⟩, if_pos hSj, if_pos ⟨rfl, hcut⟩, signHom_succ]
            · rw [if_neg (fun h => hcut h.2), if_pos hSj, if_neg (fun h => hcut h.2), signHom_zero_hom, neg_zero_hom]
          · rw [if_neg (fun h => hSj h.1), if_neg hSj, neg_zero_hom]
        have htail' : C.add (C.add (if cutEq (m + 1) S T = true then C.id ObjM else C.zero ObjM ObjM)
            (homSum m (fun j =>
              if setCutFalse0 S ⟨j.val + 1, by omega⟩ = false ∧ cutEq (m + 1) T (setCutTrue (setCutFalse0 S) ⟨j.val + 1, by omega⟩) = true then
                signHom (countFalseBefore (m + 1) (setCutFalse0 S) (j.val + 1)) (C.id ObjM)
              else C.zero ObjM ObjM)))
            (homSum m (fun j =>
              if S ⟨j.val + 1, by omega⟩ = false then
                signHom (countFalseBefore (m + 1) S (j.val + 1))
                  (if setCutTrue S ⟨j.val + 1, by omega⟩ ⟨0, by omega⟩ = true ∧ cutEq (m + 1) T (setCutFalse0 (setCutTrue S ⟨j.val + 1, by omega⟩)) = true then
                    C.id ObjM else C.zero ObjM ObjM)
              else C.zero ObjM ObjM)) =
            (if cutEq (m + 1) S T = true then C.id ObjM else C.zero ObjM ObjM) := by
          rw [htail, C.add_assoc, neg_add_hom, add_zero_hom]
        exact htail'
      · -- S 0 = false: first term is 0, second term gives index 0 = (if cutEq S T then id else 0) and tail = 0!
        have h0f : S ⟨0, Nat.zero_lt_succ m⟩ = false := by
          cases h : S ⟨0, Nat.zero_lt_succ m⟩
          · rfl
          · exact False.elim (h0 h)
        rw [if_neg h0, C.zero_add, hpeel, if_pos h0f]
        dsimp only [countFalseBefore]
        rw [signHom_zero]
        have hst0 : setCutTrue S ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩ = true := by
          dsimp only [setCutTrue]; simp only [↓reduceIte]
        have hback : setCutFalse0 (setCutTrue S ⟨0, Nat.zero_lt_succ m⟩) = S := by
          funext t; dsimp only [setCutFalse0, setCutTrue]
          by_cases ht0 : t.val = 0
          · have hfin : t = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext ht0
            rw [if_pos ht0, hfin, h0f]
          · rw [if_neg ht0, if_neg ht0]
        simp only [hst0, hback, true_and]
        rw [homSum_zero m _ (fun j => by
          have hfalse0 : setCutTrue S ⟨j.val + 1, by omega⟩ ⟨0, by omega⟩ = false := by
            dsimp only [setCutTrue]
            have hne : (0 : Nat) ≠ j.val + 1 := by omega
            simp only [hne, ↓reduceIte, h0f]
          simp only [hfalse0, Bool.false_eq_true, false_and, ↓reduceIte]
          split
          · exact signHom_zero_hom _ _ _
          · rfl), add_zero_hom, cutEq_symm (m + 1) T S]
    · dsimp only [bcDiffCobar, bcH0, bcId, bcProj0]
      simp only [hm, ↓reduceDIte, neg_zero_hom, add_zero_hom]
      have h1 : (if S ⟨0, Nat.zero_lt_succ m⟩ = true then C.zero (tensorPow C A.obj (m + 2)) (tensorPow C A.obj (m₂ + 1))
          else C.zero _ _) = C.zero _ _ := by split <;> rfl
      have h2 : homSum (m + 1) (fun i =>
          if S i = false then signHom (countFalseBefore (m + 1) S i.val)
            (C.zero (tensorPow C A.obj (m + 2)) (tensorPow C A.obj (m₂ + 1)))
          else C.zero (tensorPow C A.obj (m + 2)) (tensorPow C A.obj (m₂ + 1))) =
          C.zero (tensorPow C A.obj (m + 2)) (tensorPow C A.obj (m₂ + 1)) :=
        homSum_zero _ _ (fun i => by split; { exact signHom_zero_hom _ _ _ }; { rfl })
      rw [h1, h2, C.zero_add]

private theorem bcProj0_diffCobar {C : MonPreaddCat} (A : NonUnitalAlg C) :
    bcComp (bcProj0 A) (bcDiffCobar A) = bcZero A := by
  apply bcEnd_ext; intro m₁ m₂ S T
  rw [bcComp_diffCobar_right]
  cases m₁ with
  | zero => rfl
  | succ m =>
    apply homSum_zero; intro i
    split
    · dsimp only [bcProj0]; exact signHom_zero_hom _ _ _
    · rfl

private theorem bcDiffBar_proj0 {C : MonPreaddCat} (A : NonUnitalAlg C) :
    bcComp (bcDiffBar A) (bcProj0 A) = bcZero A := by
  apply bcEnd_ext; intro m₁ m₂ S T
  dsimp only [bcComp, bcZero]
  apply homSum_zero; intro k
  apply listHomSum_zero; intro U _
  cases m₁ with
  | zero =>
    have hk0 : k.val = 0 := by have := k.isLt; omega
    have hne : k.val ≠ m₂ + 1 := by omega
    dsimp only [bcDiffBar]
    simp only [hne, ↓reduceDIte, comp_zero_left]
  | succ m =>
    dsimp only [bcProj0]
    exact comp_zero_right _

private def bcSeries {C : MonPreaddCat} (A : NonUnitalAlg C) : Nat → BCEnd A
  | 0 => bcId A
  | k + 1 => bcAdd (bcId A) (bcNeg (bcComp (bcComp (bcDiffBar A) (bcH0 A)) (bcSeries A k)))

private theorem bcSeries_nonInc {C : MonPreaddCat} (A : NonUnitalAlg C) (k : Nat) :
    IsLenNonInc (bcSeries A k) := by
  induction k with
  | zero => exact bcId_nonInc A
  | succ k _ =>
    exact bcAdd_nonInc (bcId_nonInc A)
      (bcNeg_nonInc (bcComp_nonInc (bcComp_nonInc (bcDiffBar_nonInc A))))

private theorem bcDeltaH_entry_zero {C : MonPreaddCat} (A : NonUnitalAlg C)
    (m₁ m₂ : Nat) (S : Fin m₁ → Bool) (T : Fin m₂ → Bool) (h : m₁ ≠ m₂ + 1) :
    bcComp (bcDiffBar A) (bcH0 A) m₁ m₂ S T = C.zero _ _ := by
  rw [bcComp_H0_right]
  cases m₁ with
  | zero => rfl
  | succ m =>
    dsimp only
    split
    · dsimp only [bcDiffBar]
      simp only [h, ↓reduceDIte]
    · rfl

private theorem bcSeries_comm {C : MonPreaddCat} (A : NonUnitalAlg C) (k : Nat) :
    bcComp (bcComp (bcDiffBar A) (bcH0 A)) (bcSeries A k) =
      bcComp (bcSeries A k) (bcComp (bcDiffBar A) (bcH0 A)) := by
  induction k with
  | zero =>
    dsimp only [bcSeries]
    rw [bcComp_id_right, bcComp_id_left _ (bcComp_nonInc (bcDiffBar_nonInc A))]
  | succ k ih =>
    dsimp only [bcSeries]
    rw [bcComp_add_right, bcComp_add_left, bcComp_id_right,
        bcComp_id_left _ (bcComp_nonInc (bcDiffBar_nonInc A)),
        bcComp_neg_right, bcComp_neg_left,
        ih, ← bcComp_assoc _ _ _ (bcSeries_nonInc A k), ih]

private theorem bcSeries_stabilize {C : MonPreaddCat} (A : NonUnitalAlg C) :
    ∀ (k m₁ m₂ : Nat) (S : Fin m₁ → Bool) (T : Fin m₂ → Bool),
      m₁ ≤ k → bcSeries A (k + 1) m₁ m₂ S T = bcSeries A k m₁ m₂ S T := by
  intro k
  induction k with
  | zero =>
    intro m₁ m₂ S T hm
    have hm0 : m₁ = 0 := by omega
    subst hm0
    dsimp only [bcSeries, bcAdd, bcNeg]
    have hz : bcComp (bcComp (bcDiffBar A) (bcH0 A)) (bcId A) 0 m₂ S T = C.zero _ _ := by
      rw [bcComp_id_right]
      exact bcDeltaH_entry_zero A 0 m₂ S T (by omega)
    rw [hz, neg_zero_hom, add_zero_hom]
  | succ k ih =>
    intro m₁ m₂ S T hm
    have hstep : ∀ n, bcSeries A (n + 1) = bcAdd (bcId A) (bcNeg (bcComp (bcSeries A n) (bcComp (bcDiffBar A) (bcH0 A)))) := by
      intro n; dsimp only [bcSeries]; rw [bcSeries_comm A n]
    have hL := congrFun (congrFun (congrFun (congrFun (hstep (k + 1)) m₁) m₂) S) T
    have hR := congrFun (congrFun (congrFun (congrFun (hstep k) m₁) m₂) S) T
    rw [hL, hR]
    dsimp only [bcAdd, bcNeg]
    congr 2
    change homSum (m₁ + 1) (fun j => listHomSum ((allCutSets j.val).map (fun U =>
        C.comp (bcSeries A (k + 1) j.val m₂ U T) (bcComp (bcDiffBar A) (bcH0 A) m₁ j.val S U)))) =
      homSum (m₁ + 1) (fun j => listHomSum ((allCutSets j.val).map (fun U =>
        C.comp (bcSeries A k j.val m₂ U T) (bcComp (bcDiffBar A) (bcH0 A) m₁ j.val S U))))
    apply homSum_congr; intro j
    apply listHomSum_congr; intro U
    by_cases hjm : m₁ = j.val + 1
    · rw [ih j.val m₂ U T (by omega)]
    · rw [bcDeltaH_entry_zero A m₁ j.val S U hjm, comp_zero_right, comp_zero_right]

/-- Global inverse `T = (id + d_μ ∘ h)^{-1}` defined by evaluating `bcSeries A m₁` at length `m₁`. -/
private def bcT {C : MonPreaddCat} (A : NonUnitalAlg C) : BCEnd A :=
  fun m₁ m₂ S T => bcSeries A m₁ m₁ m₂ S T

private theorem bcT_nonInc {C : MonPreaddCat} (A : NonUnitalAlg C) : IsLenNonInc (bcT A) := by
  intro m₁ m₂ S T hlt
  exact bcSeries_nonInc A m₁ m₁ m₂ S T hlt


private theorem bcSeries_eq_bcT {C : MonPreaddCat} (A : NonUnitalAlg C) :
    ∀ (k m₁ m₂ : Nat) (S : Fin m₁ → Bool) (T : Fin m₂ → Bool),
      m₁ ≤ k → bcSeries A k m₁ m₂ S T = bcT A m₁ m₂ S T := by
  intro k
  induction k with
  | zero =>
    intro m₁ m₂ S T hm
    have hm0 : m₁ = 0 := by omega
    subst hm0; rfl
  | succ k ih =>
    intro m₁ m₂ S T hm
    by_cases hlt : m₁ ≤ k
    · exact (bcSeries_stabilize A k m₁ m₂ S T hlt).trans (ih m₁ m₂ S T hlt)
    · have heq : m₁ = k + 1 := by omega
      subst heq; rfl

private theorem bcT_left_inv {C : MonPreaddCat} (A : NonUnitalAlg C) :
    bcComp (bcAdd (bcId A) (bcComp (bcDiffBar A) (bcH0 A))) (bcT A) = bcId A := by
  apply bcEnd_ext; intro m₁ m₂ S T
  have hstep : bcComp (bcAdd (bcId A) (bcComp (bcDiffBar A) (bcH0 A))) (bcSeries A m₁) m₁ m₂ S T =
      bcId A m₁ m₂ S T := by
    rw [bcComp_add_left, bcComp_id_left _ (bcSeries_nonInc A m₁)]
    dsimp only [bcAdd]
    have hdef : bcSeries A (m₁ + 1) m₁ m₂ S T =
        C.add (bcId A m₁ m₂ S T) (C.neg (bcComp (bcComp (bcDiffBar A) (bcH0 A)) (bcSeries A m₁) m₁ m₂ S T)) := rfl
    have hstab := bcSeries_stabilize A m₁ m₁ m₂ S T (Nat.le_refl m₁)
    rw [hdef] at hstab
    rw [← hstab, C.add_assoc, C.add_comm (C.neg _) _, C.add_neg, add_zero_hom]
  exact hstep

private theorem bcT_right_inv {C : MonPreaddCat} (A : NonUnitalAlg C) :
    bcComp (bcT A) (bcAdd (bcId A) (bcComp (bcDiffBar A) (bcH0 A))) = bcId A := by
  apply bcEnd_ext; intro m₁ m₂ S T
  have hreplace : bcComp (bcT A) (bcAdd (bcId A) (bcComp (bcDiffBar A) (bcH0 A))) m₁ m₂ S T =
      bcComp (bcSeries A m₁) (bcAdd (bcId A) (bcComp (bcDiffBar A) (bcH0 A))) m₁ m₂ S T := by
    dsimp only [bcComp]
    apply homSum_congr; intro k
    apply listHomSum_congr; intro U
    rw [bcSeries_eq_bcT A m₁ k.val m₂ U T (by omega)]
  rw [hreplace, bcComp_add_right, bcComp_id_right, ← bcSeries_comm A m₁]
  dsimp only [bcAdd]
  have hdef : bcSeries A (m₁ + 1) m₁ m₂ S T =
      C.add (bcId A m₁ m₂ S T) (C.neg (bcComp (bcComp (bcDiffBar A) (bcH0 A)) (bcSeries A m₁) m₁ m₂ S T)) := rfl
  have hstab := bcSeries_stabilize A m₁ m₁ m₂ S T (Nat.le_refl m₁)
  rw [hdef] at hstab
  rw [← hstab, C.add_assoc, C.add_comm (C.neg _) _, C.add_neg, add_zero_hom]

private theorem bcPert_nonInc {C : MonPreaddCat} (A : NonUnitalAlg C) :
    IsLenNonInc (bcAdd (bcId A) (bcComp (bcDiffBar A) (bcH0 A))) := by
  intro m₁ m₂ S T hlt
  dsimp only [bcAdd]
  rw [bcId_nonInc A m₁ m₂ S T hlt, bcComp_nonInc (bcDiffBar_nonInc A) m₁ m₂ S T hlt, C.zero_add]

private theorem bcComp_zero_left {C : MonPreaddCat} {A : NonUnitalAlg C} (F : BCEnd A) :
    bcComp (bcZero A) F = bcZero A := by
  apply bcEnd_ext; intro m₁ m₂ S T
  dsimp only [bcComp, bcZero]
  exact homSum_zero _ _ (fun _ => listHomSum_zero _ _ (fun _ _ => comp_zero_left _))

private theorem bcPert_intertwine {C : MonPreaddCat} (A : NonUnitalAlg C) :
    bcComp (bcAdd (bcId A) (bcComp (bcDiffBar A) (bcH0 A))) (bcDiffCobar A) =
      bcComp (bcDiff A) (bcAdd (bcId A) (bcComp (bcDiffBar A) (bcH0 A))) := by
  have hanticomm : bcComp (bcDiffCobar A) (bcDiffBar A) = bcNeg (bcComp (bcDiffBar A) (bcDiffCobar A)) := by
    apply bcEnd_ext; intro m₁ m₂ S T
    have h := congrFun (congrFun (congrFun (congrFun (bcDiff_anticomm A) m₁) m₂) S) T
    dsimp only [bcAdd, bcZero, bcNeg] at h ⊢
    have h1 := congrArg (fun x => C.add x (C.neg (bcComp (bcDiffBar A) (bcDiffCobar A) m₁ m₂ S T))) h
    rw [C.add_assoc, C.add_neg, add_zero_hom, C.zero_add] at h1
    exact h1
  have hbar_contr : bcAdd (bcComp (bcDiffBar A) (bcComp (bcDiffCobar A) (bcH0 A)))
      (bcComp (bcDiffBar A) (bcComp (bcH0 A) (bcDiffCobar A))) = bcDiffBar A := by
    rw [← bcComp_add_right, bcDiffCobar_H0_contraction A, bcComp_add_right, bcComp_id_right,
        bcComp_neg_right, bcDiffBar_proj0 A]
    apply bcEnd_ext; intro m₁ m₂ S T
    dsimp only [bcAdd, bcNeg, bcZero]
    rw [neg_zero_hom, add_zero_hom]
  have hterm1 : bcComp (bcDiffCobar A) (bcComp (bcDiffBar A) (bcH0 A)) =
      bcAdd (bcNeg (bcDiffBar A)) (bcComp (bcDiffBar A) (bcComp (bcH0 A) (bcDiffCobar A))) := by
    rw [← bcComp_assoc _ _ _ (bcDiffBar_nonInc A), hanticomm, bcComp_neg_left,
        bcComp_assoc _ _ _ (bcDiffCobar_nonInc A)]
    apply bcEnd_ext; intro m₁ m₂ S T
    have h := congrFun (congrFun (congrFun (congrFun hbar_contr m₁) m₂) S) T
    dsimp only [bcAdd, bcNeg] at h ⊢
    have h1 := congrArg (fun z => C.add (C.neg (bcDiffBar A m₁ m₂ S T)) z) h.symm
    rw [neg_add_hom] at h1
    have h2 := congrArg (fun z => C.add z (C.neg (bcComp (bcDiffBar A) (bcComp (bcDiffCobar A) (bcH0 A)) m₁ m₂ S T))) h1
    rw [C.zero_add, C.add_comm (bcComp (bcDiffBar A) (bcComp (bcDiffCobar A) (bcH0 A)) m₁ m₂ S T) _,
        ← C.add_assoc, C.add_assoc, C.add_neg, add_zero_hom] at h2
    exact h2
  have hterm2 : bcComp (bcDiffBar A) (bcComp (bcDiffBar A) (bcH0 A)) = bcZero A := by
    rw [← bcComp_assoc _ _ _ (bcDiffBar_nonInc A), bcDiffBar_sq_zero A, bcComp_zero_left]
  dsimp only [bcDiff]
  rw [bcComp_add_left, bcComp_id_left _ (bcDiffCobar_nonInc A),
      bcComp_add_left, bcComp_add_right, bcComp_add_right,
      bcComp_id_right, bcComp_id_right, hterm1, hterm2,
      bcComp_assoc _ _ _ (bcH0_nonInc A)]
  apply bcEnd_ext; intro m₁ m₂ S T
  dsimp only [bcAdd, bcNeg, bcZero]
  rw [add_zero_hom, C.add_assoc (bcDiffCobar A m₁ m₂ S T),
      C.add_assoc (C.neg (bcDiffBar A m₁ m₂ S T)),
      C.add_comm (bcComp (bcDiffBar A) (bcComp (bcH0 A) (bcDiffCobar A)) m₁ m₂ S T) (bcDiffBar A m₁ m₂ S T),
      ← C.add_assoc (C.neg (bcDiffBar A m₁ m₂ S T)),
      C.add_comm (C.neg (bcDiffBar A m₁ m₂ S T)) (bcDiffBar A m₁ m₂ S T),
      C.add_neg, C.zero_add]

private theorem bcT_intertwine {C : MonPreaddCat} (A : NonUnitalAlg C) :
    bcComp (bcDiffCobar A) (bcT A) = bcComp (bcT A) (bcDiff A) := by
  have h := congrArg (fun F => bcComp (bcT A) (bcComp F (bcT A))) (bcPert_intertwine A)
  rw [bcComp_assoc _ _ _ (bcDiffCobar_nonInc A),
      ← bcComp_assoc _ _ _ (bcPert_nonInc A),
      bcT_right_inv A, bcComp_id_left _ (bcComp_nonInc (bcDiffCobar_nonInc A)),
      bcComp_assoc _ _ _ (bcPert_nonInc A),
      bcT_left_inv A, bcComp_id_right] at h
  exact h

private theorem allCutsTrue_succ : ∀ (m : Nat) (S : Fin (m + 1) → Bool),
    allCutsTrue (m + 1) S = (S ⟨0, Nat.zero_lt_succ m⟩ && allCutsTrue m (fun j => S ⟨j.val + 1, by omega⟩)) := by
  intro m
  induction m with
  | zero =>
    intro _; rfl
  | succ m ih =>
    intro S
    change (S ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ && allCutsTrue (m + 1) (fun i => S ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) =
      (S ⟨0, Nat.zero_lt_succ (m + 1)⟩ && (S ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ && allCutsTrue m (fun j => S ⟨j.val + 1, by omega⟩)))
    rw [ih (fun i => S ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), ← Bool.and_assoc,
        Bool.and_comm (S ⟨m + 1, Nat.lt_succ_self (m + 1)⟩) (S ⟨0, Nat.zero_lt_succ (m + 1)⟩),
        Bool.and_assoc]

private theorem bcT_to_zero {C : MonPreaddCat} (A : NonUnitalAlg C) :
    ∀ (m₁ : Nat) (S : Fin m₁ → Bool) (T : Fin 0 → Bool),
      bcT A m₁ 0 S T = bcCounit A m₁ S := by
  intro m₁
  induction m₁ with
  | zero =>
    intro S T
    change bcId A 0 0 S T = bcCounit A 0 S
    dsimp only [bcId, bcCounit, cutEq, allCutsTrue]
    simp only [↓reduceDIte, ↓reduceIte]
    rfl
  | succ m ih =>
    intro S T
    have hstep : bcT A (m + 1) 0 S T =
        C.add (bcId A (m + 1) 0 S T)
          (C.neg (bcComp (bcSeries A m) (bcComp (bcDiffBar A) (bcH0 A)) (m + 1) 0 S T)) := by
      change bcSeries A (m + 1) (m + 1) 0 S T = _
      dsimp only [bcSeries]
      rw [bcSeries_comm A m]
      rfl
    have hid0 : bcId A (m + 1) 0 S T = C.zero (tensorPow C A.obj (m + 2)) (tensorPow C A.obj 1) := by
      dsimp only [bcId]
      have hne : m + 1 ≠ 0 := Nat.succ_ne_zero m
      simp only [hne, ↓reduceDIte]
    rw [hstep, hid0, C.zero_add, ← bcComp_assoc _ _ _ (bcDiffBar_nonInc A), bcComp_H0_right]
    dsimp only
    by_cases h0 : S ⟨0, Nat.zero_lt_succ m⟩ = true
    · rw [if_pos h0, bcComp_diffBar_right]
      dsimp only
      rw [homSum_single (m + 1) ⟨0, Nat.zero_lt_succ m⟩]
      · have hS0f : setCutFalse0 S ⟨0, Nat.zero_lt_succ m⟩ = false := rfl
        have hcnt0 : countFalseBefore (m + 1) (setCutFalse0 S) 0 = 0 := rfl
        rw [if_pos hS0f, hcnt0, neg_neg_hom]
        dsimp only [signHom]
        have hih : bcSeries A m m 0 (deleteCut m (setCutFalse0 S) ⟨0, Nat.zero_lt_succ m⟩) T =
            bcCounit A m (deleteCut m (setCutFalse0 S) ⟨0, Nat.zero_lt_succ m⟩) := ih _ T
        rw [hih]
        have hdel : deleteCut m (setCutFalse0 S) ⟨0, Nat.zero_lt_succ m⟩ = fun j => S ⟨j.val + 1, by omega⟩ := by
          funext j
          dsimp only [deleteCut, setCutFalse0]
          have hnot : ¬ (j.val < 0) := by omega
          have hne : j.val + 1 ≠ 0 := by omega
          rw [dif_neg hnot, if_neg hne]
        rw [hdel]
        dsimp only [bcCounit]
        rw [allCutsTrue_succ m S, h0, Bool.true_and]
        cases allCutsTrue m (fun j => S ⟨j.val + 1, by omega⟩)
        · simp only [Bool.false_eq_true, ↓reduceIte, comp_zero_left]
        · simp only [↓reduceIte]; rfl
      · intro i hne
        have hgt : 0 < i.val := by have : i.val ≠ 0 := hne; omega
        split
        · have hih : bcSeries A m m 0 (deleteCut m (setCutFalse0 S) i) T =
              bcCounit A m (deleteCut m (setCutFalse0 S) i) := ih _ T
          rw [hih]
          have hfalse : allCutsTrue m (deleteCut m (setCutFalse0 S) i) = false := by
            cases m with
            | zero => omega
            | succ m' =>
              rw [allCutsTrue_succ]
              have hd0 : deleteCut (m' + 1) (setCutFalse0 S) i ⟨0, Nat.zero_lt_succ m'⟩ = false := by
                dsimp only [deleteCut, setCutFalse0]
                rw [dif_pos hgt]
                rfl
              rw [hd0, Bool.false_and]
          dsimp only [bcCounit]
          rw [hfalse]
          simp only [Bool.false_eq_true, ↓reduceIte, comp_zero_left, signHom_zero_hom, neg_zero_hom]
        · rfl
    · rw [if_neg h0, neg_zero_hom]
      have hf : S ⟨0, Nat.zero_lt_succ m⟩ = false := by
        cases h : S ⟨0, Nat.zero_lt_succ m⟩
        · rfl
        · exact False.elim (h0 h)
      dsimp only [bcCounit]
      rw [allCutsTrue_succ m S, hf, Bool.false_and]
      simp only [Bool.false_eq_true, ↓reduceIte]

private theorem bcProj0_bcT {C : MonPreaddCat} (A : NonUnitalAlg C) :
    bcComp (bcProj0 A) (bcT A) = bcInclCounit A := by
  have hproj_zero : ∀ (a b : Nat) (U : Fin a → Bool) (V : Fin b → Bool),
      (a ≠ 0 ∨ b ≠ 0) → bcProj0 A a b U V = C.zero (tensorPow C A.obj (a + 1)) (tensorPow C A.obj (b + 1)) := by
    intro a b U V h
    cases a with
    | zero => cases b with | zero => omega | succ _ => rfl
    | succ _ => rfl
  apply bcEnd_ext; intro m₁ m₂ S T
  cases m₂ with
  | zero =>
    dsimp only [bcComp, bcInclCounit]
    rw [homSum_single (m₁ + 1) ⟨0, Nat.zero_lt_succ m₁⟩]
    · dsimp only [allCutSets, List.map, listHomSum]
      have hproj0 : bcProj0 A 0 0 (fun i => i.elim0) T = C.id (tensorPow C A.obj 1) := rfl
      rw [hproj0, C.id_comp, add_zero_hom]
      have hTeq : (fun i : Fin 0 => i.elim0) = T := funext (fun i => i.elim0)
      rw [hTeq]
      exact bcT_to_zero A m₁ S T
    · intro k hne
      apply listHomSum_zero; intro U _
      rw [hproj_zero k.val 0 U T (Or.inl hne), comp_zero_left]
  | succ m₂ =>
    dsimp only [bcComp, bcInclCounit]
    apply homSum_zero; intro k
    apply listHomSum_zero; intro U _
    rw [hproj_zero k.val (m₂ + 1) U T (Or.inr (Nat.succ_ne_zero m₂)), comp_zero_left]

private theorem bcCounit_chain_map {C : MonPreaddCat} (A : NonUnitalAlg C) :
    ∀ (m : Nat) (S : Fin m → Bool),
      homSum (m + 1) (fun k =>
        listHomSum ((allCutSets k.val).map (fun U =>
          C.comp (bcCounit A k.val U) (bcDiff A m k.val S U)))) =
        C.zero (tensorPow C A.obj (m + 1)) (tensorPow C A.obj 1) := by
  have hcomp : bcComp (bcInclCounit A) (bcDiff A) = bcZero A := by
    rw [← bcProj0_bcT A, bcComp_assoc _ _ _ (bcT_nonInc A), ← bcT_intertwine A,
        ← bcComp_assoc _ _ _ (bcDiffCobar_nonInc A), bcProj0_diffCobar A, bcComp_zero_left]
  intro m S
  have h := congrFun (congrFun (congrFun (congrFun hcomp m) 0) S) (fun i => i.elim0)
  exact h

private theorem bc_sdr_homotopy {C : MonPreaddCat} (A : NonUnitalAlg C) :
    ∃ H : BCEnd A,
      ∀ m₁ m₂ S T,
        bcAdd (bcComp (bcDiff A) H) (bcComp H (bcDiff A)) m₁ m₂ S T =
          C.add (bcId A m₁ m₂ S T) (C.neg (bcInclCounit A m₁ m₂ S T)) := by
  refine ⟨bcComp (bcH0 A) (bcT A), ?_⟩
  have hmain : bcAdd (bcComp (bcDiff A) (bcComp (bcH0 A) (bcT A)))
      (bcComp (bcComp (bcH0 A) (bcT A)) (bcDiff A)) =
      bcAdd (bcId A) (bcNeg (bcInclCounit A)) := by
    rw [← bcComp_assoc _ _ _ (bcH0_nonInc A),
        bcComp_assoc _ _ _ (bcT_nonInc A), ← bcT_intertwine A,
        ← bcComp_assoc _ _ _ (bcDiffCobar_nonInc A),
        ← bcComp_add_left]
    have hmid : bcAdd (bcComp (bcDiff A) (bcH0 A)) (bcComp (bcH0 A) (bcDiffCobar A)) =
        bcAdd (bcAdd (bcId A) (bcComp (bcDiffBar A) (bcH0 A))) (bcNeg (bcProj0 A)) := by
      dsimp only [bcDiff]
      rw [bcComp_add_left]
      have hre : bcAdd (bcAdd (bcComp (bcDiffCobar A) (bcH0 A)) (bcComp (bcDiffBar A) (bcH0 A)))
            (bcComp (bcH0 A) (bcDiffCobar A)) =
          bcAdd (bcAdd (bcComp (bcDiffCobar A) (bcH0 A)) (bcComp (bcH0 A) (bcDiffCobar A)))
            (bcComp (bcDiffBar A) (bcH0 A)) := by
        apply bcEnd_ext; intro m₁ m₂ S T
        dsimp only [bcAdd]
        rw [C.add_assoc, C.add_comm (bcComp (bcDiffBar A) (bcH0 A) m₁ m₂ S T) _, ← C.add_assoc]
      rw [hre, bcDiffCobar_H0_contraction A]
      apply bcEnd_ext; intro m₁ m₂ S T
      dsimp only [bcAdd]
      rw [C.add_assoc, C.add_comm (bcNeg (bcProj0 A) m₁ m₂ S T) _, ← C.add_assoc]
    rw [hmid, bcComp_add_left, bcT_left_inv A, bcComp_neg_left, bcProj0_bcT A]
  intro m₁ m₂ S T
  exact congrFun (congrFun (congrFun (congrFun hmain m₁) m₂) S) T

/-! ## 5. Part 4: Strict Non-Symmetry Witness (`End(Fin 2)`-Graded Linear Category) -/

private def end2Comp (f g : Bool × Bool) : Bool × Bool :=
  (if g.1 then f.2 else f.1, if g.2 then f.2 else f.1)

private theorem end2Comp_assoc (f g h : Bool × Bool) :
    end2Comp (end2Comp f g) h = end2Comp f (end2Comp g h) := by
  cases f with | mk f1 f2 =>
  cases g with | mk g1 g2 =>
  cases h with | mk h1 h2 =>
  cases f1 <;> cases f2 <;> cases g1 <;> cases g2 <;> cases h1 <;> cases h2 <;> rfl

private theorem end2Comp_id_left (f : Bool × Bool) : end2Comp (false, true) f = f := by
  cases f with | mk f1 f2 => cases f1 <;> cases f2 <;> rfl

private theorem end2Comp_id_right (f : Bool × Bool) : end2Comp f (false, true) = f := by
  cases f with | mk f1 f2 => rfl

private def end2Cat : MonPreaddCat where
  Obj := Bool × Bool
  Hom := fun X Y => { v : Int // X ≠ Y → v = 0 }
  id := fun _ => ⟨1, fun h => False.elim (h rfl)⟩
  comp := fun {X Y Z} g f => ⟨g.val * f.val, fun hxz => by
    by_cases hxy : X = Y
    · subst hxy; rw [g.property hxz]; exact Int.zero_mul _
    · rw [f.property hxy]; exact Int.mul_zero _⟩
  id_comp := fun f => Subtype.ext (Int.one_mul f.val)
  comp_id := fun f => Subtype.ext (Int.mul_one f.val)
  assoc := fun h g f => Subtype.ext (Int.mul_assoc h.val g.val f.val)
  zero := fun _ _ => ⟨0, fun _ => rfl⟩
  add := fun f g => ⟨f.val + g.val, fun h => by rw [f.property h, g.property h]; rfl⟩
  neg := fun f => ⟨-f.val, fun h => by rw [f.property h]; rfl⟩
  add_assoc := fun f g h => Subtype.ext (Int.add_assoc f.val g.val h.val)
  add_comm := fun f g => Subtype.ext (Int.add_comm f.val g.val)
  zero_add := fun f => Subtype.ext (Int.zero_add f.val)
  add_neg := fun f => Subtype.ext (Int.add_right_neg f.val)
  comp_add_left := fun g₁ g₂ f => Subtype.ext (Int.add_mul g₁.val g₂.val f.val)
  comp_add_right := fun g f₁ f₂ => Subtype.ext (Int.mul_add g.val f₁.val f₂.val)
  unit := (false, true)
  tensor := end2Comp
  tensorMap := fun {X₁ Y₁ X₂ Y₂} f g => ⟨f.val * g.val, fun hne => by
    by_cases h1 : X₁ = Y₁
    · subst h1
      by_cases h2 : X₂ = Y₂
      · subst h2; exact False.elim (hne rfl)
      · rw [g.property h2]; exact Int.mul_zero _
    · rw [f.property h1]; exact Int.zero_mul _⟩
  tensorMap_id := fun _ _ => Subtype.ext (Int.mul_one 1)
  tensorMap_comp := fun g₁ f₁ g₂ f₂ => Subtype.ext (by
    change (g₁.val * f₁.val) * (g₂.val * f₂.val) = (g₁.val * g₂.val) * (f₁.val * f₂.val)
    rw [Int.mul_assoc, ← Int.mul_assoc f₁.val g₂.val f₂.val, Int.mul_comm f₁.val g₂.val,
        Int.mul_assoc g₂.val f₁.val f₂.val, ← Int.mul_assoc])
  tensorMap_add_left := fun f₁ f₂ g => Subtype.ext (Int.add_mul f₁.val f₂.val g.val)
  tensorMap_add_right := fun f g₁ g₂ => Subtype.ext (Int.mul_add f.val g₁.val g₂.val)
  α := fun X Y Z => {
    hom := ⟨1, fun h => False.elim (h (end2Comp_assoc X Y Z))⟩
    inv := ⟨1, fun h => False.elim (h (end2Comp_assoc X Y Z).symm)⟩
    inv_hom := Subtype.ext (Int.mul_one 1)
    hom_inv := Subtype.ext (Int.mul_one 1)
  }
  α_nat := fun f g h => Subtype.ext (by
    change 1 * ((f.val * g.val) * h.val) = (f.val * (g.val * h.val)) * 1
    rw [Int.one_mul, Int.mul_one, Int.mul_assoc])
  lUnitor := fun X => {
    hom := ⟨1, fun h => False.elim (h (end2Comp_id_left X))⟩
    inv := ⟨1, fun h => False.elim (h (end2Comp_id_left X).symm)⟩
    inv_hom := Subtype.ext (Int.mul_one 1)
    hom_inv := Subtype.ext (Int.mul_one 1)
  }
  lUnitor_nat := fun f => Subtype.ext (by
    change 1 * (1 * f.val) = f.val * 1
    rw [Int.one_mul, Int.one_mul, Int.mul_one])
  rUnitor := fun X => {
    hom := ⟨1, fun h => False.elim (h (end2Comp_id_right X))⟩
    inv := ⟨1, fun h => False.elim (h (end2Comp_id_right X).symm)⟩
    inv_hom := Subtype.ext (Int.mul_one 1)
    hom_inv := Subtype.ext (Int.mul_one 1)
  }
  rUnitor_nat := fun f => Subtype.ext (by
    change 1 * (f.val * 1) = f.val * 1
    rw [Int.one_mul])
  pentagon := fun _ _ _ _ => Subtype.ext rfl
  triangle := fun _ _ => Subtype.ext rfl

private theorem strict_non_symmetry_witness :
    ∃ C : MonPreaddCat,
      (∃ X Y : C.Obj, ∀ _ : CatIso C.Hom C.id C.comp (C.tensor X Y) (C.tensor Y X), False) ∧
      (∃ A : NonUnitalAlg C, A.mul ≠ C.zero (C.tensor A.obj A.obj) A.obj) ∧
      (∃ A : AugAlg C, A.mul ≠ C.zero (C.tensor A.obj A.obj) A.obj) := by
  refine ⟨end2Cat, ?_, ?_, ?_⟩
  · refine ⟨(false, false), (true, true), ?_⟩
    intro iso
    have hne : end2Cat.tensor (false, false) (true, true) ≠
        end2Cat.tensor (true, true) (false, false) := fun h => Bool.noConfusion (congrArg Prod.fst h)
    have h0 : iso.hom.val = 0 := iso.hom.property hne
    have h1 := congrArg Subtype.val iso.inv_hom
    change iso.inv.val * iso.hom.val = 1 at h1
    rw [h0, Int.mul_zero] at h1
    exact absurd h1 (by decide)
  · let A : NonUnitalAlg end2Cat := {
      obj := (false, false)
      mul := ⟨1, fun h => False.elim (h rfl)⟩
      mul_assoc := Subtype.ext rfl
    }
    refine ⟨A, ?_⟩
    intro heq
    have hv := congrArg Subtype.val heq
    exact absurd hv (by decide)
  · let A : AugAlg end2Cat := {
      obj := (false, true)
      mul := ⟨1, fun h => False.elim (h rfl)⟩
      eta := ⟨1, fun h => False.elim (h rfl)⟩
      eps := ⟨1, fun h => False.elim (h rfl)⟩
      mul_assoc := Subtype.ext (by decide)
      mul_eta_left := Subtype.ext (by decide)
      mul_eta_right := Subtype.ext (by decide)
      eps_eta := Subtype.ext (by decide)
      eps_mul := Subtype.ext (by decide)
    }
    refine ⟨A, ?_⟩
    intro heq
    have hv := congrArg Subtype.val heq
    exact absurd hv (by decide)

end OMA.S_mo_489090

theorem OMA.solution : type_of% @OMA.S_mo_489090.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C A
    exact ⟨OMA.S_mo_489090.twoSidedBarDiff_sq_zero A,
           OMA.S_mo_489090.oneSidedBarAug_coaug A,
           OMA.S_mo_489090.oneSidedBarDiff_homotopy_zero A,
           OMA.S_mo_489090.oneSidedBarDiff_homotopy_succ A⟩
  · intro C A K
    exact ⟨⟨OMA.S_mo_489090.barDiff_sq_zero A,
            OMA.S_mo_489090.deconcat_coassoc A.obj,
            OMA.S_mo_489090.barDiff_leibniz A⟩,
           ⟨OMA.S_mo_489090.cobarDiff_sq_zero K,
            OMA.S_mo_489090.concat_assoc K.obj,
            OMA.S_mo_489090.cobarDiff_leibniz K⟩,
           ⟨OMA.S_mo_489090.cobar_tw_bijection K A,
            OMA.S_mo_489090.bar_tw_bijection K A⟩⟩
  · intro C A
    refine ⟨?_, ?_, OMA.S_mo_489090.bcCounit_chain_map A, OMA.S_mo_489090.bc_sdr_homotopy A⟩
    · intro m₁ m₂ S T
      exact congrFun (congrFun (congrFun (congrFun (OMA.S_mo_489090.bcDiff_sq_zero A) m₁) m₂) S) T
    · intro S
      rfl
  · exact OMA.S_mo_489090.strict_non_symmetry_witness
