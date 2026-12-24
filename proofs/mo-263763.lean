import OMAStatements.S_mo_263763
import Mathlib.Logic.Equiv.Defs

/-!
# Proof of MathOverflow 263763

1. Elementary Euclidean linear algebra over `ℚ^d` and counting bijections on `Fin m`
   (completely constructive, zero `Classical.choice`).
2. Root system and Weyl group theory from first principles:
   - simple reflections permute `Φ⁺ \ {α_i}` and send `α_i ↦ -α_i`;
   - length step formula `ℓ(w s_i) = ℓ(w) ± 1`;
   - exchange / deletion condition and faithfulness `w(Φ⁺) ⊆ Φ⁺ → w = 1`.
3. Levi coset representative theorem:
   - `W^L = { w ∈ W | ∀ i ∈ J, w(α_i) ∈ Φ⁺ }`;
   - every `w ∈ W` decomposes uniquely as `w = u · v` with `u ∈ W^L`, `v ∈ W_L`, and
     `ℓ(w) = ℓ(u) + ℓ(v)`.
4. Concrete witnesses: Type `A_2` (`GL_3` Borel/Levi matrix conjugation equivalence) and
   non-simply-laced Type `B_2` (`SO_5 / Sp_4`).
-/

namespace MO263763Proof

open OMA.S_mo_263763

/-! ## Section 1: Elementary `Rat`, `sumFin`, `countFin`, `dot`, and `reflVec` -/

theorem q_sub_self (x : Rat) : x - x = 0 := by
  rw [Rat.sub_eq_add_neg, Rat.add_neg_cancel]

theorem q_sub_zero (x : Rat) : x - 0 = x := by
  rw [Rat.sub_eq_add_neg]; exact Rat.add_zero x

theorem q_zero_sub (x : Rat) : 0 - x = -x := by
  rw [Rat.sub_eq_add_neg, Rat.zero_add]

theorem q_add_sub_cancel (a b : Rat) : a + b - b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]

theorem q_sub_add_cancel (a b : Rat) : a - b + b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]

theorem q_sub_eq_zero {a b : Rat} (h : a - b = 0) : a = b := by
  have := congrArg (· + b) h
  rw [q_sub_add_cancel, Rat.zero_add] at this
  exact this

theorem q_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]

theorem q_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]

theorem q_div_mul_cancel (a b : Rat) (hb : b ≠ 0) : (a / b) * b = a := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel b hb, Rat.mul_one]

theorem q_mul_div_cancel (a b : Rat) (hb : b ≠ 0) : b * (a / b) = a := by
  rw [Rat.mul_comm, q_div_mul_cancel a b hb]

theorem q_div_add (a b c : Rat) : (a + b) / c = a / c + b / c := by
  rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.add_mul]

theorem q_mul_div_assoc (a b c : Rat) : a * (b / c) = (a * b) / c := by
  rw [Rat.div_def, Rat.div_def, Rat.mul_assoc]

theorem q_neg_div (a b : Rat) : (-a) / b = -(a / b) := by
  rw [Rat.div_def, Rat.div_def, Rat.neg_mul]

theorem q_zero_div (b : Rat) : (0 : Rat) / b = 0 := by
  rw [Rat.div_def, Rat.zero_mul]

theorem sumFin_congr {n : Nat} (f g : Fin n → Rat) (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc), h (Fin.last n)]

theorem sumFin_zero (n : Nat) : sumFin n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumFin, ih, Rat.add_zero]

theorem sumFin_add {n : Nat} (f g : Fin n → Rat) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => simp [sumFin, Rat.add_zero]
  | succ n ih =>
    simp only [sumFin, ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    have h4 : ∀ a b c d : Rat, (a + b) + (c + d) = (a + c) + (b + d) := by
      intro a b c d
      rw [Rat.add_assoc a b (c + d), ← Rat.add_assoc b c d, Rat.add_comm b c,
          Rat.add_assoc c b d, ← Rat.add_assoc a c (b + d)]
    exact h4 _ _ _ _

theorem sumFin_neg {n : Nat} (f : Fin n → Rat) :
    sumFin n (fun i => -(f i)) = -(sumFin n f) := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin, ih (fun i => f i.castSucc)]
    rw [Rat.neg_add]

theorem sumFin_sub {n : Nat} (f g : Fin n → Rat) :
    sumFin n (fun i => f i - g i) = sumFin n f - sumFin n g := by
  have h : (fun i => f i - g i) = (fun i => f i + -(g i)) := funext (fun i => Rat.sub_eq_add_neg _ _)
  rw [h, sumFin_add, sumFin_neg, ← Rat.sub_eq_add_neg]

theorem sumFin_mul_left {n : Nat} (c : Rat) (f : Fin n → Rat) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin, ih (fun i => f i.castSucc), Rat.mul_add]

theorem sumFin_mul_right {n : Nat} (f : Fin n → Rat) (c : Rat) :
    sumFin n (fun i => f i * c) = sumFin n f * c := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin, ih (fun i => f i.castSucc), Rat.add_mul]

theorem sumFin_swap {n m : Nat} (f : Fin n → Fin m → Rat) :
    sumFin n (fun i => sumFin m (fun j => f i j)) =
    sumFin m (fun j => sumFin n (fun i => f i j)) := by
  induction n with
  | zero => simp only [sumFin]; exact (sumFin_zero m).symm
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i j => f i.castSucc j), ← sumFin_add]

theorem sumFin_single {n : Nat} (f : Fin n → Rat) (i0 : Fin n)
    (h : ∀ i : Fin n, i ≠ i0 → f i = 0) :
    sumFin n f = f i0 := by
  induction n with
  | zero => exact Fin.elim0 i0
  | succ n ih =>
    simp only [sumFin]
    by_cases hi : i0.val < n
    · have hlast : f (Fin.last n) = 0 := h (Fin.last n) (fun heq => by
        have := congrArg Fin.val heq; simp [Fin.last] at this; omega)
      rw [hlast, Rat.add_zero]
      have h1 := ih (fun i => f i.castSucc) ⟨i0.val, hi⟩ (fun i hne =>
        h i.castSucc (fun heq => hne (Fin.ext (by simpa using congrArg Fin.val heq))))
      rw [h1]; congr 1
    · have hlast : i0 = Fin.last n := Fin.ext (by simp [Fin.last]; omega)
      subst hlast
      have hzero : sumFin n (fun i => f i.castSucc) = 0 := by
        rw [sumFin_congr (fun i => f i.castSucc) (fun _ => 0) (fun i =>
          h i.castSucc (fun heq => by
            have := congrArg Fin.val heq; simp [Fin.last] at this; omega))]
        exact sumFin_zero n
      rw [hzero, Rat.zero_add]

/-- Constructive linear search on `Fin n`. -/
def findFin {n : Nat} (p : Fin n → Bool) : Option (Fin n) :=
  match n with
  | 0 => none
  | m + 1 =>
    match findFin (fun i : Fin m => p i.castSucc) with
    | some i => some i.castSucc
    | none => if p (Fin.last m) then some (Fin.last m) else none

theorem findFin_some {n : Nat} {p : Fin n → Bool} {i : Fin n}
    (h : findFin p = some i) : p i = true := by
  induction n with
  | zero => simp [findFin] at h
  | succ m ih =>
    simp only [findFin] at h
    cases hf : findFin (fun j : Fin m => p j.castSucc) with
    | some j =>
      rw [hf] at h
      have hij : j.castSucc = i := Option.some.inj h
      rw [← hij]; exact ih hf
    | none =>
      rw [hf] at h
      by_cases hp : p (Fin.last m) = true
      · rw [hp] at h; simp at h; rw [← h]; exact hp
      · have hp' : p (Fin.last m) = false := by cases h1 : p (Fin.last m) <;> simp_all
        rw [hp'] at h; simp at h

theorem findFin_none {n : Nat} {p : Fin n → Bool}
    (h : findFin p = none) (i : Fin n) : p i = false := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    simp only [findFin] at h
    cases hf : findFin (fun j : Fin m => p j.castSucc) with
    | some j => rw [hf] at h; simp at h
    | none =>
      rw [hf] at h
      by_cases hi : i.val < m
      · have h1 := ih hf ⟨i.val, hi⟩
        have heq : (⟨i.val, hi⟩ : Fin m).castSucc = i := Fin.ext rfl
        rw [← heq]; exact h1
      · have heq : i = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
        rw [heq]
        cases hp : p (Fin.last m)
        · rfl
        · rw [hp] at h; simp at h

theorem countFin_congr {n : Nat} (p q : Fin n → Bool) (h : ∀ i, p i = q i) :
    countFin n p = countFin n q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [countFin, ih (fun i => p i.castSucc) (fun i => q i.castSucc) (fun i => h i.castSucc),
               h (Fin.last n)]

theorem countFin_eq_zero_iff {n : Nat} (p : Fin n → Bool) :
    countFin n p = 0 ↔ ∀ i : Fin n, p i = false := by
  induction n with
  | zero => exact ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | succ n ih =>
    simp only [countFin]
    constructor
    · intro h i
      have h1 : countFin n (fun j => p j.castSucc) = 0 := by
        cases hp : p (Fin.last n) <;> simp [hp] at h <;> omega
      have h2 : p (Fin.last n) = false := by
        cases hp : p (Fin.last n) <;> simp [hp] at h ⊢
      by_cases hi : i.val < n
      · have h3 := (ih (fun j => p j.castSucc)).mp h1 ⟨i.val, hi⟩
        have heq : (⟨i.val, hi⟩ : Fin n).castSucc = i := Fin.ext rfl
        rw [← heq]; exact h3
      · have heq : i = Fin.last n := Fin.ext (by simp [Fin.last]; omega)
        rw [heq]; exact h2
    · intro h
      have h1 : countFin n (fun j => p j.castSucc) = 0 :=
        (ih (fun j => p j.castSucc)).mpr (fun j => h j.castSucc)
      rw [h1, h (Fin.last n)]; rfl

theorem countFin_pos_of_true {n : Nat} (p : Fin n → Bool) (i : Fin n) (h : p i = true) :
    0 < countFin n p := by
  cases hc : countFin n p with
  | zero =>
    have hf := (countFin_eq_zero_iff p).mp hc i
    rw [h] at hf; cases hf
  | succ k => omega

theorem countFin_single {n : Nat} (p : Fin n → Bool) (i0 : Fin n)
    (h : ∀ i : Fin n, i ≠ i0 → p i = false) :
    countFin n p = if p i0 then 1 else 0 := by
  induction n with
  | zero => exact Fin.elim0 i0
  | succ n ih =>
    simp only [countFin]
    by_cases hi : i0.val < n
    · have hlast : p (Fin.last n) = false := h (Fin.last n) (fun heq => by
        have := congrArg Fin.val heq; simp [Fin.last] at this; omega)
      rw [hlast]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have h1 := ih (fun i => p i.castSucc) ⟨i0.val, hi⟩ (fun i hne =>
        h i.castSucc (fun heq => hne (Fin.ext (by simpa using congrArg Fin.val heq))))
      have heq : (⟨i0.val, hi⟩ : Fin n).castSucc = i0 := Fin.ext rfl
      rw [h1, heq]
    · have hlast : i0 = Fin.last n := Fin.ext (by simp [Fin.last]; omega)
      subst hlast
      have hzero : countFin n (fun i => p i.castSucc) = 0 :=
        (countFin_eq_zero_iff _).mpr (fun i => h i.castSucc (fun heq => by
          have := congrArg Fin.val heq; simp [Fin.last] at this; omega))
      rw [hzero, Nat.zero_add]

/-- Updating a single coordinate in `countFin`. -/
theorem countFin_update {n : Nat} (p : Fin n → Bool) (i0 : Fin n) (b : Bool) :
    countFin n (fun i => if i = i0 then b else p i) + (if p i0 then 1 else 0) =
    countFin n p + (if b then 1 else 0) := by
  induction n with
  | zero => exact Fin.elim0 i0
  | succ n ih =>
    simp only [countFin]
    by_cases hi : i0.val < n
    · have hne_last : Fin.last n ≠ i0 := fun heq => by
        have := congrArg Fin.val heq; simp [Fin.last] at this; omega
      simp only [hne_last, ↓reduceIte]
      have h1 := ih (fun i => p i.castSucc) ⟨i0.val, hi⟩
      have heq : (⟨i0.val, hi⟩ : Fin n).castSucc = i0 := Fin.ext rfl
      have hcongr : countFin n (fun i => if i.castSucc = i0 then b else p i.castSucc) =
                    countFin n (fun i => if i = ⟨i0.val, hi⟩ then b else p i.castSucc) := by
        apply countFin_congr; intro i
        by_cases h2 : i = ⟨i0.val, hi⟩
        · subst h2; simp [heq]
        · have h3 : i.castSucc ≠ i0 := fun h4 => h2 (Fin.ext (by simpa using congrArg Fin.val h4))
          simp [h2, h3]
      rw [heq] at h1
      rw [hcongr]
      omega
    · have hlast : i0 = Fin.last n := Fin.ext (by simp [Fin.last]; omega)
      subst hlast
      have hcongr : countFin n (fun i => if i.castSucc = Fin.last n then b else p i.castSucc) =
                    countFin n (fun i => p i.castSucc) := by
        apply countFin_congr; intro i
        have hne : i.castSucc ≠ Fin.last n := fun h4 => by
          have := congrArg Fin.val h4; simp [Fin.last] at this; omega
        simp [hne]
      rw [hcongr]; simp only [↓reduceIte]; omega

/-- Swapping two elements of `Fin n`. -/
def swapFin {n : Nat} (a b : Fin n) (x : Fin n) : Fin n :=
  if x = a then b else if x = b then a else x

theorem swapFin_invol {n : Nat} (a b x : Fin n) : swapFin a b (swapFin a b x) = x := by
  simp only [swapFin]
  by_cases ha : x = a
  · subst ha; simp
  · by_cases hb : x = b
    · subst hb; simp [ha]
    · simp [ha, hb]

theorem countFin_swap {n : Nat} (p : Fin n → Bool) (a b : Fin n) :
    countFin n (fun x => p (swapFin a b x)) = countFin n p := by
  by_cases hab : a = b
  · subst hab
    apply countFin_congr; intro x; simp [swapFin]
    split <;> simp_all
  · have hstep1 : countFin n (fun x => p (swapFin a b x)) =
        countFin n (fun x => if x = a then p b else if x = b then p a else p x) := by
      apply countFin_congr; intro x; simp only [swapFin]
      by_cases ha : x = a
      · simp [ha]
      · by_cases hb : x = b
        · subst hb; simp [Ne.symm hab]
        · simp [ha, hb]
    rw [hstep1]
    have h1 := countFin_update (fun x => if x = b then p a else p x) a (p b)
    have h2 := countFin_update p b (p a)
    simp only [hab, ↓reduceIte] at h1
    omega

/-- Bijection invariance of `countFin`. -/
theorem countFin_bij {n : Nat} (p : Fin n → Bool) (f g : Fin n → Fin n)
    (hfg : ∀ x, f (g x) = x) (hgf : ∀ x, g (f x) = x) :
    countFin n (fun x => p (f x)) = countFin n p := by
  induction n with
  | zero => rfl
  | succ m ih =>
    let a : Fin (m + 1) := f (Fin.last m)
    let f' : Fin (m + 1) → Fin (m + 1) := fun x => swapFin a (Fin.last m) (f x)
    let g' : Fin (m + 1) → Fin (m + 1) := fun y => g (swapFin a (Fin.last m) y)
    have hf'_last : f' (Fin.last m) = Fin.last m := by
      dsimp only [f', a, swapFin]; rw [if_pos rfl]
    have hfg' : ∀ y, f' (g' y) = y := by
      intro y; simp only [f', g', hfg, swapFin_invol]
    have hgf' : ∀ x, g' (f' x) = x := by
      intro x; simp only [f', g', swapFin_invol, hgf]
    have hf'_lt : ∀ i : Fin m, (f' i.castSucc).val < m := by
      intro i
      have hne : f' i.castSucc ≠ Fin.last m := by
        intro heq
        have h1 : i.castSucc = Fin.last m := by
          calc i.castSucc = g' (f' i.castSucc) := (hgf' i.castSucc).symm
            _ = g' (Fin.last m) := by rw [heq]
            _ = g' (f' (Fin.last m)) := by rw [hf'_last]
            _ = Fin.last m := hgf' (Fin.last m)
        have := congrArg Fin.val h1; simp [Fin.last] at this; omega
      have hlt := (f' i.castSucc).isLt
      by_contra hge
      exact hne (Fin.ext (by simp [Fin.last]; omega))
    have hg'_lt : ∀ j : Fin m, (g' j.castSucc).val < m := by
      intro j
      have hne : g' j.castSucc ≠ Fin.last m := by
        intro heq
        have h1 : j.castSucc = Fin.last m := by
          rw [← hfg' j.castSucc, heq, hf'_last]
        have := congrArg Fin.val h1; simp [Fin.last] at this; omega
      have hlt := (g' j.castSucc).isLt
      by_contra hge
      exact hne (Fin.ext (by simp [Fin.last]; omega))
    let fm : Fin m → Fin m := fun i => ⟨(f' i.castSucc).val, hf'_lt i⟩
    let gm : Fin m → Fin m := fun j => ⟨(g' j.castSucc).val, hg'_lt j⟩
    have hfm_gm : ∀ j, fm (gm j) = j := by
      intro j; apply Fin.ext; simp only [fm, gm]
      have h1 : (⟨(g' j.castSucc).val, hg'_lt j⟩ : Fin m).castSucc = g' j.castSucc := Fin.ext rfl
      rw [h1, hfg']; rfl
    have hgm_fm : ∀ i, gm (fm i) = i := by
      intro i; apply Fin.ext; simp only [fm, gm]
      have h1 : (⟨(f' i.castSucc).val, hf'_lt i⟩ : Fin m).castSucc = f' i.castSucc := Fin.ext rfl
      rw [h1, hgf']; rfl
    let p' : Fin (m + 1) → Bool := fun y => p (swapFin a (Fin.last m) y)
    have h1 : countFin (m + 1) (fun x => p (f x)) = countFin (m + 1) (fun x => p' (f' x)) := by
      apply countFin_congr; intro x; simp only [p', f', swapFin_invol]
    rw [h1]
    simp only [countFin, hf'_last]
    have h2 : countFin m (fun i => p' (f' i.castSucc)) = countFin m (fun i => p' (fm i).castSucc) := by
      apply countFin_congr; intro i; congr 1
    rw [h2, ih (fun j => p' j.castSucc) fm gm hfm_gm hgm_fm]
    change countFin (m + 1) p' = countFin (m + 1) p
    exact countFin_swap p a (Fin.last m)

theorem vecEq_iff {d : Nat} (u v : Fin d → Rat) : vecEq d u v = true ↔ u = v := by
  simp only [vecEq, beq_iff_eq, countFin_eq_zero_iff]
  constructor
  · intro h; funext k
    have hk := h k
    by_contra hne; simp [hne] at hk
  · intro h k; subst h; simp

theorem dot_comm {d : Nat} (u v : Fin d → Rat) : dot u v = dot v u := by
  apply sumFin_congr; intro k; exact Rat.mul_comm (u k) (v k)

theorem dot_zero_left {d : Nat} (v : Fin d → Rat) : dot (fun _ => 0) v = 0 := by
  simp only [dot, Rat.zero_mul, sumFin_zero]

theorem dot_add_left {d : Nat} (u1 u2 v : Fin d → Rat) :
    dot (fun k => u1 k + u2 k) v = dot u1 v + dot u2 v := by
  simp only [dot, Rat.add_mul, sumFin_add]

theorem dot_sub_left {d : Nat} (u1 u2 v : Fin d → Rat) :
    dot (fun k => u1 k - u2 k) v = dot u1 v - dot u2 v := by
  simp only [dot, q_sub_mul, sumFin_sub]

theorem dot_sub_right {d : Nat} (u v1 v2 : Fin d → Rat) :
    dot u (fun k => v1 k - v2 k) = dot u v1 - dot u v2 := by
  rw [dot_comm, dot_sub_left, dot_comm v1 u, dot_comm v2 u]

theorem dot_smul_left {d : Nat} (c : Rat) (u v : Fin d → Rat) :
    dot (fun k => c * u k) v = c * dot u v := by
  simp only [dot, Rat.mul_assoc, sumFin_mul_left]

theorem dot_smul_right {d : Nat} (c : Rat) (u v : Fin d → Rat) :
    dot u (fun k => c * v k) = c * dot u v := by
  rw [dot_comm, dot_smul_left, dot_comm]

theorem dot_neg_left {d : Nat} (u v : Fin d → Rat) :
    dot (fun k => -(u k)) v = -(dot u v) := by
  simp only [dot, Rat.neg_mul, sumFin_neg]

theorem dot_sumFin_left {d n : Nat} (f : Fin n → (Fin d → Rat)) (v : Fin d → Rat) :
    dot (fun k => sumFin n (fun i => f i k)) v = sumFin n (fun i => dot (f i) v) := by
  simp only [dot]
  rw [sumFin_congr _ (fun k => sumFin n (fun i => f i k * v k)) (fun k => (sumFin_mul_right _ _).symm)]
  exact sumFin_swap (fun k i => f i k * v k)

theorem reflVec_self {d : Nat} (α : Fin d → Rat) (hα : dot α α ≠ 0) :
    reflVec α α = fun k => -(α k) := by
  funext k; simp only [reflVec]
  have h1 : 2 * dot α α / dot α α = 2 := by
    rw [← q_mul_div_assoc, Rat.div_def, Rat.mul_inv_cancel _ hα, Rat.mul_one]
  rw [h1]
  have h2 : (2 : Rat) * α k = α k + α k := by
    have : (2 : Rat) = 1 + 1 := by change ((1 + 1 : Int) : Rat) = ((1 : Int) : Rat) + ((1 : Int) : Rat); exact Rat.intCast_add 1 1
    rw [this, Rat.add_mul, Rat.one_mul]
  rw [h2, Rat.sub_eq_add_neg, Rat.neg_add, ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]

theorem reflVec_linear_add {d : Nat} (α u v : Fin d → Rat) :
    reflVec α (fun k => u k + v k) = fun k => reflVec α u k + reflVec α v k := by
  funext k; simp only [reflVec, dot_add_left, Rat.mul_add, q_div_add, Rat.add_mul]
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add]
  have h4 : ∀ a b c d : Rat, (a + b) + (c + d) = (a + c) + (b + d) := by
    intro a b c d
    rw [Rat.add_assoc a b (c + d), ← Rat.add_assoc b c d, Rat.add_comm b c,
        Rat.add_assoc c b d, ← Rat.add_assoc a c (b + d)]
  exact h4 _ _ _ _

theorem reflVec_linear_smul {d : Nat} (α : Fin d → Rat) (c : Rat) (v : Fin d → Rat) :
    reflVec α (fun k => c * v k) = fun k => c * reflVec α v k := by
  funext k; simp only [reflVec, dot_smul_left, q_mul_sub]
  congr 1
  rw [← Rat.mul_assoc, Rat.mul_comm (2 : Rat) c, Rat.mul_assoc, ← q_mul_div_assoc, Rat.mul_assoc]

theorem reflVec_zero {d : Nat} (α : Fin d → Rat) :
    reflVec α (fun _ => 0) = fun _ => 0 := by
  funext k; simp only [reflVec, dot_zero_left, Rat.mul_zero, q_zero_div, Rat.zero_mul, q_sub_self]

theorem reflVec_neg {d : Nat} (α v : Fin d → Rat) :
    reflVec α (fun k => -(v k)) = fun k => -(reflVec α v k) := by
  have h : (fun k => -(v k)) = fun k => (-1 : Rat) * v k := by
    funext k; rw [Rat.neg_mul, Rat.one_mul]
  rw [h, reflVec_linear_smul]
  funext k; rw [Rat.neg_mul, Rat.one_mul]

theorem reflVec_sumFin {d n : Nat} (α : Fin d → Rat) (f : Fin n → (Fin d → Rat)) :
    reflVec α (fun k => sumFin n (fun i => f i k)) =
    fun k => sumFin n (fun i => reflVec α (f i) k) := by
  induction n with
  | zero => simp only [sumFin]; exact reflVec_zero α
  | succ n ih =>
    simp only [sumFin]
    rw [reflVec_linear_add, ih (fun i => f i.castSucc)]

theorem reflVec_dot_self {d : Nat} (α v : Fin d → Rat) (hα : dot α α ≠ 0) :
    dot (reflVec α v) α = -(dot v α) := by
  simp only [reflVec]
  rw [dot_sub_left, dot_smul_left, q_div_mul_cancel _ _ hα]
  have h2 : (2 : Rat) * dot v α = dot v α + dot v α := by
    have : (2 : Rat) = 1 + 1 := by change ((1 + 1 : Int) : Rat) = ((1 : Int) : Rat) + ((1 : Int) : Rat); exact Rat.intCast_add 1 1
    rw [this, Rat.add_mul, Rat.one_mul]
  rw [h2, Rat.sub_eq_add_neg, Rat.neg_add, ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]

theorem reflVec_invol {d : Nat} (α v : Fin d → Rat) (hα : dot α α ≠ 0) :
    reflVec α (reflVec α v) = v := by
  funext k
  have hd := reflVec_dot_self α v hα
  change reflVec α v k - (2 * dot (reflVec α v) α / dot α α) * α k = v k
  rw [hd, Rat.mul_neg, q_neg_div, Rat.neg_mul, Rat.sub_eq_add_neg, Rat.neg_neg]
  change (v k - (2 * dot v α / dot α α) * α k) + (2 * dot v α / dot α α) * α k = v k
  exact q_sub_add_cancel _ _

theorem reflVec_dot {d : Nat} (α u v : Fin d → Rat) (hα : dot α α ≠ 0) :
    dot (reflVec α u) (reflVec α v) = dot u v := by
  simp only [reflVec]
  rw [dot_sub_left, dot_sub_right, dot_sub_right, dot_smul_left, dot_smul_right,
      dot_smul_left, dot_smul_right]
  have h1 : (2 * dot v α / dot α α) * dot α α = 2 * dot v α := q_div_mul_cancel _ _ hα
  rw [h1, ← Rat.mul_assoc, Rat.mul_comm (2 * dot u α / dot α α) (2 : Rat)]
  have h2 : (2 * dot u α / dot α α) * dot v α = (2 * dot v α / dot α α) * dot u α := by
    rw [Rat.div_def, Rat.div_def]
    calc 2 * dot u α * (dot α α)⁻¹ * dot v α
        = 2 * (dot u α * (dot α α)⁻¹) * dot v α := by rw [Rat.mul_assoc 2]
      _ = 2 * ((dot α α)⁻¹ * dot u α) * dot v α := by rw [Rat.mul_comm (dot u α)]
      _ = 2 * (dot α α)⁻¹ * dot u α * dot v α := by rw [← Rat.mul_assoc 2]
      _ = 2 * (dot α α)⁻¹ * (dot u α * dot v α) := Rat.mul_assoc _ _ _
      _ = 2 * (dot α α)⁻¹ * (dot v α * dot u α) := by rw [Rat.mul_comm (dot u α) (dot v α)]
      _ = 2 * (dot α α)⁻¹ * dot v α * dot u α := (Rat.mul_assoc _ _ _).symm
      _ = 2 * ((dot α α)⁻¹ * dot v α) * dot u α := by rw [Rat.mul_assoc 2]
      _ = 2 * (dot v α * (dot α α)⁻¹) * dot u α := by rw [Rat.mul_comm (dot α α)⁻¹]
      _ = 2 * dot v α * (dot α α)⁻¹ * dot u α := by rw [← Rat.mul_assoc 2]
  have h3 : (2 : Rat) * (2 * dot u α / dot α α) * dot v α =
            (2 * dot u α / dot α α) * dot v α + (2 * dot v α / dot α α) * dot u α := by
    have ht : (2 : Rat) = 1 + 1 := by change ((1 + 1 : Int) : Rat) = ((1 : Int) : Rat) + ((1 : Int) : Rat); exact Rat.intCast_add 1 1
    calc (2 : Rat) * (2 * dot u α / dot α α) * dot v α
        = ((1 + 1) * (2 * dot u α / dot α α)) * dot v α := by rw [← ht]
      _ = (2 * dot u α / dot α α + 2 * dot u α / dot α α) * dot v α := by rw [Rat.add_mul, Rat.one_mul]
      _ = (2 * dot u α / dot α α) * dot v α + (2 * dot u α / dot α α) * dot v α := Rat.add_mul _ _ _
      _ = (2 * dot u α / dot α α) * dot v α + (2 * dot v α / dot α α) * dot u α := by rw [h2]
  rw [dot_comm α v]
  rw [h3]
  -- Now: (dot u v - A) - (B - (A + B)) = dot u v
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
  generalize dot u v = X
  generalize (2 * dot u α / dot α α) * dot v α = A
  generalize (2 * dot v α / dot α α) * dot u α = B
  calc (X + -B) + (-A + (A + B))
      = (X + -B) + ((-A + A) + B) := by rw [← Rat.add_assoc (-A) A B]
    _ = (X + -B) + (0 + B) := by rw [Rat.neg_add_cancel]
    _ = (X + -B) + B := by rw [Rat.zero_add]
    _ = X + (-B + B) := Rat.add_assoc X (-B) B
    _ = X + 0 := by rw [Rat.neg_add_cancel]
    _ = X := Rat.add_zero X

/-! ## Section 2: Root Systems, Simple Reflections, Length, and Exchange Condition -/

theorem isPos_iff {d m r : Nat} (R : RootSystem d m r) (α : Fin m) :
    isPos R α = true ↔ ∀ i : Fin r, 0 ≤ R.coord α i := by
  simp only [isPos, beq_iff_eq, countFin_eq_zero_iff]
  constructor
  · intro h i
    have hi := h i
    by_contra hlt
    have hlt' : R.coord α i < 0 := by omega
    simp [hlt'] at hi
  · intro h i
    have hi := h i
    have hnl : ¬ (R.coord α i < 0) := by omega
    simp [hnl]

theorem isPos_false_iff {d m r : Nat} (R : RootSystem d m r) (α : Fin m) :
    isPos R α = false ↔ ∀ i : Fin r, R.coord α i ≤ 0 := by
  constructor
  · intro hf
    rcases R.coord_sign α with hpos | hneg
    · exfalso
      have ht := (isPos_iff R α).mpr hpos
      rw [ht] at hf; cases hf
    · exact hneg
  · intro hneg
    cases hp : isPos R α
    · rfl
    · exfalso
      have hpos := (isPos_iff R α).mp hp
      have hzero : ∀ i : Fin r, R.coord α i = 0 := fun i => by
        have h1 := hpos i; have h2 := hneg i; omega
      have hroot0 : R.root α = fun _ => 0 := by
        funext k; rw [R.root_eq_coord α k]
        rw [sumFin_congr _ (fun _ => 0) (fun i => by rw [hzero i]; simp)]
        exact sumFin_zero r
      have hdot0 : dot (R.root α) (R.root α) = 0 := by rw [hroot0]; exact dot_zero_left _
      exact R.root_ne_zero α hdot0

theorem isLeviRoot_iff {d m r : Nat} (R : RootSystem d m r) (J : Fin r → Bool) (α : Fin m) :
    isLeviRoot R J α = true ↔ ∀ i : Fin r, J i = false → R.coord α i = 0 := by
  simp only [isLeviRoot, beq_iff_eq, countFin_eq_zero_iff]
  constructor
  · intro h i hJ
    have hi := h i
    rw [hJ] at hi
    by_contra hne
    simp [hne] at hi
  · intro h i
    cases hJ : J i
    · simp [h i hJ]
    · simp

theorem coord_simple {d m r : Nat} (R : RootSystem d m r) (i j : Fin r) :
    R.coord (R.simple i) j = if j = i then 1 else 0 := by
  have hlin : ∀ k : Fin d,
      sumFin r (fun t => ((R.coord (R.simple i) t : Rat) - (if t = i then 1 else 0)) * R.root (R.simple t) k) = 0 := by
    intro k
    have h1 : sumFin r (fun t => ((R.coord (R.simple i) t : Rat) - (if t = i then 1 else 0)) * R.root (R.simple t) k) =
        sumFin r (fun t => (R.coord (R.simple i) t : Rat) * R.root (R.simple t) k) -
        sumFin r (fun t => (if t = i then (1 : Rat) else 0) * R.root (R.simple t) k) := by
      rw [← sumFin_sub]; apply sumFin_congr; intro t; exact q_sub_mul _ _ _
    rw [h1, ← R.root_eq_coord (R.simple i) k]
    have h2 : sumFin r (fun t => (if t = i then (1 : Rat) else 0) * R.root (R.simple t) k) = R.root (R.simple i) k := by
      rw [sumFin_single _ i (fun t ht => by simp [ht])]; simp [Rat.one_mul]
    rw [h2, q_sub_self]
  have h0 := R.simple_lin_indep (fun t => (R.coord (R.simple i) t : Rat) - (if t = i then 1 else 0)) hlin j
  have heq := q_sub_eq_zero h0
  by_cases hji : j = i
  · subst hji; simp only [↓reduceIte] at heq ⊢
    exact Rat.intCast_inj.mp heq
  · simp only [hji, ↓reduceIte] at heq ⊢
    have heq' : ((R.coord (R.simple i) j : Int) : Rat) = ((0 : Int) : Rat) := heq
    exact Rat.intCast_inj.mp heq'

theorem isPos_simple {d m r : Nat} (R : RootSystem d m r) (i : Fin r) :
    isPos R (R.simple i) = true := by
  rw [isPos_iff]; intro j; rw [coord_simple]; split <;> omega

theorem isLeviRoot_simple {d m r : Nat} (R : RootSystem d m r) (J : Fin r → Bool)
    (i : Fin r) (hJ : J i = true) :
    isLeviRoot R J (R.simple i) = true := by
  rw [isLeviRoot_iff]; intro j hJj; rw [coord_simple]
  have hne : j ≠ i := fun h => by rw [h, hJ] at hJj; cases hJj
  simp [hne]

/-- Constructive root negation `α ↦ -α` on `Fin m`. -/
def rootNeg {d m r : Nat} (R : RootSystem d m r) (α : Fin m) : Fin m :=
  match findFin (fun β : Fin m => vecEq d (R.root β) (fun k => -(R.root α k))) with
  | some β => β
  | none => α

theorem root_rootNeg {d m r : Nat} (R : RootSystem d m r) (α : Fin m) :
    R.root (rootNeg R α) = fun k => -(R.root α k) := by
  simp only [rootNeg]
  cases hf : findFin (fun β : Fin m => vecEq d (R.root β) (fun k => -(R.root α k))) with
  | some β => exact (vecEq_iff _ _).mp (findFin_some hf)
  | none =>
    exfalso
    rcases R.neg_closed α with ⟨β, hβ⟩
    have hnone := findFin_none hf β
    have htrue := (vecEq_iff (R.root β) (fun k => -(R.root α k))).mpr (funext hβ)
    rw [htrue] at hnone; cases hnone

theorem rootNeg_invol {d m r : Nat} (R : RootSystem d m r) (α : Fin m) :
    rootNeg R (rootNeg R α) = α := by
  apply R.root_inj
  rw [root_rootNeg, root_rootNeg]
  funext k; exact Rat.neg_neg _

theorem coord_rootNeg {d m r : Nat} (R : RootSystem d m r) (α : Fin m) (i : Fin r) :
    R.coord (rootNeg R α) i = -(R.coord α i) := by
  have hlin : ∀ k : Fin d,
      sumFin r (fun t => ((R.coord (rootNeg R α) t : Rat) + (R.coord α t : Rat)) * R.root (R.simple t) k) = 0 := by
    intro k
    have h1 : sumFin r (fun t => ((R.coord (rootNeg R α) t : Rat) + (R.coord α t : Rat)) * R.root (R.simple t) k) =
        sumFin r (fun t => (R.coord (rootNeg R α) t : Rat) * R.root (R.simple t) k) +
        sumFin r (fun t => (R.coord α t : Rat) * R.root (R.simple t) k) := by
      rw [← sumFin_add]; apply sumFin_congr; intro t; exact Rat.add_mul _ _ _
    rw [h1, ← R.root_eq_coord (rootNeg R α) k, ← R.root_eq_coord α k, root_rootNeg]
    exact Rat.neg_add_cancel _
  have h0 := R.simple_lin_indep (fun t => (R.coord (rootNeg R α) t : Rat) + (R.coord α t : Rat)) hlin i
  have h0' : ((R.coord (rootNeg R α) i + R.coord α i : Int) : Rat) = ((0 : Int) : Rat) := by
    rw [Rat.intCast_add]; exact h0
  have hint := Rat.intCast_inj.mp h0'
  omega

theorem isPos_rootNeg {d m r : Nat} (R : RootSystem d m r) (α : Fin m) :
    isPos R (rootNeg R α) = !(isPos R α) := by
  cases hp : isPos R α
  · simp only [Bool.not_false]
    rw [isPos_iff]; intro i; rw [coord_rootNeg]
    have hneg := (isPos_false_iff R α).mp hp i; omega
  · simp only [Bool.not_true]
    rw [isPos_false_iff]; intro i; rw [coord_rootNeg]
    have hpos := (isPos_iff R α).mp hp i; omega

theorem isLeviRoot_rootNeg {d m r : Nat} (R : RootSystem d m r) (J : Fin r → Bool) (α : Fin m) :
    isLeviRoot R J (rootNeg R α) = isLeviRoot R J α := by
  cases hl : isLeviRoot R J α
  · cases hl2 : isLeviRoot R J (rootNeg R α)
    · rfl
    · exfalso
      have h1 := (isLeviRoot_iff R J (rootNeg R α)).mp hl2
      have h2 : isLeviRoot R J α = true := (isLeviRoot_iff R J α).mpr (fun i hJ => by
        have := h1 i hJ; rw [coord_rootNeg] at this; omega)
      rw [h2] at hl; cases hl
  · rw [isLeviRoot_iff]; intro i hJ; rw [coord_rootNeg]
    have := (isLeviRoot_iff R J α).mp hl i hJ; omega

/-- Constructive simple reflection action on root indices `Fin m`. -/
def rootRefl {d m r : Nat} (R : RootSystem d m r) (i : Fin r) (α : Fin m) : Fin m :=
  match findFin (fun β : Fin m => vecEq d (R.root β) (reflVec (R.root (R.simple i)) (R.root α))) with
  | some β => β
  | none => α

theorem root_rootRefl {d m r : Nat} (R : RootSystem d m r) (i : Fin r) (α : Fin m) :
    R.root (rootRefl R i α) = reflVec (R.root (R.simple i)) (R.root α) := by
  simp only [rootRefl]
  cases hf : findFin (fun β : Fin m => vecEq d (R.root β) (reflVec (R.root (R.simple i)) (R.root α))) with
  | some β => exact (vecEq_iff _ _).mp (findFin_some hf)
  | none =>
    exfalso
    rcases R.refl_closed i α with ⟨β, hβ⟩
    have hnone := findFin_none hf β
    have htrue := (vecEq_iff _ _).mpr hβ
    rw [htrue] at hnone; cases hnone

theorem rootRefl_invol {d m r : Nat} (R : RootSystem d m r) (i : Fin r) (α : Fin m) :
    rootRefl R i (rootRefl R i α) = α := by
  apply R.root_inj
  rw [root_rootRefl, root_rootRefl, reflVec_invol _ _ (R.root_ne_zero (R.simple i))]

theorem rootRefl_simple {d m r : Nat} (R : RootSystem d m r) (i : Fin r) :
    rootRefl R i (R.simple i) = rootNeg R (R.simple i) := by
  apply R.root_inj
  rw [root_rootRefl, root_rootNeg, reflVec_self _ (R.root_ne_zero (R.simple i))]

theorem coord_rootRefl_ne {d m r : Nat} (R : RootSystem d m r) (i j : Fin r) (α : Fin m)
    (hne : j ≠ i) :
    R.coord (rootRefl R i α) j = R.coord α j := by
  let c : Rat := (2 * dot (R.root α) (R.root (R.simple i))) / dot (R.root (R.simple i)) (R.root (R.simple i))
  have hlin : ∀ k : Fin d,
      sumFin r (fun t =>
        ((R.coord (rootRefl R i α) t : Rat) - ((R.coord α t : Rat) - if t = i then c else 0)) *
        R.root (R.simple t) k) = 0 := by
    intro k
    have h1 : sumFin r (fun t =>
        ((R.coord (rootRefl R i α) t : Rat) - ((R.coord α t : Rat) - if t = i then c else 0)) *
        R.root (R.simple t) k) =
        sumFin r (fun t => (R.coord (rootRefl R i α) t : Rat) * R.root (R.simple t) k) -
        (sumFin r (fun t => (R.coord α t : Rat) * R.root (R.simple t) k) -
         sumFin r (fun t => (if t = i then c else 0) * R.root (R.simple t) k)) := by
      rw [← sumFin_sub, ← sumFin_sub]
      apply sumFin_congr; intro t
      rw [q_sub_mul, q_sub_mul]
    rw [h1, ← R.root_eq_coord (rootRefl R i α) k, ← R.root_eq_coord α k]
    have h2 : sumFin r (fun t => (if t = i then c else 0) * R.root (R.simple t) k) = c * R.root (R.simple i) k := by
      rw [sumFin_single _ i (fun t ht => by simp [ht])]; simp
    rw [h2, root_rootRefl]
    simp only [reflVec]
    exact q_sub_self _
  have h0 := R.simple_lin_indep
    (fun t => (R.coord (rootRefl R i α) t : Rat) - ((R.coord α t : Rat) - if t = i then c else 0)) hlin j
  simp only [hne, ↓reduceIte, q_sub_zero] at h0
  exact Rat.intCast_inj.mp (q_sub_eq_zero h0)

/-- Fundamental geometric property: `s_i` sends every positive root `α ≠ α_i` to a positive root. -/
theorem isPos_rootRefl_other {d m r : Nat} (R : RootSystem d m r) (i : Fin r) (α : Fin m)
    (hpos : isPos R α = true) (hne : α ≠ R.simple i) :
    isPos R (rootRefl R i α) = true := by
  have hcoords := (isPos_iff R α).mp hpos
  -- There must exist j ≠ i with coord α j > 0
  have hj_ex : ∃ j : Fin r, j ≠ i ∧ 0 < R.coord α j := by
    cases hf : findFin (fun j : Fin r => decide (j ≠ i ∧ 0 < R.coord α j)) with
    | some j => exact ⟨j, of_decide_eq_true (findFin_some hf)⟩
    | none =>
      exfalso
      have hall0 : ∀ j : Fin r, j ≠ i → R.coord α j = 0 := by
        intro j hji
        have hnone := findFin_none hf j
        have hnn := hcoords j
        by_contra hnz
        have hgt : 0 < R.coord α j := by omega
        simp [hji, hgt] at hnone
      rcases R.reduced_simple α i hall0 with h1 | hm1
      · apply hne; apply R.root_inj; funext k
        rw [R.root_eq_coord α k, R.root_eq_coord (R.simple i) k]
        apply sumFin_congr; intro t
        by_cases ht : t = i
        · subst ht; rw [h1, coord_simple]; simp
        · rw [hall0 t ht, coord_simple]; simp [ht]
      · have hnn := hcoords i; omega
  rcases hj_ex with ⟨j, hji, hj_pos⟩
  have hcj : R.coord (rootRefl R i α) j = R.coord α j := coord_rootRefl_ne R i j α hji
  rcases R.coord_sign (rootRefl R i α) with hpos' | hneg'
  · exact (isPos_iff R _).mpr hpos'
  · exfalso; have := hneg' j; omega

/-- Action of a word `l : List (Fin r)` on root indices `Fin m`. -/
def actWord {d m r : Nat} (R : RootSystem d m r) : List (Fin r) → Fin m → Fin m
  | [], α => α
  | i :: l, α => rootRefl R i (actWord R l α)

theorem root_actWord {d m r : Nat} (R : RootSystem d m r) (l : List (Fin r)) (α : Fin m) :
    R.root (actWord R l α) = evalWord R l (R.root α) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [actWord, evalWord, root_rootRefl, ih]

theorem evalWord_append {d m r : Nat} (R : RootSystem d m r) (l1 l2 : List (Fin r)) (v : Fin d → Rat) :
    evalWord R (l1 ++ l2) v = evalWord R l1 (evalWord R l2 v) := by
  induction l1 with
  | nil => rfl
  | cons i l1 ih => simp only [List.cons_append, evalWord, ih]

theorem actWord_append {d m r : Nat} (R : RootSystem d m r) (l1 l2 : List (Fin r)) (α : Fin m) :
    actWord R (l1 ++ l2) α = actWord R l1 (actWord R l2 α) := by
  induction l1 with
  | nil => rfl
  | cons i l1 ih => simp only [List.cons_append, actWord, ih]

theorem evalWord_reverse_comp {d m r : Nat} (R : RootSystem d m r) (l : List (Fin r)) (v : Fin d → Rat) :
    evalWord R l (evalWord R l.reverse v) = v := by
  induction l generalizing v with
  | nil => rfl
  | cons i l ih =>
    simp only [List.reverse_cons, evalWord_append, evalWord]
    rw [ih, reflVec_invol _ _ (R.root_ne_zero (R.simple i))]

theorem evalWord_comp_reverse {d m r : Nat} (R : RootSystem d m r) (l : List (Fin r)) (v : Fin d → Rat) :
    evalWord R l.reverse (evalWord R l v) = v := by
  have h := evalWord_reverse_comp R l.reverse v
  rw [List.reverse_reverse] at h
  exact h

theorem actWord_reverse_comp {d m r : Nat} (R : RootSystem d m r) (l : List (Fin r)) (α : Fin m) :
    actWord R l (actWord R l.reverse α) = α := by
  apply R.root_inj
  rw [root_actWord, root_actWord, evalWord_reverse_comp]

theorem actWord_comp_reverse {d m r : Nat} (R : RootSystem d m r) (l : List (Fin r)) (α : Fin m) :
    actWord R l.reverse (actWord R l α) = α := by
  apply R.root_inj
  rw [root_actWord, root_actWord, evalWord_comp_reverse]

theorem evalWord_add {d m r : Nat} (R : RootSystem d m r) (l : List (Fin r)) (u v : Fin d → Rat) :
    evalWord R l (fun k => u k + v k) = fun k => evalWord R l u k + evalWord R l v k := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [evalWord, ih, reflVec_linear_add]

theorem evalWord_smul {d m r : Nat} (R : RootSystem d m r) (l : List (Fin r)) (c : Rat) (v : Fin d → Rat) :
    evalWord R l (fun k => c * v k) = fun k => c * evalWord R l v k := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [evalWord, ih, reflVec_linear_smul]

theorem evalWord_neg {d m r : Nat} (R : RootSystem d m r) (l : List (Fin r)) (v : Fin d → Rat) :
    evalWord R l (fun k => -(v k)) = fun k => -(evalWord R l v k) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [evalWord, ih, reflVec_neg]

theorem evalWord_sumFin {d m r n : Nat} (R : RootSystem d m r) (l : List (Fin r))
    (f : Fin n → (Fin d → Rat)) :
    evalWord R l (fun k => sumFin n (fun i => f i k)) =
    fun k => sumFin n (fun i => evalWord R l (f i) k) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [evalWord, ih, reflVec_sumFin]

theorem evalWord_dot {d m r : Nat} (R : RootSystem d m r) (l : List (Fin r)) (u v : Fin d → Rat) :
    dot (evalWord R l u) (evalWord R l v) = dot u v := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [evalWord, reflVec_dot _ _ _ (R.root_ne_zero (R.simple i)), ih]

theorem actWord_rootNeg {d m r : Nat} (R : RootSystem d m r) (l : List (Fin r)) (α : Fin m) :
    actWord R l (rootNeg R α) = rootNeg R (actWord R l α) := by
  apply R.root_inj
  rw [root_actWord, root_rootNeg, evalWord_neg, root_rootNeg, root_actWord]

/-- Conjugation of a reflection by an orthogonal Weyl element: `u ∘ s_α ∘ u⁻¹ = s_{u(α)}`. -/
theorem evalWord_conj_reflVec {d m r : Nat} (R : RootSystem d m r) (l : List (Fin r))
    (α v : Fin d → Rat) :
    evalWord R l (reflVec α (evalWord R l.reverse v)) = reflVec (evalWord R l α) v := by
  have hlin : evalWord R l (reflVec α (evalWord R l.reverse v)) =
      fun k => evalWord R l (evalWord R l.reverse v) k -
               ((2 * dot (evalWord R l.reverse v) α) / dot α α) * evalWord R l α k := by
    have hsub : reflVec α (evalWord R l.reverse v) =
        fun k => evalWord R l.reverse v k +
                 (-((2 * dot (evalWord R l.reverse v) α) / dot α α)) * α k := by
      funext k; simp only [reflVec, Rat.sub_eq_add_neg, Rat.neg_mul]
    rw [hsub, evalWord_add, evalWord_smul]
    funext k; dsimp only; rw [Rat.neg_mul, ← Rat.sub_eq_add_neg]
  rw [hlin, evalWord_reverse_comp]
  have hd1 : dot (evalWord R l.reverse v) α = dot v (evalWord R l α) := by
    rw [← evalWord_dot R l (evalWord R l.reverse v) α, evalWord_reverse_comp]
  have hd2 : dot α α = dot (evalWord R l α) (evalWord R l α) := (evalWord_dot R l α α).symm
  rw [hd1, hd2]; rfl

/-- Clean formula for `weylLength` in terms of `actWord`. -/
theorem weylLength_eq_count {d m r : Nat} (R : RootSystem d m r) (l : List (Fin r))
    (hw : InWeyl R (evalWord R l)) :
    weylLength R ⟨evalWord R l, hw⟩ =
    countFin m (fun α => isPos R α && !(isPos R (actWord R l α))) := by
  simp only [weylLength]
  apply countFin_congr; intro α
  congr 1
  have hsingle : countFin m (fun β => vecEq d (R.root β) (evalWord R l (R.root α)) && isPos R β) =
      if isPos R (actWord R l α) then 1 else 0 := by
    have h1 := countFin_single
      (fun β => vecEq d (R.root β) (evalWord R l (R.root α)) && isPos R β) (actWord R l α)
      (fun β hne => by
        have hneq : R.root β ≠ evalWord R l (R.root α) := by
          intro heq; apply hne; apply R.root_inj; rw [heq, root_actWord]
        have hf : vecEq d (R.root β) (evalWord R l (R.root α)) = false := by
          cases hv : vecEq d (R.root β) (evalWord R l (R.root α))
          · rfl
          · exact absurd ((vecEq_iff _ _).mp hv) hneq
        simp [hf])
    rw [h1]
    have ht : vecEq d (R.root (actWord R l α)) (evalWord R l (R.root α)) = true :=
      (vecEq_iff _ _).mpr (root_actWord R l α)
    simp [ht]
  rw [hsingle]
  cases isPos R (actWord R l α) <;> rfl

/-- Exact length step formula: `ℓ(w s_i) = ℓ(w) + 1` if `w(α_i) ∈ Φ⁺`, else `ℓ(w) = ℓ(w s_i) + 1`. -/
theorem weylLength_mul_simple_pos {d m r : Nat} (R : RootSystem d m r) (l : List (Fin r))
    (i : Fin r) (hpos : isPos R (actWord R l (R.simple i)) = true) :
    weylLength R ⟨evalWord R (l ++ [i]), ⟨l ++ [i], rfl⟩⟩ =
    weylLength R ⟨evalWord R l, ⟨l, rfl⟩⟩ + 1 := by
  rw [weylLength_eq_count R (l ++ [i]) ⟨l ++ [i], rfl⟩, weylLength_eq_count R l ⟨l, rfl⟩]
  let p : Fin m → Bool := fun α => isPos R α && !(isPos R (actWord R l α))
  let q : Fin m → Bool := fun α => isPos R α && !(isPos R (actWord R (l ++ [i]) α))
  -- Compare q with p ∘ rootRefl R i: they agree everywhere except at α_i!
  have hbij : countFin m (fun α => p (rootRefl R i α)) = countFin m p :=
    countFin_bij p (rootRefl R i) (rootRefl R i) (rootRefl_invol R i) (rootRefl_invol R i)
  have hq_eq : q = fun α => if α = R.simple i then true else p (rootRefl R i α) := by
    funext α
    by_cases hsi : α = R.simple i
    · subst hsi
      simp only [q, ↓reduceIte, isPos_simple, Bool.true_and, actWord_append, actWord,
                 rootRefl_simple, actWord_rootNeg, isPos_rootNeg, hpos, Bool.not_true, Bool.not_false]
    · simp only [hsi, ↓reduceIte]
      by_cases hnsi : α = rootNeg R (R.simple i)
      · subst hnsi
        have hpos_neg : isPos R (rootNeg R (R.simple i)) = false := by
          rw [isPos_rootNeg, isPos_simple]; rfl
        have hr_neg : rootRefl R i (rootNeg R (R.simple i)) = R.simple i := by
          rw [← rootRefl_simple, rootRefl_invol]
        simp only [q, p, hpos_neg, Bool.false_and, hr_neg, isPos_simple, hpos, Bool.not_true, Bool.and_false]
      · simp only [q, p, actWord_append, actWord]
        cases hp : isPos R α
        · have hp' : isPos R (rootRefl R i α) = false := by
            cases h2 : isPos R (rootRefl R i α)
            · rfl
            · exfalso
              have hne' : rootRefl R i α ≠ R.simple i := fun h3 => hnsi (by
                rw [← rootRefl_invol R i α, h3, rootRefl_simple])
              have h5 := isPos_rootRefl_other R i (rootRefl R i α) h2 hne'
              rw [rootRefl_invol] at h5; rw [h5] at hp; cases hp
          simp [hp']
        · have hp' := isPos_rootRefl_other R i α hp hsi
          simp [hp']
  have hpr : p (rootRefl R i (R.simple i)) = false := by
    simp only [p, rootRefl_simple, isPos_rootNeg, isPos_simple, Bool.not_true, Bool.false_and]
  have hupd := countFin_update (fun α => p (rootRefl R i α)) (R.simple i) true
  rw [← hq_eq, hpr, hbij] at hupd
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hupd
  exact hupd

theorem weylLength_mul_simple_neg {d m r : Nat} (R : RootSystem d m r) (l : List (Fin r))
    (i : Fin r) (hneg : isPos R (actWord R l (R.simple i)) = false) :
    weylLength R ⟨evalWord R l, ⟨l, rfl⟩⟩ =
    weylLength R ⟨evalWord R (l ++ [i]), ⟨l ++ [i], rfl⟩⟩ + 1 := by
  have hpos' : isPos R (actWord R (l ++ [i]) (R.simple i)) = true := by
    simp only [actWord_append, actWord, rootRefl_simple, actWord_rootNeg, isPos_rootNeg, hneg]
    rfl
  have hstep := weylLength_mul_simple_pos R (l ++ [i]) i hpos'
  have heq : evalWord R ((l ++ [i]) ++ [i]) = evalWord R l := by
    funext v
    simp only [evalWord_append, evalWord, reflVec_invol _ _ (R.root_ne_zero (R.simple i))]
  have hlen : weylLength R ⟨evalWord R ((l ++ [i]) ++ [i]), ⟨(l ++ [i]) ++ [i], rfl⟩⟩ =
              weylLength R ⟨evalWord R l, ⟨l, rfl⟩⟩ := by
    simp only [weylLength, heq]
  rw [hlen] at hstep
  exact hstep

/-- Exchange/Deletion condition: if a nonempty word `l` sends its last simple root to `Φ⁺`,
then `evalWord R l = evalWord R l'` for a strictly shorter word `l'`. -/
theorem exchange_shorten {d m r : Nat} (R : RootSystem d m r) :
    ∀ (l : List (Fin r)) (i : Fin r),
      isPos R (actWord R (l ++ [i]) (R.simple i)) = true →
      ∃ l' : List (Fin r), l'.length < (l ++ [i]).length ∧ evalWord R (l ++ [i]) = evalWord R l' := by
  intro l
  induction l with
  | nil =>
    intro i hpos
    simp only [List.nil_append, actWord, rootRefl_simple, isPos_rootNeg, isPos_simple] at hpos
    cases hpos
  | cons a rest ih =>
    intro i hpos
    -- Check whether actWord R (rest ++ [i]) (R.simple i) is positive or negative
    cases hmid : isPos R (actWord R (rest ++ [i]) (R.simple i))
    · -- Negative before `a`, positive after `a`: must be `rootNeg (simple a)`!
      have hroot : actWord R (rest ++ [i]) (R.simple i) = rootNeg R (R.simple a) := by
        have hpos_a : isPos R (rootRefl R a (actWord R (rest ++ [i]) (R.simple i))) = true := hpos
        by_contra hne
        have hne' : rootRefl R a (actWord R (rest ++ [i]) (R.simple i)) ≠ R.simple a := by
          intro h1; apply hne
          rw [← rootRefl_invol R a (actWord R (rest ++ [i]) (R.simple i)), h1, rootRefl_simple]
        have h2 := isPos_rootRefl_other R a _ hpos_a hne'
        rw [rootRefl_invol] at h2
        rw [h2] at hmid; cases hmid
      -- So `evalWord R rest (root (simple i)) = root (simple a)`!
      have hconj_root : evalWord R rest (R.root (R.simple i)) = R.root (R.simple a) := by
        have h1 := congrArg R.root hroot
        rw [root_actWord, evalWord_append] at h1
        simp only [evalWord] at h1
        rw [reflVec_self _ (R.root_ne_zero (R.simple i)), evalWord_neg, root_rootNeg] at h1
        funext k
        have hk := congrFun h1 k
        have := congrArg (fun x : Rat => -x) hk
        rw [Rat.neg_neg, Rat.neg_neg] at this
        exact this
      -- By orthogonal conjugation: `s_a ∘ evalWord rest = evalWord rest ∘ s_i`,
      -- so `evalWord (a :: rest ++ [i]) = evalWord rest`!
      refine ⟨rest, by simp; omega, ?_⟩
      funext v
      have hconj := evalWord_conj_reflVec R rest (R.root (R.simple i)) (evalWord R rest (reflVec (R.root (R.simple i)) v))
      rw [hconj_root, evalWord_comp_reverse, reflVec_invol _ _ (R.root_ne_zero (R.simple i))] at hconj
      simpa only [List.cons_append, evalWord, evalWord_append] using hconj.symm
    · -- Already positive before `a`: apply IH to `rest ++ [i]`!
      rcases ih i hmid with ⟨l', hlt, heq⟩
      refine ⟨a :: l', by simp at hlt ⊢; omega, ?_⟩
      funext v
      simp only [List.cons_append, evalWord]
      rw [heq]

/-- Faithfulness on `Φ⁺`: any Weyl element sending all positive roots to positive roots is `id`. -/
theorem evalWord_eq_id_of_all_pos {d m r : Nat} (R : RootSystem d m r) :
    ∀ (n : Nat) (l : List (Fin r)),
      l.length ≤ n →
      (∀ α : Fin m, isPos R α = true → isPos R (actWord R l α) = true) →
      evalWord R l = fun v => v := by
  intro n
  induction n with
  | zero =>
    intro l hlen _
    cases l with
    | nil => rfl
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro l hlen hall
    cases hrev : l.reverse with
    | nil =>
      have hnil : l = [] := List.reverse_eq_nil_iff.mp hrev
      rw [hnil]; rfl
    | cons i restRev =>
      have hl : l = restRev.reverse ++ [i] := by
        have := congrArg List.reverse hrev
        simp only [List.reverse_reverse, List.reverse_cons] at this
        exact this
      rw [hl] at hall hlen ⊢
      have hpos_i : isPos R (actWord R (restRev.reverse ++ [i]) (R.simple i)) = true :=
        hall (R.simple i) (isPos_simple R i)
      rcases exchange_shorten R restRev.reverse i hpos_i with ⟨l', hlt, heq⟩
      rw [heq]
      apply ih l' (by omega)
      intro α hα
      have h1 := hall α hα
      have hact : actWord R l' α = actWord R (restRev.reverse ++ [i]) α := by
        apply R.root_inj; rw [root_actWord, root_actWord, heq]
      rw [hact]; exact h1

/-! ## Section 3: Main General Theorem (`levi_coset_theorem`) -/

/-- `W^L` coincides with `SendsSimpleLeviPos`: `w(Φ_J⁺) ⊆ Φ⁺ ↔ ∀ i ∈ J, w(α_i) ∈ Φ⁺`. -/
theorem isLeviRep_iff_sendsSimple {d m r : Nat} (R : RootSystem d m r) (J : Fin r → Bool)
    (w : WeylElem R) :
    IsLeviRep R J w ↔ SendsSimpleLeviPos R J w := by
  constructor
  · intro h i hJ
    exact h (R.simple i) (isPos_simple R i) (isLeviRoot_simple R J i hJ)
  · intro h α hpos hlevi
    rcases w with ⟨f, l, rfl⟩
    refine ⟨actWord R l α, root_actWord R l α, ?_⟩
    -- Express `evalWord R l (R.root α)` in the simple root basis using linearity
    have hcoord_pos : ∀ i : Fin r, 0 ≤ R.coord α i := (isPos_iff R α).mp hpos
    have hcoord_levi : ∀ i : Fin r, J i = false → R.coord α i = 0 := (isLeviRoot_iff R J α).mp hlevi
    -- For each i with J i = true, actWord R l (R.simple i) is positive
    have hact_pos : ∀ i : Fin r, J i = true → ∀ t : Fin r, 0 ≤ R.coord (actWord R l (R.simple i)) t := by
      intro i hJ
      rcases h i hJ with ⟨β, hβ, hβpos⟩
      have hbeq : actWord R l (R.simple i) = β := by
        apply R.root_inj; rw [root_actWord, hβ]
      rw [hbeq]
      exact (isPos_iff R β).mp hβpos
    -- Expand `R.root (actWord R l α)` as linear combination of `R.root (R.simple t)`
    have hexp : ∀ k : Fin d,
        R.root (actWord R l α) k =
        sumFin r (fun t =>
          (sumFin r (fun i => (R.coord α i : Rat) * (R.coord (actWord R l (R.simple i)) t : Rat))) *
          R.root (R.simple t) k) := by
      intro k
      rw [root_actWord]
      have hα_vec : R.root α = fun k' => sumFin r (fun i => (R.coord α i : Rat) * R.root (R.simple i) k') :=
        funext (R.root_eq_coord α)
      rw [hα_vec, evalWord_sumFin]
      have hstep1 : sumFin r (fun i => evalWord R l (fun k' => (R.coord α i : Rat) * R.root (R.simple i) k') k) =
          sumFin r (fun i => sumFin r (fun t =>
            (R.coord α i : Rat) * (R.coord (actWord R l (R.simple i)) t : Rat) * R.root (R.simple t) k)) := by
        apply sumFin_congr; intro i
        rw [evalWord_smul, ← root_actWord]
        dsimp only
        rw [R.root_eq_coord (actWord R l (R.simple i)) k, ← sumFin_mul_left]
        apply sumFin_congr; intro t; rw [Rat.mul_assoc]
      dsimp only
      rw [hstep1, sumFin_swap]
      apply sumFin_congr; intro t
      rw [← sumFin_mul_right]
    -- By linear independence of simple roots, coord (actWord R l α) t = ∑ i, coord α i * coord (actWord R l (simple i)) t
    have hcoord_eq : ∀ t : Fin r,
        (R.coord (actWord R l α) t : Rat) =
        sumFin r (fun i => (R.coord α i : Rat) * (R.coord (actWord R l (R.simple i)) t : Rat)) := by
      intro t
      have hlin : ∀ k : Fin d,
          sumFin r (fun s =>
            ((R.coord (actWord R l α) s : Rat) -
             sumFin r (fun i => (R.coord α i : Rat) * (R.coord (actWord R l (R.simple i)) s : Rat))) *
            R.root (R.simple s) k) = 0 := by
        intro k
        have h1 : sumFin r (fun s =>
            ((R.coord (actWord R l α) s : Rat) -
             sumFin r (fun i => (R.coord α i : Rat) * (R.coord (actWord R l (R.simple i)) s : Rat))) *
            R.root (R.simple s) k) =
            sumFin r (fun s => (R.coord (actWord R l α) s : Rat) * R.root (R.simple s) k) -
            sumFin r (fun s =>
              sumFin r (fun i => (R.coord α i : Rat) * (R.coord (actWord R l (R.simple i)) s : Rat)) *
              R.root (R.simple s) k) := by
          rw [← sumFin_sub]; apply sumFin_congr; intro s; exact q_sub_mul _ _ _
        rw [h1, ← R.root_eq_coord (actWord R l α) k, ← hexp k, q_sub_self]
      exact q_sub_eq_zero (R.simple_lin_indep _ hlin t)
    -- Every term in the sum is ≥ 0, so coord (actWord R l α) t ≥ 0
    rw [isPos_iff]; intro t
    have hsum_nn : ∀ (n : Nat) (g : Fin n → Rat), (∀ i, (0 : Rat) ≤ g i) → (0 : Rat) ≤ sumFin n g := by
      intro n g hg
      induction n with
      | zero => exact Rat.le_refl
      | succ n ih =>
        simp only [sumFin]
        have h1 := ih (fun i => g i.castSucc) (fun i => hg i.castSucc)
        have h2 := hg (Fin.last n)
        have h3 : (0 : Rat) + 0 ≤ sumFin n (fun i => g i.castSucc) + g (Fin.last n) := by
          have ha : (0 : Rat) + 0 ≤ sumFin n (fun i => g i.castSucc) + 0 := (Rat.add_le_add_right).mpr h1
          have hb : sumFin n (fun i => g i.castSucc) + 0 ≤ sumFin n (fun i => g i.castSucc) + g (Fin.last n) :=
            (Rat.add_le_add_left).mpr h2
          exact Rat.le_trans ha hb
        rw [Rat.add_zero] at h3; exact h3
    have hq_nn : (0 : Rat) ≤ (R.coord (actWord R l α) t : Rat) := by
      rw [hcoord_eq t]
      apply hsum_nn
      intro i
      cases hJi : J i
      · rw [hcoord_levi i hJi]; simp
      · have h1 : (0 : Rat) ≤ (R.coord α i : Rat) := Rat.intCast_le_intCast.mpr (hcoord_pos i)
        have h2 : (0 : Rat) ≤ (R.coord (actWord R l (R.simple i)) t : Rat) :=
          Rat.intCast_le_intCast.mpr (hact_pos i hJi t)
        exact Rat.mul_nonneg h1 h2
    exact Rat.intCast_le_intCast.mp hq_nn

/-- Any element `v ∈ W_L` preserves the Levi root subsystem `Φ_J`. -/
theorem isLeviRoot_actWord_levi {d m r : Nat} (R : RootSystem d m r) (J : Fin r → Bool)
    (l : List (Fin r)) (hl : ∀ i ∈ l, J i = true) (α : Fin m) :
    isLeviRoot R J (actWord R l α) = isLeviRoot R J α := by
  induction l with
  | nil => rfl
  | cons i rest ih =>
    simp only [actWord]
    have hi : J i = true := hl i (List.Mem.head _)
    have hrest : ∀ j ∈ rest, J j = true := fun j hj => hl j (List.Mem.tail _ hj)
    have hstep : ∀ β : Fin m, isLeviRoot R J (rootRefl R i β) = isLeviRoot R J β := by
      intro β
      have hiff : ∀ k : Fin r, J k = false → R.coord (rootRefl R i β) k = R.coord β k := by
        intro k hJk
        have hne : k ≠ i := fun h => by rw [h, hi] at hJk; cases hJk
        exact coord_rootRefl_ne R i k β hne
      cases h1 : isLeviRoot R J β
      · cases h2 : isLeviRoot R J (rootRefl R i β)
        · rfl
        · exfalso
          have ht := (isLeviRoot_iff R J (rootRefl R i β)).mp h2
          have ht' : isLeviRoot R J β = true := (isLeviRoot_iff R J β).mpr (fun k hJk => by
            rw [← hiff k hJk]; exact ht k hJk)
          rw [ht'] at h1; cases h1
      · rw [isLeviRoot_iff]; intro k hJk
        rw [hiff k hJk]; exact (isLeviRoot_iff R J β).mp h1 k hJk
    rw [hstep, ih hrest]

/-- If `v ∈ W_L` sends a positive root `α` to a negative root, then `α ∈ Φ_J⁺`. -/
theorem levi_act_neg_imp_levi {d m r : Nat} (R : RootSystem d m r) (J : Fin r → Bool)
    (l : List (Fin r)) (hl : ∀ i ∈ l, J i = true) (α : Fin m)
    (hpos : isPos R α = true) (hneg : isPos R (actWord R l α) = false) :
    isLeviRoot R J α = true := by
  induction l generalizing α with
  | nil => simp only [actWord] at hneg; rw [hpos] at hneg; cases hneg
  | cons i rest ih =>
    have hi : J i = true := hl i (List.Mem.head _)
    have hrest : ∀ j ∈ rest, J j = true := fun j hj => hl j (List.Mem.tail _ hj)
    cases hmid : isPos R (actWord R rest α)
    · exact ih hrest α hpos hmid
    · -- `actWord R rest α` is positive, and `rootRefl R i` sends it to negative,
      -- so `actWord R rest α = R.simple i ∈ Φ_J`!
      have heq : actWord R rest α = R.simple i := by
        by_contra hne
        have h2 := isPos_rootRefl_other R i (actWord R rest α) hmid hne
        simp only [actWord] at hneg
        rw [h2] at hneg; cases hneg
      have hlevi : isLeviRoot R J (actWord R rest α) = true := by
        rw [heq]; exact isLeviRoot_simple R J i hi
      rw [isLeviRoot_actWord_levi R J rest hrest α] at hlevi
      exact hlevi

/-- If `v ∈ W_L` and `v ∈ W^L`, then `v = 1`. -/
theorem weylLevi_inter_rep_eq_one {d m r : Nat} (R : RootSystem d m r) (J : Fin r → Bool)
    (v : WeylElem R) (hv_rep : IsLeviRep R J v) (hv_levi : InWeylLevi R J v) :
    v = weylOne R := by
  rcases hv_levi with ⟨lv, hlv, hveq⟩
  apply Subtype.ext
  rw [hveq]
  apply evalWord_eq_id_of_all_pos R lv.length lv (Nat.le_refl _)
  intro α hpos
  cases hact : isPos R (actWord R lv α)
  · exfalso
    have hlevi := levi_act_neg_imp_levi R J lv hlv α hpos hact
    rcases hv_rep α hpos hlevi with ⟨β, hβ, hβpos⟩
    have hbeq : actWord R lv α = β := by
      apply R.root_inj; rw [root_actWord, ← hveq, hβ]
    rw [hbeq, hβpos] at hact; cases hact
  · rfl

/-- If `u ∈ W^L` and `v ∈ W_L`, then `ℓ(u · v) = ℓ(u) + ℓ(v)`. -/
theorem weylLength_levi_add {d m r : Nat} (R : RootSystem d m r) (J : Fin r → Bool) :
    ∀ (k : Nat) (u v : WeylElem R),
      weylLength R v ≤ k →
      IsLeviRep R J u → InWeylLevi R J v →
      ∀ (huv : InWeyl R (weylComp u.1 v.1)),
      weylLength R ⟨weylComp u.1 v.1, huv⟩ = weylLength R u + weylLength R v := by
  intro k
  induction k with
  | zero =>
    intro u v hlen hu hv huv
    have hv0 : weylLength R v = 0 := by omega
    rcases hv with ⟨lv, _, hveq⟩
    have hall : ∀ α : Fin m, isPos R α = true → isPos R (actWord R lv α) = true := by
      intro α hpos
      have hcnt : weylLength R ⟨evalWord R lv, ⟨lv, rfl⟩⟩ = 0 := by
        have : (⟨evalWord R lv, ⟨lv, rfl⟩⟩ : WeylElem R) = v := Subtype.ext hveq.symm
        rw [this]; exact hv0
      rw [weylLength_eq_count R lv ⟨lv, rfl⟩] at hcnt
      have hf := (countFin_eq_zero_iff _).mp hcnt α
      simp only [hpos, Bool.true_and, Bool.not_eq_false'] at hf
      exact hf
    have hid : v.1 = fun x => x := by
      rw [hveq]; exact evalWord_eq_id_of_all_pos R lv.length lv (Nat.le_refl _) hall
    have hcomp : (⟨weylComp u.1 v.1, huv⟩ : WeylElem R) = u := by
      apply Subtype.ext; funext x; simp only [weylComp, hid]
    rw [hcomp, hv0, Nat.add_zero]
  | succ k ih =>
    intro u v hlen hu hv huv
    cases hv0 : weylLength R v with
    | zero =>
      rw [← hv0]; exact ih u v (by omega) hu hv huv
    | succ m' =>
      -- Since `v ∈ W_L` and `ℓ(v) > 0`, `v ∉ W^L`, so `∃ i ∈ J, v(α_i) ∈ Φ⁻`!
      rcases hv with ⟨lv, hlv, hveq⟩
      have hi_ex : ∃ i : Fin r, J i = true ∧ isPos R (actWord R lv (R.simple i)) = false := by
        cases hf : findFin (fun i : Fin r => J i && !(isPos R (actWord R lv (R.simple i)))) with
        | some i =>
          have hs := findFin_some hf
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hs
          exact ⟨i, hs.1, hs.2⟩
        | none =>
          exfalso
          have hv_rep : IsLeviRep R J v := (isLeviRep_iff_sendsSimple R J v).mpr (fun i hJ => by
            have hnone := findFin_none hf i
            simp only [hJ, Bool.true_and, Bool.not_eq_false'] at hnone
            exact ⟨actWord R lv (R.simple i), by rw [hveq, root_actWord], hnone⟩)
          have hv1 := weylLevi_inter_rep_eq_one R J v hv_rep ⟨lv, hlv, hveq⟩
          have hlen1 : weylLength R (weylOne R) = 0 := by
            have h1 := weylLength_eq_count R [] ⟨[], rfl⟩
            change weylLength R (weylOne R) = _ at h1
            rw [h1, countFin_eq_zero_iff]; intro α
            simp only [actWord]
            cases isPos R α <;> rfl
          rw [hv1, hlen1] at hv0; cases hv0
      rcases hi_ex with ⟨i, hJi, hv_neg⟩
      -- Let `v' = v · s_i ∈ W_L`; then `ℓ(v) = ℓ(v') + 1`
      let v' : WeylElem R := ⟨evalWord R (lv ++ [i]), ⟨lv ++ [i], rfl⟩⟩
      have hv'_levi : InWeylLevi R J v' :=
        ⟨lv ++ [i], fun j hj => by
          rcases List.mem_append.mp hj with h1 | h2
          · exact hlv j h1
          · simp at h2; rw [h2]; exact hJi, rfl⟩
      have hlen_v : weylLength R v = weylLength R v' + 1 := by
        have hstep := weylLength_mul_simple_neg R lv i hv_neg
        have hv_eq : (⟨evalWord R lv, ⟨lv, rfl⟩⟩ : WeylElem R) = v := Subtype.ext hveq.symm
        rw [hv_eq] at hstep; exact hstep
      -- Also `(u · v)(α_i) ∈ Φ⁻` because `-v(α_i) ∈ Φ_J⁺` and `u ∈ W^L`!
      rcases u with ⟨fu, lu, rfl⟩
      have huv_neg : isPos R (actWord R (lu ++ lv) (R.simple i)) = false := by
        let β : Fin m := rootNeg R (actWord R lv (R.simple i))
        have hβ_pos : isPos R β = true := by
          simp only [β, isPos_rootNeg, hv_neg]; rfl
        have hβ_levi : isLeviRoot R J β = true := by
          simp only [β, isLeviRoot_rootNeg, isLeviRoot_actWord_levi R J lv hlv,
                     isLeviRoot_simple R J i hJi]
        rcases hu β hβ_pos hβ_levi with ⟨γ, hγ, hγpos⟩
        have hact_eq : actWord R (lu ++ lv) (R.simple i) = rootNeg R γ := by
          apply R.root_inj
          rw [root_actWord, evalWord_append, ← root_actWord, root_rootNeg, hγ]
          simp only [β, root_rootNeg]
          rw [evalWord_neg]
          funext k; exact (Rat.neg_neg _).symm
        rw [hact_eq, isPos_rootNeg, hγpos]; rfl
      have hstep_uv := weylLength_mul_simple_neg R (lu ++ lv) i huv_neg
      have hcomp_eq : (⟨weylComp (evalWord R lu) v.1, huv⟩ : WeylElem R) =
                      ⟨evalWord R (lu ++ lv), ⟨lu ++ lv, rfl⟩⟩ := by
        apply Subtype.ext; funext x; simp only [weylComp, hveq, evalWord_append]
      have hcomp_v'_eq : (⟨evalWord R ((lu ++ lv) ++ [i]), ⟨(lu ++ lv) ++ [i], rfl⟩⟩ : WeylElem R) =
                         ⟨weylComp (evalWord R lu) v'.1, ⟨lu ++ (lv ++ [i]), by
                           funext x; simp only [weylComp, v', evalWord_append]⟩⟩ := by
        apply Subtype.ext; funext x; simp only [weylComp, v', evalWord_append]
      have hih := ih ⟨evalWord R lu, ⟨lu, rfl⟩⟩ v' (by omega) hu hv'_levi
        ⟨lu ++ (lv ++ [i]), by funext x; simp only [weylComp, v', evalWord_append]⟩
      rw [hcomp_eq, hstep_uv, hcomp_v'_eq, hih]
      omega

/-- Existence of a Levi coset factorization `w = u · v` with `u ∈ W^L` and `v ∈ W_L`. -/
theorem levi_coset_exists {d m r : Nat} (R : RootSystem d m r) (J : Fin r → Bool) :
    ∀ (k : Nat) (w : WeylElem R),
      weylLength R w ≤ k →
      ∃ u v : WeylElem R,
        IsLeviRep R J u ∧ InWeylLevi R J v ∧
        w.1 = weylComp u.1 v.1 := by
  intro k
  induction k with
  | zero =>
    intro w hlen
    have hw0 : weylLength R w = 0 := by omega
    rcases w with ⟨f, l, rfl⟩
    have hu : IsLeviRep R J ⟨evalWord R l, ⟨l, rfl⟩⟩ :=
      (isLeviRep_iff_sendsSimple R J ⟨evalWord R l, ⟨l, rfl⟩⟩).mpr (fun i _ => by
        rw [weylLength_eq_count R l ⟨l, rfl⟩] at hw0
        have hf := (countFin_eq_zero_iff _).mp hw0 (R.simple i)
        simp only [isPos_simple, Bool.true_and, Bool.not_eq_false'] at hf
        exact ⟨actWord R l (R.simple i), root_actWord R l (R.simple i), hf⟩)
    exact ⟨⟨evalWord R l, ⟨l, rfl⟩⟩, weylOne R, hu, ⟨[], (fun _ h => by cases h), rfl⟩, rfl⟩
  | succ k ih =>
    intro w hlen
    rcases w with ⟨f, l, rfl⟩
    cases hf : findFin (fun i : Fin r => J i && !(isPos R (actWord R l (R.simple i)))) with
    | none =>
      have hu : IsLeviRep R J ⟨evalWord R l, ⟨l, rfl⟩⟩ :=
        (isLeviRep_iff_sendsSimple R J _).mpr (fun i hJ => by
          have hnone := findFin_none hf i
          simp only [hJ, Bool.true_and, Bool.not_eq_false'] at hnone
          exact ⟨actWord R l (R.simple i), root_actWord R l (R.simple i), hnone⟩)
      exact ⟨⟨evalWord R l, ⟨l, rfl⟩⟩, weylOne R, hu, ⟨[], (fun _ h => by cases h), rfl⟩, rfl⟩
    | some i =>
      have hs := findFin_some hf
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hs
      have hstep := weylLength_mul_simple_neg R l i hs.2
      have hlt : weylLength R ⟨evalWord R (l ++ [i]), ⟨l ++ [i], rfl⟩⟩ ≤ k := by omega
      rcases ih ⟨evalWord R (l ++ [i]), ⟨l ++ [i], rfl⟩⟩ hlt with ⟨u, v, hu, hv, heq⟩
      rcases hv with ⟨lv, hlv, hveq⟩
      let v' : WeylElem R := ⟨evalWord R (lv ++ [i]), ⟨lv ++ [i], rfl⟩⟩
      have hv'_levi : InWeylLevi R J v' :=
        ⟨lv ++ [i], fun j hj => by
          rcases List.mem_append.mp hj with h1 | h2
          · exact hlv j h1
          · simp at h2; rw [h2]; exact hs.1, rfl⟩
      refine ⟨u, v', hu, hv'_levi, ?_⟩
      funext x
      have hx := congrFun heq (reflVec (R.root (R.simple i)) x)
      simp only [evalWord_append, evalWord, reflVec_invol _ _ (R.root_ne_zero (R.simple i)),
                 weylComp, hveq] at hx
      simp only [weylComp, v', evalWord_append, evalWord]
      exact hx

/-- Uniqueness of the Levi coset factorization `w = u · v`. -/
theorem levi_coset_unique {d m r : Nat} (R : RootSystem d m r) (J : Fin r → Bool)
    (w u1 u2 v1 v2 : WeylElem R)
    (hu1 : IsLeviRep R J u1) (hv1 : InWeylLevi R J v1)
    (hu2 : IsLeviRep R J u2) (hv2 : InWeylLevi R J v2)
    (hw1 : w.1 = weylComp u1.1 v1.1) (hw2 : w.1 = weylComp u2.1 v2.1) :
    u1 = u2 ∧ v1 = v2 := by
  rcases hv1 with ⟨l1, hl1, hv1_eq⟩
  rcases hv2 with ⟨l2, hl2, hv2_eq⟩
  -- Let `v = v1 · v2⁻¹ ∈ W_L`; then `u2 = u1 · v`.
  let v : WeylElem R := ⟨evalWord R (l1 ++ l2.reverse), ⟨l1 ++ l2.reverse, rfl⟩⟩
  have hv_levi : InWeylLevi R J v :=
    ⟨l1 ++ l2.reverse, fun j hj => by
      rcases List.mem_append.mp hj with h1 | h2
      · exact hl1 j h1
      · exact hl2 j (List.mem_reverse.mp h2), rfl⟩
  have hu2_eq : u2.1 = weylComp u1.1 v.1 := by
    funext x
    have h1 := congrFun (hw2.symm.trans hw1) (evalWord R l2.reverse x)
    simp only [weylComp, hv1_eq, hv2_eq, evalWord_reverse_comp] at h1
    simp only [weylComp, v, evalWord_append]
    exact h1
  -- Show `v = 1` by showing `ℓ(v) = 0`, otherwise `∃ i ∈ J` with `(u1 · v)(α_i) ∈ Φ⁻`!
  have hv_one : v = weylOne R := by
    apply weylLevi_inter_rep_eq_one R J v _ hv_levi
    rw [isLeviRep_iff_sendsSimple]
    intro i hJi
    cases hpos : isPos R (actWord R (l1 ++ l2.reverse) (R.simple i))
    · exfalso
      -- Then `-v(α_i) ∈ Φ_J⁺`, so `u1(-v(α_i)) ∈ Φ⁺`, hence `u2(α_i) = (u1 · v)(α_i) ∈ Φ⁻`!
      let β : Fin m := rootNeg R (actWord R (l1 ++ l2.reverse) (R.simple i))
      have hβ_pos : isPos R β = true := by simp only [β, isPos_rootNeg, hpos]; rfl
      have hβ_levi : isLeviRoot R J β = true := by
        simp only [β, isLeviRoot_rootNeg]
        have hmem : ∀ j ∈ l1 ++ l2.reverse, J j = true := fun j hj => by
          rcases List.mem_append.mp hj with h1 | h2
          · exact hl1 j h1
          · exact hl2 j (List.mem_reverse.mp h2)
        rw [isLeviRoot_actWord_levi R J _ hmem, isLeviRoot_simple R J i hJi]
      rcases hu1 β hβ_pos hβ_levi with ⟨γ, hγ, hγpos⟩
      rcases hu2 (R.simple i) (isPos_simple R i) (isLeviRoot_simple R J i hJi) with ⟨δ, hδ, hδpos⟩
      rcases u1 with ⟨fu1, lu1, rfl⟩
      have hδ_neg : R.root δ = fun k => -(R.root γ k) := by
        rw [hδ, hu2_eq, hγ]
        simp only [weylComp, v, β, root_rootNeg, root_actWord]
        rw [evalWord_neg]
        funext k; exact (Rat.neg_neg _).symm
      have hδ_eq : δ = rootNeg R γ := by apply R.root_inj; rw [hδ_neg, root_rootNeg]
      rw [hδ_eq, isPos_rootNeg, hγpos] at hδpos; cases hδpos
    · exact ⟨actWord R (l1 ++ l2.reverse) (R.simple i), root_actWord R _ _, hpos⟩
  have hv_id : evalWord R (l1 ++ l2.reverse) = fun x => x := congrArg Subtype.val hv_one
  have hu_eq : u1 = u2 := by
    apply Subtype.ext; funext x
    have hx := congrFun hu2_eq x
    simp only [weylComp, v, hv_id] at hx
    exact hx.symm
  have hv_eq : v1 = v2 := by
    apply Subtype.ext; funext x
    have hx := congrFun hv_id (evalWord R l2 x)
    simp only [evalWord_append, evalWord_comp_reverse] at hx
    rw [hv1_eq, hv2_eq]; exact hx
  exact ⟨hu_eq, hv_eq⟩

/-- Complete general theorem (Clause 1 of `main`). -/
theorem general_levi_coset_theorem :
    ∀ (d m r : Nat) (R : RootSystem d m r) (J : Fin r → Bool),
      (∀ w : WeylElem R, IsLeviRep R J w ↔ SendsSimpleLeviPos R J w) ∧
      (∀ w : WeylElem R,
        (∃ u v : WeylElem R,
          IsLeviRep R J u ∧ InWeylLevi R J v ∧
          w.1 = weylComp u.1 v.1 ∧
          weylLength R w = weylLength R u + weylLength R v) ∧
        (∀ u1 u2 v1 v2 : WeylElem R,
          IsLeviRep R J u1 → InWeylLevi R J v1 →
          IsLeviRep R J u2 → InWeylLevi R J v2 →
          w.1 = weylComp u1.1 v1.1 → w.1 = weylComp u2.1 v2.1 →
          u1 = u2 ∧ v1 = v2)) := by
  intro d m r R J
  refine ⟨isLeviRep_iff_sendsSimple R J, fun w => ⟨?_, levi_coset_unique R J w⟩⟩
  rcases levi_coset_exists R J (weylLength R w) w (Nat.le_refl _) with ⟨u, v, hu, hv, heq⟩
  have huv : InWeyl R (weylComp u.1 v.1) := by rw [← heq]; exact w.2
  have hlen := weylLength_levi_add R J (weylLength R v) u v (Nat.le_refl _) hu hv huv
  have hweq : (⟨weylComp u.1 v.1, huv⟩ : WeylElem R) = w := Subtype.ext heq.symm
  rw [hweq] at hlen
  exact ⟨u, v, hu, hv, heq, hlen⟩


/-! ## Section 4: Concrete Witnesses (`A_2 / GL_3` and `B_2`) -/

def intSum : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => intSum n (fun i => f i.castSucc) + f (Fin.last n)

theorem intSum_cast {n : Nat} (f : Fin n → Int) :
    ((intSum n f : Int) : Rat) = sumFin n (fun i => (f i : Rat)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [intSum, sumFin, Rat.intCast_add, ih]

theorem dot_intCast {d : Nat} (u v : Fin d → Int) :
    dot (fun k => (u k : Rat)) (fun k => (v k : Rat)) = ((intSum d (fun k => u k * v k) : Int) : Rat) := by
  rw [intSum_cast]
  simp only [dot]
  apply sumFin_congr; intro k; exact (Rat.intCast_mul _ _).symm

theorem sumFin2 (f : Fin 2 → Rat) : sumFin 2 f = f 0 + f 1 := by
  simp only [sumFin, Rat.zero_add]; rfl

theorem sumFin3 (f : Fin 3 → Rat) : sumFin 3 f = f 0 + f 1 + f 2 := by
  simp only [sumFin, Rat.zero_add]; rfl

theorem rat_int_ne {a b : Int} (h : a ≠ b) : (a : Rat) ≠ (b : Rat) :=
  fun hq => h (Rat.intCast_inj.mp hq)

def rootA2Int : Fin 6 → Fin 3 → Int
  | ⟨0, _⟩ => fun k => match k with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => -1 | ⟨2, _⟩ => 0
  | ⟨1, _⟩ => fun k => match k with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => -1
  | ⟨2, _⟩ => fun k => match k with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => -1
  | ⟨3, _⟩ => fun k => match k with | ⟨0, _⟩ => -1 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 0
  | ⟨4, _⟩ => fun k => match k with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => -1 | ⟨2, _⟩ => 1
  | ⟨5, _⟩ => fun k => match k with | ⟨0, _⟩ => -1 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 1

def rootA2 (a : Fin 6) (k : Fin 3) : Rat := (rootA2Int a k : Rat)

def coordA2 : Fin 6 → Fin 2 → Int
  | ⟨0, _⟩ => fun i => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0
  | ⟨1, _⟩ => fun i => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => fun i => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 1
  | ⟨3, _⟩ => fun i => match i with | ⟨0, _⟩ => -1 | ⟨1, _⟩ => 0
  | ⟨4, _⟩ => fun i => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => -1
  | ⟨5, _⟩ => fun i => match i with | ⟨0, _⟩ => -1 | ⟨1, _⟩ => -1

def simpleA2 : Fin 2 → Fin 6
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1

def J_A2 : Fin 2 → Bool
  | ⟨0, _⟩ => true
  | ⟨1, _⟩ => false

theorem reflA2_0 (v : Fin 3 → Rat) :
    reflVec (rootA2 0) v = fun k => match k with | ⟨0, _⟩ => v 1 | ⟨1, _⟩ => v 0 | ⟨2, _⟩ => v 2 := by
  have hd_self : dot (rootA2 0) (rootA2 0) = ((2 : Int) : Rat) := by
    change dot (fun k => (rootA2Int 0 k : Rat)) (fun k => (rootA2Int 0 k : Rat)) = _
    rw [dot_intCast]; rfl
  have hd_v : dot v (rootA2 0) = v 0 - v 1 := by
    simp only [dot, sumFin3, rootA2, rootA2Int]
    change v 0 * 1 + v 1 * (-1) + v 2 * 0 = v 0 - v 1
    rw [Rat.mul_one, Rat.mul_neg, Rat.mul_one, Rat.mul_zero, Rat.add_zero, ← Rat.sub_eq_add_neg]
  have h2ne : ((2 : Int) : Rat) ≠ 0 := rat_int_ne (by decide)
  have hc : (2 * dot v (rootA2 0)) / dot (rootA2 0) (rootA2 0) = v 0 - v 1 := by
    rw [hd_self, hd_v]
    change (((2 : Int) : Rat) * (v 0 - v 1)) / ((2 : Int) : Rat) = v 0 - v 1
    rw [Rat.mul_comm ((2 : Int) : Rat), ← q_mul_div_assoc, Rat.div_def,
        Rat.mul_inv_cancel _ h2ne, Rat.mul_one]
  funext k
  change v k - ((2 * dot v (rootA2 0)) / dot (rootA2 0) (rootA2 0)) * rootA2 0 k = _
  rw [hc]
  match k with
  | ⟨0, _⟩ =>
    change v 0 - (v 0 - v 1) * 1 = v 1
    rw [Rat.mul_one, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg,
        ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
  | ⟨1, _⟩ =>
    change v 1 - (v 0 - v 1) * (-1) = v 0
    rw [Rat.mul_neg, Rat.mul_one, Rat.sub_eq_add_neg, Rat.neg_neg, Rat.add_comm, q_sub_add_cancel]
  | ⟨2, _⟩ =>
    change v 2 - (v 0 - v 1) * 0 = v 2
    rw [Rat.mul_zero, q_sub_zero]

theorem reflA2_1 (v : Fin 3 → Rat) :
    reflVec (rootA2 1) v = fun k => match k with | ⟨0, _⟩ => v 0 | ⟨1, _⟩ => v 2 | ⟨2, _⟩ => v 1 := by
  have hd_self : dot (rootA2 1) (rootA2 1) = ((2 : Int) : Rat) := by
    change dot (fun k => (rootA2Int 1 k : Rat)) (fun k => (rootA2Int 1 k : Rat)) = _
    rw [dot_intCast]; rfl
  have hd_v : dot v (rootA2 1) = v 1 - v 2 := by
    simp only [dot, sumFin3, rootA2, rootA2Int]
    change v 0 * 0 + v 1 * 1 + v 2 * (-1) = v 1 - v 2
    rw [Rat.mul_zero, Rat.zero_add, Rat.mul_one, Rat.mul_neg, Rat.mul_one, ← Rat.sub_eq_add_neg]
  have h2ne : ((2 : Int) : Rat) ≠ 0 := rat_int_ne (by decide)
  have hc : (2 * dot v (rootA2 1)) / dot (rootA2 1) (rootA2 1) = v 1 - v 2 := by
    rw [hd_self, hd_v]
    change (((2 : Int) : Rat) * (v 1 - v 2)) / ((2 : Int) : Rat) = v 1 - v 2
    rw [Rat.mul_comm ((2 : Int) : Rat), ← q_mul_div_assoc, Rat.div_def,
        Rat.mul_inv_cancel _ h2ne, Rat.mul_one]
  funext k
  change v k - ((2 * dot v (rootA2 1)) / dot (rootA2 1) (rootA2 1)) * rootA2 1 k = _
  rw [hc]
  match k with
  | ⟨0, _⟩ =>
    change v 0 - (v 1 - v 2) * 0 = v 0
    rw [Rat.mul_zero, q_sub_zero]
  | ⟨1, _⟩ =>
    change v 1 - (v 1 - v 2) * 1 = v 2
    rw [Rat.mul_one, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg,
        ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
  | ⟨2, _⟩ =>
    change v 2 - (v 1 - v 2) * (-1) = v 1
    rw [Rat.mul_neg, Rat.mul_one, Rat.sub_eq_add_neg, Rat.neg_neg, Rat.add_comm, q_sub_add_cancel]

def cartanA2 (i : Fin 2) (α : Fin 6) : Int :=
  intSum 3 (fun k => rootA2Int α k * rootA2Int (simpleA2 i) k)

def negA2Idx : Fin 6 → Fin 6
  | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 4 | ⟨2, _⟩ => 5 | ⟨3, _⟩ => 0 | ⟨4, _⟩ => 1 | ⟨5, _⟩ => 2

def reflA2Idx : Fin 2 → Fin 6 → Fin 6
  | ⟨0, _⟩, ⟨0, _⟩ => 3 | ⟨0, _⟩, ⟨1, _⟩ => 2 | ⟨0, _⟩, ⟨2, _⟩ => 1
  | ⟨0, _⟩, ⟨3, _⟩ => 0 | ⟨0, _⟩, ⟨4, _⟩ => 5 | ⟨0, _⟩, ⟨5, _⟩ => 4
  | ⟨1, _⟩, ⟨0, _⟩ => 2 | ⟨1, _⟩, ⟨1, _⟩ => 4 | ⟨1, _⟩, ⟨2, _⟩ => 0
  | ⟨1, _⟩, ⟨3, _⟩ => 5 | ⟨1, _⟩, ⟨4, _⟩ => 1 | ⟨1, _⟩, ⟨5, _⟩ => 3

def rootSystemA2 : RootSystem 3 6 2 where
  root := rootA2
  root_inj := by
    intro α β h
    have hdec : ∀ a b : Fin 6,
        (rootA2Int a 0 = rootA2Int b 0 ∧ rootA2Int a 1 = rootA2Int b 1 ∧ rootA2Int a 2 = rootA2Int b 2) →
        a = b := by decide
    exact hdec α β ⟨Rat.intCast_inj.mp (congrFun h 0),
                    Rat.intCast_inj.mp (congrFun h 1),
                    Rat.intCast_inj.mp (congrFun h 2)⟩
  root_ne_zero := by
    intro α
    change dot (fun k => (rootA2Int α k : Rat)) (fun k => (rootA2Int α k : Rat)) ≠ ((0 : Int) : Rat)
    rw [dot_intCast]
    exact rat_int_ne ((by decide : ∀ a : Fin 6, intSum 3 (fun k => rootA2Int a k * rootA2Int a k) ≠ 0) α)
  simple := simpleA2
  coord := coordA2
  root_eq_coord := by
    intro α k
    rw [sumFin2]
    change (rootA2Int α k : Rat) =
      (coordA2 α 0 : Rat) * (rootA2Int (simpleA2 0) k : Rat) +
      (coordA2 α 1 : Rat) * (rootA2Int (simpleA2 1) k : Rat)
    rw [← Rat.intCast_mul, ← Rat.intCast_mul, ← Rat.intCast_add]
    exact congrArg (fun z : Int => (z : Rat))
      ((by decide : ∀ (a : Fin 6) (t : Fin 3),
        rootA2Int a t = coordA2 a 0 * rootA2Int (simpleA2 0) t + coordA2 a 1 * rootA2Int (simpleA2 1) t) α k)
  simple_lin_indep := by
    intro c hc i
    have h0 := hc 0; have h2 := hc 2
    rw [sumFin2] at h0 h2
    change c 0 * 1 + c 1 * 0 = 0 at h0
    change c 0 * 0 + c 1 * (-1) = 0 at h2
    rw [Rat.mul_one, Rat.mul_zero, Rat.add_zero] at h0
    rw [Rat.mul_zero, Rat.zero_add, Rat.mul_neg, Rat.mul_one] at h2
    have h1 : c 1 = 0 := by have := congrArg (fun x : Rat => -x) h2; rw [Rat.neg_neg] at this; exact this
    match i with
    | ⟨0, _⟩ => exact h0
    | ⟨1, _⟩ => exact h1
  coord_sign := by
    intro α
    have hd : ∀ a : Fin 6, (∀ i : Fin 2, 0 ≤ coordA2 a i) ∨ (∀ i : Fin 2, coordA2 a i ≤ 0) := by decide
    exact hd α
  reduced_simple := by
    intro α i hall
    have hd : ∀ (a : Fin 6) (s : Fin 2),
        (∀ j : Fin 2, j ≠ s → coordA2 a j = 0) → coordA2 a s = 1 ∨ coordA2 a s = -1 := by decide
    exact hd α i hall
  neg_closed := by
    intro α
    refine ⟨negA2Idx α, fun k => ?_⟩
    change (rootA2Int (negA2Idx α) k : Rat) = -((rootA2Int α k : Rat))
    rw [← Rat.intCast_neg]
    exact congrArg (fun z : Int => (z : Rat))
      ((by decide : ∀ (a : Fin 6) (t : Fin 3), rootA2Int (negA2Idx a) t = -(rootA2Int a t)) α k)
  refl_closed := by
    intro i α
    refine ⟨reflA2Idx i α, funext fun k => ?_⟩
    match i with
    | ⟨0, _⟩ =>
      change (rootA2Int (reflA2Idx 0 α) k : Rat) = reflVec (rootA2 0) (rootA2 α) k
      rw [reflA2_0]
      match k with
      | ⟨0, _⟩ => exact congrArg (fun z : Int => (z : Rat)) ((by decide : ∀ a : Fin 6, rootA2Int (reflA2Idx 0 a) 0 = rootA2Int a 1) α)
      | ⟨1, _⟩ => exact congrArg (fun z : Int => (z : Rat)) ((by decide : ∀ a : Fin 6, rootA2Int (reflA2Idx 0 a) 1 = rootA2Int a 0) α)
      | ⟨2, _⟩ => exact congrArg (fun z : Int => (z : Rat)) ((by decide : ∀ a : Fin 6, rootA2Int (reflA2Idx 0 a) 2 = rootA2Int a 2) α)
    | ⟨1, _⟩ =>
      change (rootA2Int (reflA2Idx 1 α) k : Rat) = reflVec (rootA2 1) (rootA2 α) k
      rw [reflA2_1]
      match k with
      | ⟨0, _⟩ => exact congrArg (fun z : Int => (z : Rat)) ((by decide : ∀ a : Fin 6, rootA2Int (reflA2Idx 1 a) 0 = rootA2Int a 0) α)
      | ⟨1, _⟩ => exact congrArg (fun z : Int => (z : Rat)) ((by decide : ∀ a : Fin 6, rootA2Int (reflA2Idx 1 a) 1 = rootA2Int a 2) α)
      | ⟨2, _⟩ => exact congrArg (fun z : Int => (z : Rat)) ((by decide : ∀ a : Fin 6, rootA2Int (reflA2Idx 1 a) 2 = rootA2Int a 1) α)
  crystallographic := by
    intro i α
    refine ⟨cartanA2 i α, ?_⟩
    change ((2 : Int) : Rat) * dot (fun k => (rootA2Int α k : Rat)) (fun k => (rootA2Int (simpleA2 i) k : Rat)) =
           (cartanA2 i α : Rat) * dot (fun k => (rootA2Int (simpleA2 i) k : Rat)) (fun k => (rootA2Int (simpleA2 i) k : Rat))
    rw [dot_intCast, dot_intCast, ← Rat.intCast_mul, ← Rat.intCast_mul]
    exact congrArg (fun z : Int => (z : Rat))
      ((by decide : ∀ (s : Fin 2) (a : Fin 6),
        2 * intSum 3 (fun k => rootA2Int a k * rootA2Int (simpleA2 s) k) =
        cartanA2 s a * intSum 3 (fun k => rootA2Int (simpleA2 s) k * rootA2Int (simpleA2 s) k)) i α)

theorem permAct3_inWeyl_and_borel (σ : Equiv.Perm (Fin 3)) :
    ∃ h : InWeyl rootSystemA2 (permAct3 σ),
      (∀ M : Fin 3 → Fin 3 → Rat, IsLeviBorel3 M → IsUpperTri3 (conjPerm3 σ M)) ↔
      IsLeviRep rootSystemA2 J_A2 ⟨permAct3 σ, h⟩ := by
  have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by
    intro x; match x with
    | ⟨0,_⟩ => exact Or.inl rfl | ⟨1,_⟩ => exact Or.inr (Or.inl rfl) | ⟨2,_⟩ => exact Or.inr (Or.inr rfl)
  have hW : InWeyl rootSystemA2 (permAct3 σ) := by
    have h01 : σ.symm 0 ≠ σ.symm 1 := fun h => by have := σ.symm.injective h; cases this
    have h02 : σ.symm 0 ≠ σ.symm 2 := fun h => by have := σ.symm.injective h; cases this
    have h12 : σ.symm 1 ≠ σ.symm 2 := fun h => by have := σ.symm.injective h; cases this
    rcases hfin3 (σ.symm 0) with hs0 | hs0 | hs0 <;>
    rcases hfin3 (σ.symm 1) with hs1 | hs1 | hs1 <;>
    rcases hfin3 (σ.symm 2) with hs2 | hs2 | hs2
    · exact absurd (hs0.trans hs1.symm) h01
    · exact absurd (hs0.trans hs1.symm) h01
    · exact absurd (hs0.trans hs1.symm) h01
    · exact absurd (hs0.trans hs2.symm) h02
    · exact absurd (hs1.trans hs2.symm) h12
    · refine ⟨[], funext fun v => funext fun k => ?_⟩
      rcases hfin3 k with rfl | rfl | rfl <;> simp only [permAct3, evalWord, hs0, hs1, hs2]
    · exact absurd (hs0.trans hs2.symm) h02
    · refine ⟨[1], funext fun v => funext fun k => ?_⟩
      rcases hfin3 k with rfl | rfl | rfl <;> simp only [permAct3, evalWord, rootSystemA2, simpleA2, reflA2_1, hs0, hs1, hs2]
    · exact absurd (hs1.trans hs2.symm) h12
    · exact absurd (hs1.trans hs2.symm) h12
    · exact absurd (hs0.trans hs2.symm) h02
    · refine ⟨[0], funext fun v => funext fun k => ?_⟩
      rcases hfin3 k with rfl | rfl | rfl <;> simp only [permAct3, evalWord, rootSystemA2, simpleA2, reflA2_0, hs0, hs1, hs2]
    · exact absurd (hs0.trans hs1.symm) h01
    · exact absurd (hs0.trans hs1.symm) h01
    · exact absurd (hs0.trans hs1.symm) h01
    · refine ⟨[1, 0], funext fun v => funext fun k => ?_⟩
      rcases hfin3 k with rfl | rfl | rfl <;> simp only [permAct3, evalWord, rootSystemA2, simpleA2, reflA2_0, reflA2_1, hs0, hs1, hs2]
    · exact absurd (hs0.trans hs2.symm) h02
    · exact absurd (hs1.trans hs2.symm) h12
    · exact absurd (hs1.trans hs2.symm) h12
    · refine ⟨[0, 1], funext fun v => funext fun k => ?_⟩
      rcases hfin3 k with rfl | rfl | rfl <;> simp only [permAct3, evalWord, rootSystemA2, simpleA2, reflA2_0, reflA2_1, hs0, hs1, hs2]
    · exact absurd (hs0.trans hs2.symm) h02
    · refine ⟨[0, 1, 0], funext fun v => funext fun k => ?_⟩
      rcases hfin3 k with rfl | rfl | rfl <;> simp only [permAct3, evalWord, rootSystemA2, simpleA2, reflA2_0, reflA2_1, hs0, hs1, hs2]
    · exact absurd (hs1.trans hs2.symm) h12
    · exact absurd (hs0.trans hs2.symm) h02
    · exact absurd (hs0.trans hs1.symm) h01
    · exact absurd (hs0.trans hs1.symm) h01
    · exact absurd (hs0.trans hs1.symm) h01
  refine ⟨hW, ?_⟩
  rw [isLeviRep_iff_sendsSimple rootSystemA2 J_A2 ⟨permAct3 σ, hW⟩]
  have hmat_iff : (∀ M : Fin 3 → Fin 3 → Rat, IsLeviBorel3 M → IsUpperTri3 (conjPerm3 σ M)) ↔
      (σ 0).val < (σ 1).val := by
    constructor
    · intro hall
      let E01 : Fin 3 → Fin 3 → Rat := fun a b => if a = 0 ∧ b = 1 then 1 else 0
      have hE : IsLeviBorel3 E01 := by
        refine ⟨fun i j hij => ?_, by simp [E01], by simp [E01]⟩
        simp only [E01]
        have hne : ¬ (i = 0 ∧ j = 1) := fun ⟨hi, hj⟩ => by subst hi hj; omega
        simp [hne]
      have hup := hall E01 hE
      have hne01 : σ 0 ≠ σ 1 := fun h => by have := σ.injective h; cases this
      by_contra hnotlt
      have hgt : (σ 1).val < (σ 0).val := by
        have hval_ne : (σ 0).val ≠ (σ 1).val := fun h => hne01 (Fin.ext h)
        omega
      have h0 := hup (σ 0) (σ 1) hgt
      simp only [conjPerm3, Equiv.symm_apply_apply, E01, ↓reduceIte] at h0
      exact rat_int_ne (by decide : (1 : Int) ≠ 0) h0
    · intro hlt M ⟨hup, h02, h12⟩ i j hij
      simp only [conjPerm3]
      by_cases hlt' : (σ.symm j).val < (σ.symm i).val
      · exact hup (σ.symm i) (σ.symm j) hlt'
      · have hne : σ.symm i ≠ σ.symm j := fun h => by
          have := σ.symm.injective h; subst this; omega
        have hlt_ij : (σ.symm i).val < (σ.symm j).val := by
          have : (σ.symm i).val ≠ (σ.symm j).val := fun h => hne (Fin.ext h)
          omega
        rcases hfin3 (σ.symm i) with ha | ha | ha <;> rcases hfin3 (σ.symm j) with hb | hb | hb
        · rw [ha, hb] at hlt_ij; omega
        · exfalso
          have hi0 : i = σ 0 := by rw [← σ.apply_symm_apply i, ha]
          have hj1 : j = σ 1 := by rw [← σ.apply_symm_apply j, hb]
          rw [hi0, hj1] at hij; omega
        · rw [ha, hb]; exact h02
        · rw [ha, hb] at hlt_ij; omega
        · rw [ha, hb] at hlt_ij; omega
        · rw [ha, hb]; exact h12
        · rw [ha, hb] at hlt_ij; omega
        · rw [ha, hb] at hlt_ij; omega
        · rw [ha, hb] at hlt_ij; omega
  have hroot_iff : SendsSimpleLeviPos rootSystemA2 J_A2 ⟨permAct3 σ, hW⟩ ↔ (σ 0).val < (σ 1).val := by
    constructor
    · intro hs
      rcases hs 0 rfl with ⟨β, hβ, hβpos⟩
      have hb0 : rootA2Int β (σ 0) = 1 := Rat.intCast_inj.mp (by
        have h := congrFun hβ (σ 0); simp only [permAct3, Equiv.symm_apply_apply, rootA2] at h; exact h)
      have hb1 : rootA2Int β (σ 1) = -1 := Rat.intCast_inj.mp (by
        have h := congrFun hβ (σ 1); simp only [permAct3, Equiv.symm_apply_apply, rootA2] at h; exact h)
      have hdec : ∀ (b : Fin 6) (p q : Fin 3),
          isPos rootSystemA2 b = true → rootA2Int b p = 1 → rootA2Int b q = -1 → p.val < q.val := by decide
      exact hdec β (σ 0) (σ 1) hβpos hb0 hb1
    · intro hlt i hJi
      have hi0 : i = 0 := by match i with | ⟨0,_⟩ => rfl | ⟨1,_⟩ => cases hJi
      subst hi0
      let f : Fin 3 → Int := fun k => if k = σ 0 then 1 else if k = σ 1 then -1 else 0
      have hvec : ∀ k : Fin 3, permAct3 σ (rootA2 0) k = (f k : Rat) := by
        intro k; dsimp only [permAct3, rootA2, f]
        apply congrArg (fun z : Int => (z : Rat))
        by_cases hk0 : k = σ 0
        · subst hk0; simp [rootA2Int]
        · by_cases hk1 : k = σ 1
          · subst hk1; simp [hk0, rootA2Int]
          · have h0 : σ.symm k ≠ 0 := fun h => hk0 (by rw [← h, σ.apply_symm_apply])
            have h1 : σ.symm k ≠ 1 := fun h => hk1 (by rw [← h, σ.apply_symm_apply])
            have h2 : σ.symm k = 2 := by
              rcases hfin3 (σ.symm k) with hm | hm | hm
              · exact absurd hm h0
              · exact absurd hm h1
              · exact hm
            simp [hk0, hk1, h2, rootA2Int]
      have hex : ∀ p q : Fin 3, p.val < q.val →
          ∃ b : Fin 6, isPos rootSystemA2 b = true ∧
            ∀ k : Fin 3, rootA2Int b k = if k = p then 1 else if k = q then -1 else 0 := by decide
      rcases hex (σ 0) (σ 1) hlt with ⟨b, hbpos, hbeq⟩
      exact ⟨b, funext fun k => by change (rootA2Int b k : Rat) = permAct3 σ (rootA2 0) k; rw [hvec k]; exact congrArg (fun z : Int => (z : Rat)) (hbeq k), hbpos⟩
  exact hmat_iff.trans hroot_iff.symm

theorem witness_A2 :
    ∃ (R : RootSystem 3 6 2) (J : Fin 2 → Bool),
      (∀ σ : Equiv.Perm (Fin 3),
        ∃ h : InWeyl R (permAct3 σ),
          (∀ M : Fin 3 → Fin 3 → Rat, IsLeviBorel3 M → IsUpperTri3 (conjPerm3 σ M)) ↔
          IsLeviRep R J ⟨permAct3 σ, h⟩) ∧
      (∃ u1 u2 u3 : WeylElem R,
        IsLeviRep R J u1 ∧ IsLeviRep R J u2 ∧ IsLeviRep R J u3 ∧
        u1 ≠ u2 ∧ u1 ≠ u3 ∧ u2 ≠ u3) ∧
      (∃ v : WeylElem R, InWeylLevi R J v ∧ v ≠ weylOne R) := by
  refine ⟨rootSystemA2, J_A2, permAct3_inWeyl_and_borel, ?_, ?_⟩
  · let u1 : WeylElem rootSystemA2 := ⟨evalWord rootSystemA2 [], ⟨[], rfl⟩⟩
    let u2 : WeylElem rootSystemA2 := ⟨evalWord rootSystemA2 [1], ⟨[1], rfl⟩⟩
    let u3 : WeylElem rootSystemA2 := ⟨evalWord rootSystemA2 [0, 1], ⟨[0, 1], rfl⟩⟩
    have hu1 : IsLeviRep rootSystemA2 J_A2 u1 :=
      (isLeviRep_iff_sendsSimple rootSystemA2 J_A2 u1).mpr (fun i hJi => by
        match i with | ⟨0,_⟩ => exact ⟨0, rfl, by decide⟩ | ⟨1,_⟩ => cases hJi)
    have hu2 : IsLeviRep rootSystemA2 J_A2 u2 :=
      (isLeviRep_iff_sendsSimple rootSystemA2 J_A2 u2).mpr (fun i hJi => by
        match i with
        | ⟨0,_⟩ =>
          refine ⟨2, funext fun k => ?_, by decide⟩
          simp only [u2, evalWord, rootSystemA2, simpleA2, reflA2_1, rootA2]
          match k with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => rfl
        | ⟨1,_⟩ => cases hJi)
    have hu3 : IsLeviRep rootSystemA2 J_A2 u3 :=
      (isLeviRep_iff_sendsSimple rootSystemA2 J_A2 u3).mpr (fun i hJi => by
        match i with
        | ⟨0,_⟩ =>
          refine ⟨1, funext fun k => ?_, by decide⟩
          simp only [u3, evalWord, rootSystemA2, simpleA2, reflA2_0, reflA2_1, rootA2]
          match k with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => rfl
        | ⟨1,_⟩ => cases hJi)
    let tv : Fin 3 → Rat := fun k => match k with | ⟨0,_⟩ => ((1 : Int) : Rat) | ⟨1,_⟩ => ((2 : Int) : Rat) | ⟨2,_⟩ => ((3 : Int) : Rat)
    have h12 : u1 ≠ u2 := fun h => by
      have hval := congrFun (congrFun (congrArg Subtype.val h) tv) 2
      simp only [u1, u2, evalWord, rootSystemA2, simpleA2, reflA2_1, tv] at hval
      exact rat_int_ne (by decide : (3 : Int) ≠ 2) hval
    have h13 : u1 ≠ u3 := fun h => by
      have hval := congrFun (congrFun (congrArg Subtype.val h) tv) 0
      simp only [u1, u3, evalWord, rootSystemA2, simpleA2, reflA2_0, reflA2_1, tv] at hval
      exact rat_int_ne (by decide : (1 : Int) ≠ 3) hval
    have h23 : u2 ≠ u3 := fun h => by
      have hval := congrFun (congrFun (congrArg Subtype.val h) tv) 0
      simp only [u2, u3, evalWord, rootSystemA2, simpleA2, reflA2_0, reflA2_1, tv] at hval
      exact rat_int_ne (by decide : (1 : Int) ≠ 3) hval
    exact ⟨u1, u2, u3, hu1, hu2, hu3, h12, h13, h23⟩
  · let v : WeylElem rootSystemA2 := ⟨evalWord rootSystemA2 [0], ⟨[0], rfl⟩⟩
    have hv : InWeylLevi rootSystemA2 J_A2 v :=
      ⟨[0], fun i hi => by simp at hi; subst hi; rfl, rfl⟩
    let tv : Fin 3 → Rat := fun k => match k with | ⟨0,_⟩ => ((1 : Int) : Rat) | ⟨1,_⟩ => ((2 : Int) : Rat) | ⟨2,_⟩ => ((3 : Int) : Rat)
    have hvne : v ≠ weylOne rootSystemA2 := fun h => by
      have hval := congrFun (congrFun (congrArg Subtype.val h) tv) 0
      simp only [v, weylOne, evalWord, rootSystemA2, simpleA2, reflA2_0, tv] at hval
      exact rat_int_ne (by decide : (2 : Int) ≠ 1) hval
    exact ⟨v, hv, hvne⟩

/-! ### Type `B_2` (`d = 2, m = 8, r = 2`) non-simply-laced witness -/

def rootB2Int : Fin 8 → Fin 2 → Int
  | ⟨0, _⟩ => fun k => match k with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => -1
  | ⟨1, _⟩ => fun k => match k with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => fun k => match k with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0
  | ⟨3, _⟩ => fun k => match k with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 1
  | ⟨4, _⟩ => fun k => match k with | ⟨0, _⟩ => -1 | ⟨1, _⟩ => 1
  | ⟨5, _⟩ => fun k => match k with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => -1
  | ⟨6, _⟩ => fun k => match k with | ⟨0, _⟩ => -1 | ⟨1, _⟩ => 0
  | ⟨7, _⟩ => fun k => match k with | ⟨0, _⟩ => -1 | ⟨1, _⟩ => -1

def rootB2 (a : Fin 8) (k : Fin 2) : Rat := (rootB2Int a k : Rat)

def coordB2 : Fin 8 → Fin 2 → Int
  | ⟨0, _⟩ => fun i => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0
  | ⟨1, _⟩ => fun i => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => fun i => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 1
  | ⟨3, _⟩ => fun i => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2
  | ⟨4, _⟩ => fun i => match i with | ⟨0, _⟩ => -1 | ⟨1, _⟩ => 0
  | ⟨5, _⟩ => fun i => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => -1
  | ⟨6, _⟩ => fun i => match i with | ⟨0, _⟩ => -1 | ⟨1, _⟩ => -1
  | ⟨7, _⟩ => fun i => match i with | ⟨0, _⟩ => -1 | ⟨1, _⟩ => -2

def simpleB2 : Fin 2 → Fin 8
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1

def negB2Idx : Fin 8 → Fin 8
  | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 5 | ⟨2, _⟩ => 6 | ⟨3, _⟩ => 7
  | ⟨4, _⟩ => 0 | ⟨5, _⟩ => 1 | ⟨6, _⟩ => 2 | ⟨7, _⟩ => 3

def reflB2Idx : Fin 2 → Fin 8 → Fin 8
  | ⟨0, _⟩, ⟨0, _⟩ => 4 | ⟨0, _⟩, ⟨1, _⟩ => 2 | ⟨0, _⟩, ⟨2, _⟩ => 1 | ⟨0, _⟩, ⟨3, _⟩ => 3
  | ⟨0, _⟩, ⟨4, _⟩ => 0 | ⟨0, _⟩, ⟨5, _⟩ => 6 | ⟨0, _⟩, ⟨6, _⟩ => 5 | ⟨0, _⟩, ⟨7, _⟩ => 7
  | ⟨1, _⟩, ⟨0, _⟩ => 3 | ⟨1, _⟩, ⟨1, _⟩ => 5 | ⟨1, _⟩, ⟨2, _⟩ => 2 | ⟨1, _⟩, ⟨3, _⟩ => 0
  | ⟨1, _⟩, ⟨4, _⟩ => 7 | ⟨1, _⟩, ⟨5, _⟩ => 1 | ⟨1, _⟩, ⟨6, _⟩ => 6 | ⟨1, _⟩, ⟨7, _⟩ => 4

def cartanB2 : Fin 2 → Fin 8 → Int
  | ⟨0, _⟩, a => intSum 2 (fun k => rootB2Int a k * rootB2Int (simpleB2 0) k)
  | ⟨1, _⟩, a => 2 * intSum 2 (fun k => rootB2Int a k * rootB2Int (simpleB2 1) k)

theorem reflB2_0 (v : Fin 2 → Rat) :
    reflVec (rootB2 0) v = fun k => match k with | ⟨0, _⟩ => v 1 | ⟨1, _⟩ => v 0 := by
  have hd_self : dot (rootB2 0) (rootB2 0) = ((2 : Int) : Rat) := by
    change dot (fun k => (rootB2Int 0 k : Rat)) (fun k => (rootB2Int 0 k : Rat)) = _
    rw [dot_intCast]; rfl
  have hd_v : dot v (rootB2 0) = v 0 - v 1 := by
    simp only [dot, sumFin2, rootB2, rootB2Int]
    change v 0 * 1 + v 1 * (-1) = v 0 - v 1
    rw [Rat.mul_one, Rat.mul_neg, Rat.mul_one, ← Rat.sub_eq_add_neg]
  have h2ne : ((2 : Int) : Rat) ≠ 0 := rat_int_ne (by decide)
  have hc : (2 * dot v (rootB2 0)) / dot (rootB2 0) (rootB2 0) = v 0 - v 1 := by
    rw [hd_self, hd_v]
    change (((2 : Int) : Rat) * (v 0 - v 1)) / ((2 : Int) : Rat) = v 0 - v 1
    rw [Rat.mul_comm ((2 : Int) : Rat), ← q_mul_div_assoc, Rat.div_def,
        Rat.mul_inv_cancel _ h2ne, Rat.mul_one]
  funext k
  change v k - ((2 * dot v (rootB2 0)) / dot (rootB2 0) (rootB2 0)) * rootB2 0 k = _
  rw [hc]
  match k with
  | ⟨0, _⟩ =>
    change v 0 - (v 0 - v 1) * 1 = v 1
    rw [Rat.mul_one, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg,
        ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
  | ⟨1, _⟩ =>
    change v 1 - (v 0 - v 1) * (-1) = v 0
    rw [Rat.mul_neg, Rat.mul_one, Rat.sub_eq_add_neg, Rat.neg_neg, Rat.add_comm, q_sub_add_cancel]

theorem reflB2_1 (v : Fin 2 → Rat) :
    reflVec (rootB2 1) v = fun k => match k with | ⟨0, _⟩ => v 0 | ⟨1, _⟩ => -(v 1) := by
  have hd_self : dot (rootB2 1) (rootB2 1) = ((1 : Int) : Rat) := by
    change dot (fun k => (rootB2Int 1 k : Rat)) (fun k => (rootB2Int 1 k : Rat)) = _
    rw [dot_intCast]; rfl
  have hd_v : dot v (rootB2 1) = v 1 := by
    simp only [dot, sumFin2, rootB2, rootB2Int]
    change v 0 * 0 + v 1 * 1 = v 1
    rw [Rat.mul_zero, Rat.zero_add, Rat.mul_one]
  have h1inv : ((1 : Int) : Rat)⁻¹ = 1 := by
    have h1ne : ((1 : Int) : Rat) ≠ 0 := rat_int_ne (by decide)
    have h := Rat.mul_inv_cancel ((1 : Int) : Rat) h1ne
    change 1 * ((1 : Int) : Rat)⁻¹ = 1 at h
    rw [Rat.one_mul] at h; exact h
  have hc : (2 * dot v (rootB2 1)) / dot (rootB2 1) (rootB2 1) = 2 * v 1 := by
    rw [hd_self, hd_v, Rat.div_def, h1inv, Rat.mul_one]
  funext k
  change v k - ((2 * dot v (rootB2 1)) / dot (rootB2 1) (rootB2 1)) * rootB2 1 k = _
  rw [hc]
  match k with
  | ⟨0, _⟩ =>
    change v 0 - (2 * v 1) * 0 = v 0
    rw [Rat.mul_zero, q_sub_zero]
  | ⟨1, _⟩ =>
    change v 1 - (2 * v 1) * 1 = -(v 1)
    have h2 : (2 : Rat) * v 1 = v 1 + v 1 := by
      have ht : (2 : Rat) = 1 + 1 := by
        change ((1 + 1 : Int) : Rat) = ((1 : Int) : Rat) + ((1 : Int) : Rat)
        exact Rat.intCast_add 1 1
      rw [ht, Rat.add_mul, Rat.one_mul]
    rw [Rat.mul_one, h2, Rat.sub_eq_add_neg, Rat.neg_add, ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]

def rootSystemB2 : RootSystem 2 8 2 where
  root := rootB2
  root_inj := by
    intro α β h
    have hv : ∀ a b : Fin 8, (rootB2Int a 0 = rootB2Int b 0 ∧ rootB2Int a 1 = rootB2Int b 1) → a = b := by decide
    exact hv α β ⟨Rat.intCast_inj.mp (congrFun h 0), Rat.intCast_inj.mp (congrFun h 1)⟩
  root_ne_zero := by
    intro α
    change dot (fun k => (rootB2Int α k : Rat)) (fun k => (rootB2Int α k : Rat)) ≠ ((0 : Int) : Rat)
    rw [dot_intCast]
    exact rat_int_ne ((by decide : ∀ a : Fin 8, intSum 2 (fun k => rootB2Int a k * rootB2Int a k) ≠ 0) α)
  simple := simpleB2
  coord := coordB2
  root_eq_coord := by
    intro α k
    rw [sumFin2]
    change (rootB2Int α k : Rat) =
      (coordB2 α 0 : Rat) * (rootB2Int (simpleB2 0) k : Rat) +
      (coordB2 α 1 : Rat) * (rootB2Int (simpleB2 1) k : Rat)
    rw [← Rat.intCast_mul, ← Rat.intCast_mul, ← Rat.intCast_add]
    exact congrArg (fun z : Int => (z : Rat))
      ((by decide : ∀ (a : Fin 8) (t : Fin 2),
        rootB2Int a t = coordB2 a 0 * rootB2Int (simpleB2 0) t + coordB2 a 1 * rootB2Int (simpleB2 1) t) α k)
  simple_lin_indep := by
    intro c hc i
    have h0 := hc 0; have h1 := hc 1
    rw [sumFin2] at h0 h1
    change c 0 * 1 + c 1 * 0 = 0 at h0
    change c 0 * (-1) + c 1 * 1 = 0 at h1
    rw [Rat.mul_one, Rat.mul_zero, Rat.add_zero] at h0
    rw [h0, Rat.zero_mul, Rat.zero_add, Rat.mul_one] at h1
    match i with
    | ⟨0, _⟩ => exact h0
    | ⟨1, _⟩ => exact h1
  coord_sign := by
    intro α
    have hd : ∀ a : Fin 8, (∀ i : Fin 2, 0 ≤ coordB2 a i) ∨ (∀ i : Fin 2, coordB2 a i ≤ 0) := by decide
    exact hd α
  reduced_simple := by
    intro α i hall
    have hd : ∀ (a : Fin 8) (s : Fin 2),
        (∀ j : Fin 2, j ≠ s → coordB2 a j = 0) → coordB2 a s = 1 ∨ coordB2 a s = -1 := by decide
    exact hd α i hall
  neg_closed := by
    intro α
    refine ⟨negB2Idx α, fun k => ?_⟩
    change (rootB2Int (negB2Idx α) k : Rat) = -((rootB2Int α k : Rat))
    rw [← Rat.intCast_neg]
    exact congrArg (fun z : Int => (z : Rat))
      ((by decide : ∀ (a : Fin 8) (t : Fin 2), rootB2Int (negB2Idx a) t = -(rootB2Int a t)) α k)
  refl_closed := by
    intro i α
    refine ⟨reflB2Idx i α, funext fun k => ?_⟩
    match i with
    | ⟨0, _⟩ =>
      change (rootB2Int (reflB2Idx 0 α) k : Rat) = reflVec (rootB2 0) (rootB2 α) k
      rw [reflB2_0]
      match k with
      | ⟨0, _⟩ => exact congrArg (fun z : Int => (z : Rat)) ((by decide : ∀ a : Fin 8, rootB2Int (reflB2Idx 0 a) 0 = rootB2Int a 1) α)
      | ⟨1, _⟩ => exact congrArg (fun z : Int => (z : Rat)) ((by decide : ∀ a : Fin 8, rootB2Int (reflB2Idx 0 a) 1 = rootB2Int a 0) α)
    | ⟨1, _⟩ =>
      change (rootB2Int (reflB2Idx 1 α) k : Rat) = reflVec (rootB2 1) (rootB2 α) k
      rw [reflB2_1]
      match k with
      | ⟨0, _⟩ =>
        exact congrArg (fun z : Int => (z : Rat))
          ((by decide : ∀ a : Fin 8, rootB2Int (reflB2Idx 1 a) 0 = rootB2Int a 0) α)
      | ⟨1, _⟩ =>
        change (rootB2Int (reflB2Idx 1 α) 1 : Rat) = -((rootB2Int α 1 : Rat))
        rw [← Rat.intCast_neg]
        exact congrArg (fun z : Int => (z : Rat))
          ((by decide : ∀ a : Fin 8, rootB2Int (reflB2Idx 1 a) 1 = -(rootB2Int a 1)) α)
  crystallographic := by
    intro i α
    refine ⟨cartanB2 i α, ?_⟩
    change ((2 : Int) : Rat) * dot (fun k => (rootB2Int α k : Rat)) (fun k => (rootB2Int (simpleB2 i) k : Rat)) =
           (cartanB2 i α : Rat) * dot (fun k => (rootB2Int (simpleB2 i) k : Rat)) (fun k => (rootB2Int (simpleB2 i) k : Rat))
    rw [dot_intCast, dot_intCast, ← Rat.intCast_mul, ← Rat.intCast_mul]
    exact congrArg (fun z : Int => (z : Rat))
      ((by decide : ∀ (s : Fin 2) (a : Fin 8),
        2 * intSum 2 (fun k => rootB2Int a k * rootB2Int (simpleB2 s) k) =
        cartanB2 s a * intSum 2 (fun k => rootB2Int (simpleB2 s) k * rootB2Int (simpleB2 s) k)) i α)

theorem witness_B2 :
    ∃ (R : RootSystem 2 8 2) (J : Fin 2 → Bool),
      (∃ u1 u2 u3 u4 : WeylElem R,
        IsLeviRep R J u1 ∧ IsLeviRep R J u2 ∧ IsLeviRep R J u3 ∧ IsLeviRep R J u4 ∧
        u1 ≠ u2 ∧ u1 ≠ u3 ∧ u1 ≠ u4 ∧ u2 ≠ u3 ∧ u2 ≠ u4 ∧ u3 ≠ u4) ∧
      (∃ v : WeylElem R, InWeylLevi R J v ∧ v ≠ weylOne R) := by
  refine ⟨rootSystemB2, J_A2, ?_, ?_⟩
  · let u1 : WeylElem rootSystemB2 := ⟨evalWord rootSystemB2 [], ⟨[], rfl⟩⟩
    let u2 : WeylElem rootSystemB2 := ⟨evalWord rootSystemB2 [1], ⟨[1], rfl⟩⟩
    let u3 : WeylElem rootSystemB2 := ⟨evalWord rootSystemB2 [0, 1], ⟨[0, 1], rfl⟩⟩
    let u4 : WeylElem rootSystemB2 := ⟨evalWord rootSystemB2 [1, 0, 1], ⟨[1, 0, 1], rfl⟩⟩
    have hu1 : IsLeviRep rootSystemB2 J_A2 u1 :=
      (isLeviRep_iff_sendsSimple rootSystemB2 J_A2 u1).mpr (fun i hJi => by
        match i with | ⟨0,_⟩ => exact ⟨0, rfl, by decide⟩ | ⟨1,_⟩ => cases hJi)
    have hu2 : IsLeviRep rootSystemB2 J_A2 u2 :=
      (isLeviRep_iff_sendsSimple rootSystemB2 J_A2 u2).mpr (fun i hJi => by
        match i with
        | ⟨0,_⟩ =>
          refine ⟨3, funext fun k => ?_, by decide⟩
          simp only [u2, evalWord, rootSystemB2, simpleB2, reflB2_1, rootB2, rootB2Int]
          match k with
          | ⟨0,_⟩ => rfl
          | ⟨1,_⟩ => exact (Rat.neg_neg ((1 : Int) : Rat)).symm
        | ⟨1,_⟩ => cases hJi)
    have hu3 : IsLeviRep rootSystemB2 J_A2 u3 :=
      (isLeviRep_iff_sendsSimple rootSystemB2 J_A2 u3).mpr (fun i hJi => by
        match i with
        | ⟨0,_⟩ =>
          refine ⟨3, funext fun k => ?_, by decide⟩
          simp only [u3, evalWord, rootSystemB2, simpleB2, reflB2_0, reflB2_1, rootB2, rootB2Int]
          match k with
          | ⟨0,_⟩ => exact (Rat.neg_neg ((1 : Int) : Rat)).symm
          | ⟨1,_⟩ => rfl
        | ⟨1,_⟩ => cases hJi)
    have hu4 : IsLeviRep rootSystemB2 J_A2 u4 :=
      (isLeviRep_iff_sendsSimple rootSystemB2 J_A2 u4).mpr (fun i hJi => by
        match i with
        | ⟨0,_⟩ =>
          refine ⟨0, funext fun k => ?_, by decide⟩
          simp only [u4, evalWord, rootSystemB2, simpleB2, reflB2_0, reflB2_1, rootB2, rootB2Int]
          match k with
          | ⟨0,_⟩ => exact (Rat.neg_neg ((1 : Int) : Rat)).symm
          | ⟨1,_⟩ => rfl
        | ⟨1,_⟩ => cases hJi)
    let tv : Fin 2 → Rat := fun k => match k with | ⟨0,_⟩ => ((2 : Int) : Rat) | ⟨1,_⟩ => ((1 : Int) : Rat)
    have h12 : u1 ≠ u2 := fun h => by
      have hval := congrFun (congrFun (congrArg Subtype.val h) tv) 1
      simp only [u1, u2, evalWord, rootSystemB2, simpleB2, reflB2_1, tv] at hval
      rw [← Rat.intCast_neg] at hval
      exact rat_int_ne (by decide : (1 : Int) ≠ -1) hval
    have h13 : u1 ≠ u3 := fun h => by
      have hval := congrFun (congrFun (congrArg Subtype.val h) tv) 0
      simp only [u1, u3, evalWord, rootSystemB2, simpleB2, reflB2_0, reflB2_1, tv] at hval
      rw [← Rat.intCast_neg] at hval
      exact rat_int_ne (by decide : (2 : Int) ≠ -1) hval
    have h14 : u1 ≠ u4 := fun h => by
      have hval := congrFun (congrFun (congrArg Subtype.val h) tv) 0
      simp only [u1, u4, evalWord, rootSystemB2, simpleB2, reflB2_0, reflB2_1, tv] at hval
      rw [← Rat.intCast_neg] at hval
      exact rat_int_ne (by decide : (2 : Int) ≠ -1) hval
    have h23 : u2 ≠ u3 := fun h => by
      have hval := congrFun (congrFun (congrArg Subtype.val h) tv) 0
      simp only [u2, u3, evalWord, rootSystemB2, simpleB2, reflB2_0, reflB2_1, tv] at hval
      rw [← Rat.intCast_neg] at hval
      exact rat_int_ne (by decide : (2 : Int) ≠ -1) hval
    have h24 : u2 ≠ u4 := fun h => by
      have hval := congrFun (congrFun (congrArg Subtype.val h) tv) 0
      simp only [u2, u4, evalWord, rootSystemB2, simpleB2, reflB2_0, reflB2_1, tv] at hval
      rw [← Rat.intCast_neg] at hval
      exact rat_int_ne (by decide : (2 : Int) ≠ -1) hval
    have h34 : u3 ≠ u4 := fun h => by
      have hval := congrFun (congrFun (congrArg Subtype.val h) tv) 1
      simp only [u3, u4, evalWord, rootSystemB2, simpleB2, reflB2_0, reflB2_1, tv] at hval
      rw [← Rat.intCast_neg] at hval
      exact rat_int_ne (by decide : (2 : Int) ≠ -2) hval
    exact ⟨u1, u2, u3, u4, hu1, hu2, hu3, hu4, h12, h13, h14, h23, h24, h34⟩
  · let v : WeylElem rootSystemB2 := ⟨evalWord rootSystemB2 [0], ⟨[0], rfl⟩⟩
    have hv : InWeylLevi rootSystemB2 J_A2 v :=
      ⟨[0], fun i hi => by simp at hi; subst hi; rfl, rfl⟩
    let tv : Fin 2 → Rat := fun k => match k with | ⟨0,_⟩ => ((2 : Int) : Rat) | ⟨1,_⟩ => ((1 : Int) : Rat)
    have hvne : v ≠ weylOne rootSystemB2 := fun h => by
      have hval := congrFun (congrFun (congrArg Subtype.val h) tv) 0
      simp only [v, weylOne, evalWord, rootSystemB2, simpleB2, reflB2_0, tv] at hval
      exact rat_int_ne (by decide : (1 : Int) ≠ 2) hval
    exact ⟨v, hv, hvne⟩

end MO263763Proof

theorem OMA.solution : type_of% @OMA.S_mo_263763.main :=
  ⟨MO263763Proof.general_levi_coset_theorem,
   MO263763Proof.witness_A2,
   MO263763Proof.witness_B2⟩
