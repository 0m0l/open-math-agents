import OMAStatements.S_mo_373040
import Mathlib.Tactic

open OMA.S_mo_373040

namespace OMA.P_mo_373040

/-! ### Basic lemmas on koszulSign, finSum, maskSum, and masks -/

lemma koszulSign_zero : koszulSign 0 = 1 := rfl

lemma koszulSign_one : koszulSign 1 = -1 := rfl

lemma koszulSign_neg_one : koszulSign (-1) = -1 := rfl

lemma koszulSign_two_mul (n : Int) : koszulSign (2 * n) = 1 := by
  simp [koszulSign]

lemma koszulSign_add (a b : Int) : koszulSign (a + b) = koszulSign a * koszulSign b := by
  unfold koszulSign
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    simp [Int.add_emod, ha, hb]

lemma koszulSign_sub (a b : Int) : koszulSign (a - b) = koszulSign a * koszulSign b := by
  unfold koszulSign
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    simp [Int.sub_emod, ha, hb]

lemma koszulSign_mul_self (a : Int) : koszulSign a * koszulSign a = 1 := by
  unfold koszulSign
  split_ifs <;> ring

lemma koszulSign_eq_of_mod_eq {a b : Int} (h : a % 2 = b % 2) :
    koszulSign a = koszulSign b := by
  simp [koszulSign, h]

lemma koszulSign_mul (a b : Int) :
    koszulSign (a * b) = if a % 2 == 0 || b % 2 == 0 then 1 else -1 := by
  unfold koszulSign
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    simp [Int.mul_emod, ha, hb]

lemma finSum_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

lemma finSum_eq_zero {n : Nat} (f : Fin n → Int) (h : ∀ i, f i = 0) :
    finSum n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih _ (fun i => h i.castSucc), h (Fin.last n), add_zero]

lemma finSum_add {n : Nat} (f g : Fin n → Int) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    ring

lemma finSum_sub {n : Nat} (f g : Fin n → Int) :
    finSum n (fun i => f i - g i) = finSum n f - finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    ring

lemma finSum_smul {n : Nat} (c : Int) (f : Fin n → Int) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc)]
    ring

lemma finSum_mul_right {n : Nat} (c : Int) (f : Fin n → Int) :
    finSum n (fun i => f i * c) = finSum n f * c := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc)]
    ring

lemma finSum_comm {m n : Nat} (f : Fin m → Fin n → Int) :
    finSum m (fun i => finSum n (fun j => f i j)) =
      finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    symm
    exact finSum_eq_zero _ (fun _ => rfl)
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i j => f i.castSucc j)]
    rw [← finSum_add]

lemma finSum_ite_eq {n : Nat} (i₀ : Fin n) (g : Fin n → Int) :
    finSum n (fun i => if i == i₀ then g i else 0) = g i₀ := by
  induction n with
  | zero => exact Fin.elim0 i₀
  | succ n ih =>
    simp only [finSum]
    refine Fin.lastCases ?_ ?_ i₀
    · have h0 : finSum n (fun i : Fin n => if i.castSucc == Fin.last n then g i.castSucc else 0) = 0 := by
        apply finSum_eq_zero
        intro i
        have hne : i.castSucc ≠ Fin.last n := Fin.castSucc_ne_last i
        simp [hne]
      rw [h0, zero_add]
      simp
    · intro j
      have hlast : (if Fin.last n == j.castSucc then g (Fin.last n) else 0) = 0 := by
        have hne : Fin.last n ≠ j.castSucc := (Fin.castSucc_ne_last j).symm
        simp [hne]
      rw [hlast, add_zero]
      have hcast : ∀ i : Fin n,
          (if i.castSucc == j.castSucc then g i.castSucc else 0) =
            (if i == j then g i.castSucc else 0) := by
        intro i
        have : (i.castSucc == j.castSucc) = (i == j) := by
          simp [Fin.ext_iff]
        rw [this]
      rw [finSum_congr hcast]
      exact ih j (fun i => g i.castSucc)

lemma finSum_nonneg {n : Nat} (f : Fin n → Int) (hf : ∀ i, 0 ≤ f i) :
    0 ≤ finSum n f := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum]
    have h1 := ih (fun i => f i.castSucc) (fun i => hf i.castSucc)
    have h2 := hf (Fin.last n)
    omega

lemma finSum_pos_of_nonneg_of_pos {n : Nat} (f : Fin n → Int)
    (hnn : ∀ i, 0 ≤ f i) (i₀ : Fin n) (hpos : 0 < f i₀) :
    0 < finSum n f := by
  induction n with
  | zero => exact Fin.elim0 i₀
  | succ n ih =>
    simp only [finSum]
    refine Fin.lastCases ?_ ?_ i₀ hpos
    · intro hlast
      have h1 := finSum_nonneg (fun i : Fin n => f i.castSucc) (fun i => hnn i.castSucc)
      omega
    · intro j hj
      have h1 := ih (fun i => f i.castSucc) (fun i => hnn i.castSucc) j hj
      have h2 := hnn (Fin.last n)
      omega

lemma finSum_pair_cancel {n : Nat} (f : Fin n → Fin n → Int)
    (hdiag : ∀ i, f i i = 0) (hskew : ∀ i j, f i j + f j i = 0) :
    finSum n (fun i => finSum n (fun j => f i j)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    have h1 : finSum n (fun i : Fin n => finSum n (fun j : Fin n => f i.castSucc j.castSucc) +
        f i.castSucc (Fin.last n)) =
        finSum n (fun i : Fin n => finSum n (fun j : Fin n => f i.castSucc j.castSucc)) +
        finSum n (fun i : Fin n => f i.castSucc (Fin.last n)) := finSum_add _ _
    rw [h1]
    have hrec : finSum n (fun i : Fin n => finSum n (fun j : Fin n => f i.castSucc j.castSucc)) = 0 :=
      ih (fun i j => f i.castSucc j.castSucc) (fun i => hdiag i.castSucc) (fun i j => hskew i.castSucc j.castSucc)
    rw [hrec, zero_add, hdiag (Fin.last n), add_zero]
    rw [← finSum_add]
    exact finSum_eq_zero _ (fun i => hskew i.castSucc (Fin.last n))

lemma maskSnoc_castSucc {k : Nat} (s : Fin k → Bool) (b : Bool) (i : Fin k) :
    maskSnoc s b i.castSucc = s i := by
  simp [maskSnoc, i.isLt]

lemma maskSnoc_last {k : Nat} (s : Fin k → Bool) (b : Bool) :
    maskSnoc s b (Fin.last k) = b := by
  simp [maskSnoc]

lemma maskSnoc_eta {k : Nat} (s : Fin (k + 1) → Bool) :
    maskSnoc (fun i => s i.castSucc) (s (Fin.last k)) = s := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · exact maskSnoc_last _ _
  · intro j
    exact maskSnoc_castSucc _ _ j

lemma maskEq_iff {k : Nat} (s t : Fin k → Bool) :
    maskEq s t = true ↔ s = t := by
  induction k with
  | zero =>
    constructor
    · intro _; funext i; exact Fin.elim0 i
    · intro _; rfl
  | succ k ih =>
    simp only [maskEq, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨hlast, hcast⟩
      have hcast' : (fun i : Fin k => s i.castSucc) = (fun i : Fin k => t i.castSucc) :=
        (ih _ _).mp hcast
      funext i
      refine Fin.lastCases hlast ?_ i
      intro j
      exact congrFun hcast' j
    · intro h
      subst h
      exact ⟨rfl, (ih _ _).mpr rfl⟩

lemma maskEq_refl {k : Nat} (s : Fin k → Bool) : maskEq s s = true :=
  (maskEq_iff s s).mpr rfl

lemma maskEq_comm {k : Nat} (s t : Fin k → Bool) : maskEq s t = maskEq t s := by
  by_cases h : s = t
  · subst h; rfl
  · have h1 : maskEq s t = false := by
      cases hc : maskEq s t
      · rfl
      · exact False.elim (h ((maskEq_iff s t).mp hc))
    have h2 : maskEq t s = false := by
      cases hc : maskEq t s
      · rfl
      · exact False.elim (h ((maskEq_iff t s).mp hc).symm)
    rw [h1, h2]

lemma maskSum_congr {k : Nat} {f g : (Fin k → Bool) → Int} (h : ∀ s, f s = g s) :
    maskSum k f = maskSum k g := by
  induction k with
  | zero => exact h Fin.elim0
  | succ k ih =>
    simp only [maskSum]
    rw [ih (fun s => h (maskSnoc s false)), ih (fun s => h (maskSnoc s true))]

lemma maskSum_eq_zero {k : Nat} (f : (Fin k → Bool) → Int) (h : ∀ s, f s = 0) :
    maskSum k f = 0 := by
  induction k with
  | zero => exact h Fin.elim0
  | succ k ih =>
    simp only [maskSum]
    rw [ih _ (fun s => h (maskSnoc s false)), ih _ (fun s => h (maskSnoc s true)), add_zero]

lemma maskSum_add {k : Nat} (f g : (Fin k → Bool) → Int) :
    maskSum k (fun s => f s + g s) = maskSum k f + maskSum k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [maskSum]
    rw [ih (fun s => f (maskSnoc s false)) (fun s => g (maskSnoc s false)),
        ih (fun s => f (maskSnoc s true)) (fun s => g (maskSnoc s true))]
    ring

lemma maskSum_sub {k : Nat} (f g : (Fin k → Bool) → Int) :
    maskSum k (fun s => f s - g s) = maskSum k f - maskSum k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [maskSum]
    rw [ih (fun s => f (maskSnoc s false)) (fun s => g (maskSnoc s false)),
        ih (fun s => f (maskSnoc s true)) (fun s => g (maskSnoc s true))]
    ring

lemma maskSum_smul {k : Nat} (c : Int) (f : (Fin k → Bool) → Int) :
    maskSum k (fun s => c * f s) = c * maskSum k f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [maskSum]
    rw [ih (fun s => f (maskSnoc s false)), ih (fun s => f (maskSnoc s true))]
    ring

lemma maskSum_mul_right {k : Nat} (c : Int) (f : (Fin k → Bool) → Int) :
    maskSum k (fun s => f s * c) = maskSum k f * c := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [maskSum]
    rw [ih (fun s => f (maskSnoc s false)), ih (fun s => f (maskSnoc s true))]
    ring

lemma maskSum_comm {k l : Nat} (f : (Fin k → Bool) → (Fin l → Bool) → Int) :
    maskSum k (fun s => maskSum l (fun t => f s t)) =
      maskSum l (fun t => maskSum k (fun s => f s t)) := by
  induction k with
  | zero =>
    simp only [maskSum]
  | succ k ih =>
    simp only [maskSum]
    rw [ih (fun s t => f (maskSnoc s false) t), ih (fun s t => f (maskSnoc s true) t)]
    rw [← maskSum_add]

lemma maskSum_finSum_comm {k n : Nat} (f : (Fin k → Bool) → Fin n → Int) :
    maskSum k (fun s => finSum n (fun i => f s i)) =
      finSum n (fun i => maskSum k (fun s => f s i)) := by
  induction n with
  | zero =>
    simp only [finSum]
    exact maskSum_eq_zero _ (fun _ => rfl)
  | succ n ih =>
    simp only [finSum]
    rw [maskSum_add, ih (fun s i => f s i.castSucc)]

lemma maskSum_ite_eq {k : Nat} (s₀ : Fin k → Bool) (g : (Fin k → Bool) → Int) :
    maskSum k (fun s => if maskEq s₀ s then g s else 0) = g s₀ := by
  induction k with
  | zero =>
    simp only [maskSum, maskEq, ite_true]
    congr 1
    funext i
    exact Fin.elim0 i
  | succ k ih =>
    simp only [maskSum]
    have hF : ∀ s b,
        (if maskEq s₀ (maskSnoc s b) then g (maskSnoc s b) else 0) =
          if s₀ (Fin.last k) == b then
            if maskEq (fun i => s₀ i.castSucc) s then g (maskSnoc s b) else 0
          else 0 := by
      intro s b
      have hm : maskEq s₀ (maskSnoc s b) =
          ((s₀ (Fin.last k) == b) && maskEq (fun i => s₀ i.castSucc) s) := by
        simp only [maskEq, maskSnoc_last]
        congr 1
        apply congrArg (maskEq (fun i => s₀ i.castSucc))
        funext i
        exact maskSnoc_castSucc s b i
      rw [hm]
      cases (s₀ (Fin.last k) == b) <;> simp
    rw [maskSum_congr (fun s => hF s false), maskSum_congr (fun s => hF s true)]
    cases hb : s₀ (Fin.last k)
    · have htrue : maskSum k (fun s =>
          if false == true then
            if maskEq (fun i => s₀ i.castSucc) s then g (maskSnoc s true) else 0
          else 0) = 0 := maskSum_eq_zero _ (fun _ => rfl)
      rw [htrue, add_zero]
      have hfalse : maskSum k (fun s =>
          if false == false then
            if maskEq (fun i => s₀ i.castSucc) s then g (maskSnoc s false) else 0
          else 0) = maskSum k (fun s =>
            if maskEq (fun i => s₀ i.castSucc) s then g (maskSnoc s false) else 0) :=
        maskSum_congr (fun _ => rfl)
      rw [hfalse, ih (fun i => s₀ i.castSucc) (fun s => g (maskSnoc s false))]
      rw [← hb, maskSnoc_eta]
    · have hfalse : maskSum k (fun s =>
          if true == false then
            if maskEq (fun i => s₀ i.castSucc) s then g (maskSnoc s false) else 0
          else 0) = 0 := maskSum_eq_zero _ (fun _ => rfl)
      rw [hfalse, zero_add]
      have htrue : maskSum k (fun s =>
          if true == true then
            if maskEq (fun i => s₀ i.castSucc) s then g (maskSnoc s true) else 0
          else 0) = maskSum k (fun s =>
            if maskEq (fun i => s₀ i.castSucc) s then g (maskSnoc s true) else 0) :=
        maskSum_congr (fun _ => rfl)
      rw [htrue, ih (fun i => s₀ i.castSucc) (fun s => g (maskSnoc s true))]
      rw [← hb, maskSnoc_eta]

lemma maskSum_ite_eq_right {k : Nat} (s₀ : Fin k → Bool) (g : (Fin k → Bool) → Int) :
    maskSum k (fun s => if maskEq s s₀ then g s else 0) = g s₀ := by
  have h : ∀ s, (if maskEq s s₀ then g s else 0) = (if maskEq s₀ s then g s else 0) := by
    intro s; rw [maskEq_comm]
  rw [maskSum_congr h]
  exact maskSum_ite_eq s₀ g

def flipBit {k : Nat} (x : Fin k) (s : Fin k → Bool) : Fin k → Bool :=
  fun i => if i == x then !s i else s i

lemma maskSnoc_flipBit_castSucc {k : Nat} (x : Fin k) (s : Fin k → Bool) (b : Bool) :
    flipBit x.castSucc (maskSnoc s b) = maskSnoc (flipBit x s) b := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · have hne : Fin.last k ≠ x.castSucc := (Fin.castSucc_ne_last x).symm
    simp [flipBit, hne, maskSnoc_last]
  · intro j
    simp only [flipBit, maskSnoc_castSucc]
    have hbeq : (j.castSucc == x.castSucc) = (j == x) := by simp [Fin.ext_iff]
    rw [hbeq]

lemma maskSnoc_flipBit_last {k : Nat} (s : Fin k → Bool) (b : Bool) :
    flipBit (Fin.last k) (maskSnoc s b) = maskSnoc s (!b) := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp [flipBit, maskSnoc_last]
  · intro j
    have hne : j.castSucc ≠ Fin.last k := Fin.castSucc_ne_last j
    simp [flipBit, hne, maskSnoc_castSucc]

lemma maskSum_flipBit {k : Nat} (x : Fin k) (f : (Fin k → Bool) → Int) :
    maskSum k (fun s => f (flipBit x s)) = maskSum k f := by
  induction k with
  | zero => exact Fin.elim0 x
  | succ k ih =>
    refine Fin.lastCases ?_ ?_ x
    · simp only [maskSum]
      have h0 : (fun s => f (flipBit (Fin.last k) (maskSnoc s false))) = fun s => f (maskSnoc s true) :=
        funext fun s => by rw [maskSnoc_flipBit_last]; rfl
      have h1 : (fun s => f (flipBit (Fin.last k) (maskSnoc s true))) = fun s => f (maskSnoc s false) :=
        funext fun s => by rw [maskSnoc_flipBit_last]; rfl
      rw [h0, h1, add_comm]
    · intro x₀
      simp only [maskSum]
      have h0 : (fun s => f (flipBit x₀.castSucc (maskSnoc s false))) = fun s => f (maskSnoc (flipBit x₀ s) false) :=
        funext fun s => by rw [maskSnoc_flipBit_castSucc]
      have h1 : (fun s => f (flipBit x₀.castSucc (maskSnoc s true))) = fun s => f (maskSnoc (flipBit x₀ s) true) :=
        funext fun s => by rw [maskSnoc_flipBit_castSucc]
      rw [h0, h1, ih x₀ (fun s => f (maskSnoc s false)), ih x₀ (fun s => f (maskSnoc s true))]

lemma maskCard_int {k : Nat} (s : Fin k → Bool) :
    (maskCard s : Int) = finSum k (fun i => if s i then 1 else 0) := by
  unfold maskCard
  have hnn : 0 ≤ finSum k (fun i => if s i then 1 else 0) := by
    apply finSum_nonneg
    intro i; split_ifs <;> omega
  omega

lemma maskPos_int {k : Nat} (s : Fin k → Bool) (i : Fin k) :
    (maskPos s i : Int) = finSum k (fun j => if s j && decide (j.val < i.val) then 1 else 0) := by
  unfold maskPos
  have hnn : 0 ≤ finSum k (fun j => if s j && decide (j.val < i.val) then 1 else 0) := by
    apply finSum_nonneg
    intro j; split_ifs <;> omega
  omega

lemma maskInv_int {k : Nat} (s t : Fin k → Bool) :
    (maskInv s t : Int) = finSum k (fun i => finSum k (fun j =>
      if s i && t j && decide (j.val < i.val) then 1 else 0)) := by
  unfold maskInv
  have hnn : 0 ≤ finSum k (fun i => finSum k (fun j =>
      if s i && t j && decide (j.val < i.val) then 1 else 0)) := by
    apply finSum_nonneg
    intro i; apply finSum_nonneg
    intro j; split_ifs <;> omega
  omega

lemma maskCard_flipBit_false {k : Nat} (x : Fin k) (t : Fin k → Bool) (ht : t x = false) :
    (maskCard (flipBit x t) : Int) = (maskCard t : Int) + 1 := by
  rw [maskCard_int, maskCard_int]
  have hsplit : ∀ i : Fin k,
      (if flipBit x t i then (1 : Int) else 0) =
        (if t i then 1 else 0) + (if i == x then 1 else 0) := by
    intro i
    by_cases hix : i = x
    · subst hix; simp [flipBit, ht]
    · simp [flipBit, hix]
  rw [finSum_congr hsplit, finSum_add, finSum_ite_eq x (fun _ => (1 : Int))]

lemma maskCard_erase {k : Nat} (s : Fin k → Bool) (i : Fin k) (hi : s i = true) :
    (maskCard (maskErase s i) : Int) + 1 = (maskCard s : Int) := by
  rw [maskCard_int, maskCard_int]
  have hsplit : ∀ j : Fin k,
      (if s j then (1 : Int) else 0) =
        (if maskErase s i j then 1 else 0) + (if j == i then 1 else 0) := by
    intro j
    by_cases hji : j = i
    · subst hji; simp [maskErase, hi]
    · simp [maskErase, hji]
  rw [finSum_congr hsplit, finSum_add, finSum_ite_eq i (fun _ => (1 : Int))]

lemma maskErase_comm {k : Nat} (s : Fin k → Bool) (i j : Fin k) :
    maskErase (maskErase s i) j = maskErase (maskErase s j) i := by
  funext r
  simp only [maskErase]
  by_cases hri : r = i <;> by_cases hrj : r = j <;> simp [hri, hrj]

lemma maskPos_erase_lt {k : Nat} (s : Fin k → Bool) (i j : Fin k) (hji : j.val < i.val) :
    (maskPos (maskErase s i) j : Int) = (maskPos s j : Int) := by
  rw [maskPos_int, maskPos_int]
  apply finSum_congr
  intro r
  by_cases hri : r = i
  · rw [hri]
    have hlt : ¬ (i.val < j.val) := by omega
    simp [maskErase, hlt]
  · simp [maskErase, hri]

lemma maskPos_erase_gt {k : Nat} (s : Fin k → Bool) (i j : Fin k)
    (hi : s i = true) (hij : i.val < j.val) :
    (maskPos (maskErase s i) j : Int) + 1 = (maskPos s j : Int) := by
  rw [maskPos_int, maskPos_int]
  have hsplit : ∀ r : Fin k,
      (if s r && decide (r.val < j.val) then (1 : Int) else 0) =
        (if maskErase s i r && decide (r.val < j.val) then 1 else 0) +
          (if r == i then 1 else 0) := by
    intro r
    by_cases hri : r = i
    · subst hri; simp [maskErase, hi, hij]
    · simp [maskErase, hri]
  rw [finSum_congr hsplit, finSum_add, finSum_ite_eq i (fun _ => (1 : Int))]

lemma koszulSign_erase_swap {k : Nat} (s : Fin k → Bool) (i j : Fin k)
    (hi : s i = true) (hj : s j = true) (hne : i ≠ j) :
    koszulSign (maskPos s i : Int) * koszulSign (maskPos (maskErase s i) j : Int) +
      koszulSign (maskPos s j : Int) * koszulSign (maskPos (maskErase s j) i : Int) = 0 := by
  have hlt_or : i.val < j.val ∨ j.val < i.val := by
    have hne_val : i.val ≠ j.val := fun h => hne (Fin.ext h)
    omega
  rcases hlt_or with hij | hji
  · have h1 := maskPos_erase_lt s j i hij
    have h2 := maskPos_erase_gt s i j hi hij
    rw [← koszulSign_add, ← koszulSign_add, h1]
    have heq : (maskPos s i : Int) + (maskPos (maskErase s i) j : Int) + 1 =
        (maskPos s j : Int) + (maskPos s i : Int) := by omega
    have hadd := koszulSign_add ((maskPos s i : Int) + (maskPos (maskErase s i) j : Int)) 1
    rw [← heq, hadd, koszulSign_one]
    ring
  · have h1 := maskPos_erase_lt s i j hji
    have h2 := maskPos_erase_gt s j i hj hji
    rw [← koszulSign_add, ← koszulSign_add, h1]
    have heq : (maskPos s j : Int) + (maskPos (maskErase s j) i : Int) + 1 =
        (maskPos s i : Int) + (maskPos s j : Int) := by omega
    have hadd := koszulSign_add ((maskPos s j : Int) + (maskPos (maskErase s j) i : Int)) 1
    rw [← heq, hadd, koszulSign_one]
    ring

/-! ### Part I: Phillip Hall's theorem & Goresky-MacPherson Euler characteristic -/

def allFin : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => true
  | n + 1, p => p (Fin.last n) && allFin n (fun i => p i.castSucc)

lemma allFin_iff (n : Nat) (p : Fin n → Bool) :
    allFin n p = true ↔ ∀ i : Fin n, p i = true := by
  induction n with
  | zero =>
    constructor
    · intro _ i; exact Fin.elim0 i
    · intro _; rfl
  | succ n ih =>
    simp only [allFin, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hlast, hcast⟩ i
      refine Fin.lastCases hlast ?_ i
      intro j; exact hcast j
    · intro h
      exact ⟨h (Fin.last n), fun j => h j.castSucc⟩

lemma isOpenChain_allIn_eq_allFin (n : Nat) (p : Fin n → Bool) :
    isOpenChain.allIn n p = allFin n p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [isOpenChain.allIn, allFin]
    rw [ih (fun i => p i.castSucc)]

lemma isOpenChain_iff {m : Nat} (le : Fin m → Fin m → Bool) (a b : Fin m) (s : Fin m → Bool) :
    isOpenChain le a b s = true ↔
      (∀ x : Fin m, s x = true → strictLt le a x = true ∧ strictLt le x b = true) ∧
      (∀ x y : Fin m, s x = true → s y = true → le x y = true ∨ le y x = true) := by
  unfold isOpenChain
  simp_rw [isOpenChain_allIn_eq_allFin]
  simp only [Bool.and_eq_true, allFin_iff, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases h1 x with hfx | ⟨ha, hb⟩
      · simp [hx] at hfx
      · exact ⟨ha, hb⟩
    · intro x y hx hy
      rcases h2 x y with hxy | hyx
      · simp [hx, hy] at hxy
      · exact hyx
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · intro x
      by_cases hx : s x = true
      · right; exact h1 x hx
      · left; cases h : s x <;> simp_all
    · intro x y
      by_cases hx : s x = true <;> by_cases hy : s y = true
      · right; exact h2 x y hx hy
      · left; cases h : s y <;> simp_all
      · left; cases h : s x <;> simp_all
      · left; cases h : s x <;> simp_all

def isMaxIn {m : Nat} (le : Fin m → Fin m → Bool) (s : Fin m → Bool) (x : Fin m) : Bool :=
  s x && allFin m (fun y => !s y || le y x)

lemma isMaxIn_iff {m : Nat} (le : Fin m → Fin m → Bool) (s : Fin m → Bool) (x : Fin m) :
    isMaxIn le s x = true ↔ s x = true ∧ ∀ y : Fin m, s y = true → le y x = true := by
  unfold isMaxIn
  simp only [Bool.and_eq_true, allFin_iff, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨hx, hall⟩
    refine ⟨hx, fun y hy => ?_⟩
    rcases hall y with hfy | hle
    · simp [hy] at hfy
    · exact hle
  · rintro ⟨hx, hall⟩
    refine ⟨hx, fun y => ?_⟩
    by_cases hy : s y = true
    · right; exact hall y hy
    · left; cases h : s y <;> simp_all

lemma finPoset_chain_exists_max {m : Nat} (P : FinPoset m) (s : Fin m → Bool)
    (hchain : ∀ x y : Fin m, s x = true → s y = true → P.le x y = true ∨ P.le y x = true)
    (hne : ∃ i : Fin m, s i = true) :
    ∃ x : Fin m, isMaxIn P.le s x = true := by
  have hstep : ∀ k : Nat, k ≤ m → (∃ i : Fin m, i.val < k ∧ s i = true) →
      ∃ x : Fin m, x.val < k ∧ s x = true ∧ ∀ y : Fin m, y.val < k → s y = true → P.le y x = true := by
    intro k
    induction k with
    | zero =>
      intro _ ⟨i, hi, _⟩
      omega
    | succ k ih =>
      intro hk ⟨i, hi, hsi⟩
      by_cases hlast : s ⟨k, hk⟩ = true
      · by_cases hprev : ∃ j : Fin m, j.val < k ∧ s j = true
        · rcases ih (by omega) hprev with ⟨x₀, hx₀lt, hx₀s, hx₀max⟩
          rcases hchain x₀ ⟨k, hk⟩ hx₀s hlast with hle | hge
          · refine ⟨⟨k, hk⟩, Nat.lt_succ_self k, hlast, fun y hy hsy => ?_⟩
            by_cases hyk : y.val < k
            · exact P.le_trans y x₀ ⟨k, hk⟩ (hx₀max y hyk hsy) hle
            · have hy_eq : y = ⟨k, hk⟩ := Fin.ext (Nat.eq_of_le_of_lt_succ (Nat.not_lt.mp hyk) hy)
              rw [hy_eq]; exact P.le_refl _
          · refine ⟨x₀, Nat.lt_succ_of_lt hx₀lt, hx₀s, fun y hy hsy => ?_⟩
            by_cases hyk : y.val < k
            · exact hx₀max y hyk hsy
            · have hy_eq : y = ⟨k, hk⟩ := Fin.ext (Nat.eq_of_le_of_lt_succ (Nat.not_lt.mp hyk) hy)
              rw [hy_eq]; exact hge
        · refine ⟨⟨k, hk⟩, Nat.lt_succ_self k, hlast, fun y hy hsy => ?_⟩
          have hy_eq : y = ⟨k, hk⟩ := by
            apply Fin.ext
            by_contra hne_val
            exact hprev ⟨y, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hy) hne_val, hsy⟩
          rw [hy_eq]; exact P.le_refl _
      · have hprev : ∃ j : Fin m, j.val < k ∧ s j = true := by
          refine ⟨i, ?_, hsi⟩
          by_contra hge
          have hi_eq : i = ⟨k, hk⟩ := Fin.ext (Nat.eq_of_le_of_lt_succ (Nat.not_lt.mp hge) hi)
          rw [hi_eq] at hsi
          exact hlast hsi
        rcases ih (by omega) hprev with ⟨x₀, hx₀lt, hx₀s, hx₀max⟩
        refine ⟨x₀, Nat.lt_succ_of_lt hx₀lt, hx₀s, fun y hy hsy => ?_⟩
        have hyk : y.val < k := by
          by_contra hge
          have hy_eq : y = ⟨k, hk⟩ := Fin.ext (Nat.eq_of_le_of_lt_succ (Nat.not_lt.mp hge) hy)
          rw [hy_eq] at hsy
          exact hlast hsy
        exact hx₀max y hyk hsy
  rcases hne with ⟨i, hi⟩
  rcases hstep m (le_refl m) ⟨i, i.isLt, hi⟩ with ⟨x, _, hxs, hxmax⟩
  exact ⟨x, (isMaxIn_iff P.le s x).mpr ⟨hxs, fun y hy => hxmax y y.isLt hy⟩⟩

lemma isMaxIn_unique {m : Nat} (P : FinPoset m) (s : Fin m → Bool) {x y : Fin m}
    (hx : isMaxIn P.le s x = true) (hy : isMaxIn P.le s y = true) : x = y := by
  rw [isMaxIn_iff] at hx hy
  exact P.le_antisymm x y (hy.2 x hx.1) (hx.2 y hy.1)

lemma strictLt_irrefl {m : Nat} (le : Fin m → Fin m → Bool) (x : Fin m) :
    strictLt le x x = false := by
  simp [strictLt]

lemma strictLt_trans {m : Nat} (P : FinPoset m) {x y z : Fin m}
    (hxy : strictLt P.le x y = true) (hyz : strictLt P.le y z = true) :
    strictLt P.le x z = true := by
  simp only [strictLt, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at *
  refine ⟨P.le_trans x y z hxy.1 hyz.1, fun hxz => ?_⟩
  subst hxz
  exact hxy.2 (P.le_antisymm x y hxy.1 hyz.1)

lemma orderComplexChi_step {m : Nat} (P : FinPoset m) (a b x : Fin m)
    (hax : strictLt P.le a x = true) (hxb : strictLt P.le x b = true) :
    - orderComplexChi P.le a x =
      maskSum m (fun s =>
        if isOpenChain P.le a b s && isMaxIn P.le s x then
          koszulSign ((maskCard s : Int) + 1)
        else 0) := by
  rw [← maskSum_flipBit x]
  unfold orderComplexChi
  have hneg : ∀ c : Int, - c = (-1 : Int) * c := fun c => by ring
  rw [hneg, ← maskSum_smul (-1)]
  apply maskSum_congr
  intro t
  by_cases htx : t x = true
  · have h1 : isOpenChain P.le a x t = false := by
      cases h : isOpenChain P.le a x t
      · rfl
      · have := ((isOpenChain_iff P.le a x t).mp h).1 x htx
        simp [strictLt_irrefl] at this
    have h2 : isMaxIn P.le (flipBit x t) x = false := by
      cases h : isMaxIn P.le (flipBit x t) x
      · rfl
      · have := ((isMaxIn_iff P.le (flipBit x t) x).mp h).1
        simp [flipBit, htx] at this
    simp [h1, h2]
  · have htf : t x = false := by cases h : t x <;> simp_all
    have hiff : (isOpenChain P.le a b (flipBit x t) && isMaxIn P.le (flipBit x t) x) =
        isOpenChain P.le a x t := by
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, isOpenChain_iff, isMaxIn_iff]
      constructor
      · rintro ⟨⟨hopen, hch⟩, ⟨_, hmax⟩⟩
        refine ⟨fun y hy => ?_, fun y z hy hz => ?_⟩
        · have hyx : y ≠ x := fun heq => by rw [heq, htf] at hy; exact Bool.false_ne_true hy
          have hfy : flipBit x t y = true := by simp [flipBit, hyx, hy]
          have h1 := (hopen y hfy).1
          have hle := hmax y hfy
          exact ⟨h1, by simp [strictLt, hle, hyx]⟩
        · have hyx : y ≠ x := fun heq => by rw [heq, htf] at hy; exact Bool.false_ne_true hy
          have hzx : z ≠ x := fun heq => by rw [heq, htf] at hz; exact Bool.false_ne_true hz
          exact hch y z (by simp [flipBit, hyx, hy]) (by simp [flipBit, hzx, hz])
      · rintro ⟨hopen, hch⟩
        refine ⟨⟨fun y hy => ?_, fun y z hy hz => ?_⟩, ⟨by simp [flipBit, htf], fun y hy => ?_⟩⟩
        · by_cases hyx : y = x
          · rw [hyx]; exact ⟨hax, hxb⟩
          · have hty : t y = true := by simpa [flipBit, hyx] using hy
            have hyopen := hopen y hty
            exact ⟨hyopen.1, strictLt_trans P hyopen.2 hxb⟩
        · by_cases hyx : y = x
          · by_cases hzx : z = x
            · rw [hyx, hzx]; left; exact P.le_refl x
            · have htz : t z = true := by simpa [flipBit, hzx] using hz
              rw [hyx]; right
              exact ((Bool.and_eq_true _ _).mp (hopen z htz).2).1
          · by_cases hzx : z = x
            · have hty : t y = true := by simpa [flipBit, hyx] using hy
              rw [hzx]; left
              exact ((Bool.and_eq_true _ _).mp (hopen y hty).2).1
            · have hty : t y = true := by simpa [flipBit, hyx] using hy
              have htz : t z = true := by simpa [flipBit, hzx] using hz
              exact hch y z hty htz
        · by_cases hyx : y = x
          · rw [hyx]; exact P.le_refl x
          · have hty : t y = true := by simpa [flipBit, hyx] using hy
            exact ((Bool.and_eq_true _ _).mp (hopen y hty).2).1
    rw [hiff]
    by_cases hoc : isOpenChain P.le a x t = true
    · simp only [hoc, ite_true]
      have hlhs : (-1 : Int) * koszulSign ((maskCard t : Int) + 1) = koszulSign (maskCard t : Int) := by
        rw [koszulSign_add, koszulSign_one]; ring
      have hrhs : koszulSign ((maskCard (flipBit x t) : Int) + 1) = koszulSign (maskCard t : Int) := by
        rw [maskCard_flipBit_false x t htf]
        have h2 : (maskCard t : Int) + 1 + 1 = (maskCard t : Int) + 2 := by ring
        rw [h2, koszulSign_add]
        have hs2 : koszulSign 2 = 1 := rfl
        rw [hs2, mul_one]
      rw [hlhs, hrhs]
    · simp [hoc]

def hallChi {m : Nat} (le : Fin m → Fin m → Bool) (a b : Fin m) : Int :=
  if a == b then 1
  else if strictLt le a b then orderComplexChi le a b
  else 0

lemma hallChi_isMobius {m : Nat} (P : FinPoset m) : IsMobius P (hallChi P.le) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a; simp [hallChi]
  · intro a b hab
    have hab_ne : a ≠ b := by
      intro h; subst h; simp [strictLt] at hab
    have hle_ab : P.le a b = true := by
      simp only [strictLt, Bool.and_eq_true] at hab
      exact hab.1
    have hsplit : ∀ x : Fin m,
        (if P.le a x && P.le x b then hallChi P.le a x else 0) =
          (if x == a then 1 else 0) +
          (if x == b then orderComplexChi P.le a b else 0) +
          (if strictLt P.le a x && strictLt P.le x b then orderComplexChi P.le a x else 0) := by
      intro x
      by_cases hxa : x = a
      · subst hxa
        have h1 : (P.le x x && P.le x b) = true := by simp [P.le_refl, hle_ab]
        have hx_irr : strictLt P.le x x = false := strictLt_irrefl P.le x
        have h2 : (strictLt P.le x x && strictLt P.le x b) = false := by simp [hx_irr]
        simp [h1, h2, hx_irr, hallChi, hab_ne]
      · by_cases hxb : x = b
        · subst hxb
          have h1 : (P.le a x && P.le x x) = true := by simp [P.le_refl, hle_ab]
          have hx_irr : strictLt P.le x x = false := strictLt_irrefl P.le x
          have h2 : (strictLt P.le a x && strictLt P.le x x) = false := by simp [hx_irr]
          simp [h1, h2, hx_irr, hallChi, hab, hab_ne, hab_ne.symm]
        · have hax_eq : strictLt P.le a x = P.le a x := by
            simp [strictLt, Ne.symm hxa]
          have hxb_eq : strictLt P.le x b = P.le x b := by
            simp [strictLt, hxb]
          by_cases haxb : (P.le a x && P.le x b) = true
          · have hst : (strictLt P.le a x && strictLt P.le x b) = true := by
              rw [hax_eq, hxb_eq]; exact haxb
            rcases Bool.and_eq_true _ _ |>.mp hst with ⟨hst1, hst2⟩
            simp [haxb, hst, hst1, hst2, hxa, hxb, hallChi, Ne.symm hxa]
          · have haxbf : (P.le a x && P.le x b) = false := by
              cases h : P.le a x && P.le x b
              · rfl
              · exact False.elim (haxb h)
            have hst : (strictLt P.le a x && strictLt P.le x b) = false := by
              rw [hax_eq, hxb_eq]; exact haxbf
            simp [haxbf, hst, hxa, hxb]
    rw [finSum_congr hsplit, finSum_add, finSum_add, finSum_ite_eq a, finSum_ite_eq b]
    let F : (Fin m → Bool) → Fin m → Int := fun s x =>
      if isOpenChain P.le a b s then
        if strictLt P.le a x && strictLt P.le x b && isMaxIn P.le s x then
          koszulSign ((maskCard s : Int) + 1)
        else 0
      else 0
    have hterm : ∀ x : Fin m,
        (if strictLt P.le a x && strictLt P.le x b then orderComplexChi P.le a x else 0) =
          (-1 : Int) * maskSum m (fun s => F s x) := by
      intro x
      by_cases hst : (strictLt P.le a x && strictLt P.le x b) = true
      · rcases Bool.and_eq_true _ _ |>.mp hst with ⟨hax, hxb⟩
        have hs := orderComplexChi_step P a b x hax hxb
        have hF : maskSum m (fun s => F s x) =
            maskSum m (fun s =>
              if isOpenChain P.le a b s && isMaxIn P.le s x then
                koszulSign ((maskCard s : Int) + 1)
              else 0) := by
          apply maskSum_congr
          intro s
          simp only [F, hst, Bool.true_and]
          cases isOpenChain P.le a b s <;> cases isMaxIn P.le s x <;> rfl
        rw [hF, ← hs]
        simp [hst]
      · have hstf : (strictLt P.le a x && strictLt P.le x b) = false := by
          cases h : strictLt P.le a x && strictLt P.le x b <;> simp_all
        have hF : maskSum m (fun s => F s x) = 0 := by
          apply maskSum_eq_zero
          intro s
          have h0 : (strictLt P.le a x && strictLt P.le x b && isMaxIn P.le s x) = false := by
            rw [hstf]; rfl
          dsimp only [F]; rw [h0]; simp
        simp [hstf, hF]
    rw [finSum_congr hterm, finSum_smul (-1), ← maskSum_finSum_comm]
    have hcollapse : maskSum m (fun s => finSum m (fun x => F s x)) =
        orderComplexChi P.le a b + 1 := by
      have hemp : (if maskEq (fun _ : Fin m => false) (fun _ : Fin m => false) then (1 : Int) else 0) = 1 := by
        simp [maskEq_refl]
      have heq1 : (1 : Int) = maskSum m (fun s : Fin m → Bool => if maskEq (fun _ => false) s then (1 : Int) else 0) := by
        symm; exact maskSum_ite_eq (fun _ => false) (fun _ => 1)
      rw [heq1]
      unfold orderComplexChi
      rw [← maskSum_add]
      apply maskSum_congr
      intro s
      by_cases hoc : isOpenChain P.le a b s = true
      · by_cases hne : ∃ i : Fin m, s i = true
        · have hne_emp : maskEq (fun _ : Fin m => false) s = false := by
            cases hm : maskEq (fun _ : Fin m => false) s
            · rfl
            · exfalso
              have heq := (maskEq_iff _ _).mp hm
              rcases hne with ⟨i, hi⟩
              rw [← heq] at hi
              exact Bool.false_ne_true hi
          have hch := ((isOpenChain_iff P.le a b s).mp hoc).2
          rcases finPoset_chain_exists_max P s hch hne with ⟨x₀, hx₀⟩
          have hx₀s : s x₀ = true := ((isMaxIn_iff P.le s x₀).mp hx₀).1
          have hx₀open := ((isOpenChain_iff P.le a b s).mp hoc).1 x₀ hx₀s
          have huniq : ∀ x : Fin m,
              F s x = if x == x₀ then koszulSign ((maskCard s : Int) + 1) else 0 := by
            intro x
            by_cases hxx₀ : x = x₀
            · subst hxx₀
              simp [F, hoc, hx₀open.1, hx₀open.2, hx₀]
            · have hmfalse : isMaxIn P.le s x = false := by
                cases hm : isMaxIn P.le s x
                · rfl
                · exfalso; exact hxx₀ (isMaxIn_unique P s hm hx₀)
              simp [F, hoc, hmfalse, hxx₀]
          rw [finSum_congr huniq, finSum_ite_eq x₀]
          simp [hoc, hne_emp]
        · have hemp_s : s = fun _ => false := by
            funext i
            cases h : s i
            · rfl
            · exfalso; exact hne ⟨i, h⟩
          subst hemp_s
          have hzero : finSum m (fun x => F (fun _ => false) x) = 0 := by
            apply finSum_eq_zero
            intro x
            have hm : isMaxIn P.le (fun _ => false) x = false := by
              simp [isMaxIn]
            simp [F, hoc, hm]
          have hcard0 : maskCard (fun _ : Fin m => false) = 0 := by
            have := maskCard_int (fun _ : Fin m => false)
            have hz : finSum m (fun _ : Fin m => if false then (1 : Int) else 0) = 0 :=
              finSum_eq_zero _ (fun _ => rfl)
            omega
          rw [hzero]
          simp [hoc, maskEq_refl, hcard0, koszulSign_one]
      · have hocf : isOpenChain P.le a b s = false := by
          cases h : isOpenChain P.le a b s
          · rfl
          · exact False.elim (hoc h)
        have hne_emp : maskEq (fun _ : Fin m => false) s = false := by
          cases hm : maskEq (fun _ : Fin m => false) s
          · rfl
          · exfalso
            have heq := (maskEq_iff _ _).mp hm
            rw [← heq] at hocf
            have htr : isOpenChain P.le a b (fun _ => false) = true := by
              rw [isOpenChain_iff]
              exact ⟨fun _ h => by simp at h, fun _ _ h => by simp at h⟩
            rw [htr] at hocf
            cases hocf
        have hzero : finSum m (fun x => F s x) = 0 :=
          finSum_eq_zero _ (fun x => by simp [F, hocf])
        simp [hzero, hocf, hne_emp]
    rw [hcollapse]
    ring
  · intro a b hab
    have hne : a ≠ b := by
      intro heq; subst heq; rw [P.le_refl] at hab; cases hab
    simp [hallChi, hne, strictLt, hab]

def intervalSize {m : Nat} (le : Fin m → Fin m → Bool) (a b : Fin m) : Nat :=
  (finSum m (fun x => if le a x && le x b then 1 else 0)).toNat

lemma intervalSize_int {m : Nat} (le : Fin m → Fin m → Bool) (a b : Fin m) :
    (intervalSize le a b : Int) = finSum m (fun x => if le a x && le x b then 1 else 0) := by
  unfold intervalSize
  have hnn : 0 ≤ finSum m (fun x => if le a x && le x b then 1 else 0) := by
    apply finSum_nonneg
    intro x; split_ifs <;> omega
  omega

lemma intervalSize_lt {m : Nat} (P : FinPoset m) (a x b : Fin m)
    (hax : P.le a x = true) (hxb : P.le x b = true) (hne : x ≠ b) :
    intervalSize P.le a x < intervalSize P.le a b := by
  have h1 := intervalSize_int P.le a x
  have h2 := intervalSize_int P.le a b
  have hdiff : (intervalSize P.le a b : Int) - (intervalSize P.le a x : Int) =
      finSum m (fun y =>
        (if P.le a y && P.le y b then (1 : Int) else 0) -
        (if P.le a y && P.le y x then 1 else 0)) := by
    rw [h1, h2, finSum_sub]
  have hnn : ∀ y : Fin m,
      0 ≤ (if P.le a y && P.le y b then (1 : Int) else 0) -
          (if P.le a y && P.le y x then 1 else 0) := by
    intro y
    by_cases hyx : (P.le a y && P.le y x) = true
    · rcases Bool.and_eq_true _ _ |>.mp hyx with ⟨hay, hyx'⟩
      have hyb : P.le y b = true := P.le_trans y x b hyx' hxb
      simp [hyx, hay, hyb, hyx']
    · have hyxf : (P.le a y && P.le y x) = false := by
        cases h : P.le a y && P.le y x
        · rfl
        · exact False.elim (hyx h)
      simp only [hyxf, Bool.false_eq_true, ite_false, sub_zero]
      split_ifs <;> omega
  have hpos : 0 < (if P.le a b && P.le b b then (1 : Int) else 0) -
      (if P.le a b && P.le b x then 1 else 0) := by
    have hab : P.le a b = true := P.le_trans a x b hax hxb
    have hbx : P.le b x = false := by
      cases h : P.le b x
      · rfl
      · exfalso; exact hne (P.le_antisymm x b hxb h)
    simp [hab, P.le_refl b, hbx]
  have hgt := finSum_pos_of_nonneg_of_pos _ hnn b hpos
  omega

lemma isMobius_unique {m : Nat} (P : FinPoset m) (mu₁ mu₂ : Fin m → Fin m → Int)
    (h1 : IsMobius P mu₁) (h2 : IsMobius P mu₂) :
    ∀ a b, mu₁ a b = mu₂ a b := by
  have hstrong : ∀ n : Nat, ∀ a b : Fin m, intervalSize P.le a b ≤ n → mu₁ a b = mu₂ a b := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a b hsz
      by_cases hle : P.le a b = false
      · rw [h1.2.2 a b hle, h2.2.2 a b hle]
      · have hle' : P.le a b = true := by cases h : P.le a b <;> simp_all
        by_cases hab : a = b
        · subst hab; rw [h1.1 a, h2.1 a]
        · have hlt : strictLt P.le a b = true := by simp [strictLt, hle', hab]
          have hsum1 := h1.2.1 a b hlt
          have hsum2 := h2.2.1 a b hlt
          have hsub : finSum m (fun x => if P.le a x && P.le x b then mu₁ a x - mu₂ a x else 0) = 0 := by
            have heq : ∀ x : Fin m,
                (if P.le a x && P.le x b then mu₁ a x - mu₂ a x else 0) =
                  (if P.le a x && P.le x b then mu₁ a x else 0) -
                  (if P.le a x && P.le x b then mu₂ a x else 0) := by
              intro x; split_ifs <;> ring
            rw [finSum_congr heq, finSum_sub, hsum1, hsum2, sub_self]
          have hcollapse : ∀ x : Fin m,
              (if P.le a x && P.le x b then mu₁ a x - mu₂ a x else 0) =
                if x == b then mu₁ a b - mu₂ a b else 0 := by
            intro x
            by_cases hxb : x = b
            · subst hxb; simp [hle', P.le_refl x]
            · have hxb_b : (x == b) = false := beq_false_of_ne hxb
              simp only [hxb_b, Bool.false_eq_true, ↓reduceIte]
              split_ifs with haxb
              · rcases Bool.and_eq_true _ _ |>.mp haxb with ⟨hax, hxb'⟩
                have hlt_sz := intervalSize_lt P a x b hax hxb' hxb
                have heq_ih := ih (intervalSize P.le a x) (by omega) a x (le_refl _)
                omega
              · rfl
          rw [finSum_congr hcollapse, finSum_ite_eq b] at hsub
          omega
  intro a b
  exact hstrong (intervalSize P.le a b) a b (le_refl _)

theorem part1 :
    ∀ (m : Nat) (P : FinPoset m) (mu : Fin m → Fin m → Int),
      IsMobius P mu →
      (∀ a b, strictLt P.le a b = true → mu a b = orderComplexChi P.le a b) ∧
      (∀ (cdim : Fin m → Nat) (bot top : Fin m),
        (∀ x, P.le bot x = true) →
        (∀ x, P.le x top = true) →
        strictLt P.le bot top = true →
        gmEulerChar (fun x => 2 * cdim x) mu bot = 0) := by
  intro m P mu hmu
  refine ⟨?_, ?_⟩
  · intro a b hab
    have heq := isMobius_unique P mu (hallChi P.le) hmu (hallChi_isMobius P) a b
    rw [heq]
    have hne : a ≠ b := by
      intro h; subst h; simp [strictLt] at hab
    simp [hallChi, hne, hab]
  · intro cdim bot top hbot htop hbt
    unfold gmEulerChar
    have hterm : ∀ x : Fin m,
        koszulSign ((2 * cdim x : Nat) : Int) * mu bot x =
          if P.le bot x && P.le x top then mu bot x else 0 := by
      intro x
      have hcast : ((2 * cdim x : Nat) : Int) = 2 * (cdim x : Int) := by omega
      rw [hcast, koszulSign_two_mul, one_mul, hbot x, htop x]
      rfl
    rw [finSum_congr hterm]
    exact hmu.2.1 bot top hbt

/-! ### Part II: Yuzvinsky-Feichtner atomic CDGA -/

section LatticeHelpers

variable (L : SubspaceLattice)

lemma le_iff_join (x y : L.Elem) : L.le x y ↔ L.join x y = y := by
  constructor
  · intro h
    exact L.le_antisymm _ _ (L.join_le x y y h (L.le_refl y)) (L.le_join_right x y)
  · intro h
    rw [← h]
    exact L.le_join_left x y

lemma join_comm (x y : L.Elem) : L.join x y = L.join y x :=
  L.le_antisymm _ _
    (L.join_le x y (L.join y x) (L.le_join_right y x) (L.le_join_left y x))
    (L.join_le y x (L.join x y) (L.le_join_right x y) (L.le_join_left x y))

lemma join_assoc (x y z : L.Elem) : L.join (L.join x y) z = L.join x (L.join y z) :=
  L.le_antisymm _ _
    (L.join_le _ _ _
      (L.join_le _ _ _ (L.le_join_left x _) (L.le_trans _ _ _ (L.le_join_left y z) (L.le_join_right x _)))
      (L.le_trans _ _ _ (L.le_join_right y z) (L.le_join_right x _)))
    (L.join_le _ _ _
      (L.le_trans _ _ _ (L.le_join_left x y) (L.le_join_left _ z))
      (L.join_le _ _ _ (L.le_trans _ _ _ (L.le_join_right x y) (L.le_join_left _ z)) (L.le_join_right _ z)))

lemma join_bot_left (x : L.Elem) : L.join L.bot x = x :=
  (le_iff_join L L.bot x).mp (L.bot_le x)

lemma join_bot_right (x : L.Elem) : L.join x L.bot = x := by
  rw [join_comm]; exact join_bot_left L x

lemma le_joinOf {k : Nat} (A : Fin k → L.Elem) (s : Fin k → Bool) (i : Fin k) (hi : s i = true) :
    L.le (A i) (joinOf L A s) := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    simp only [joinOf]
    refine Fin.lastCases ?_ ?_ i hi
    · intro hlast
      simp only [hlast, ite_true]
      exact L.le_join_right _ _
    · intro j hj
      have h1 := ih (fun r => A r.castSucc) (fun r => s r.castSucc) j hj
      split_ifs
      · exact L.le_trans _ _ _ h1 (L.le_join_left _ _)
      · exact h1

lemma joinOf_le {k : Nat} (A : Fin k → L.Elem) (s : Fin k → Bool) (z : L.Elem)
    (hz : ∀ i, s i = true → L.le (A i) z) :
    L.le (joinOf L A s) z := by
  induction k with
  | zero =>
    simp only [joinOf]
    exact L.bot_le z
  | succ k ih =>
    simp only [joinOf]
    have hrest : L.le (joinOf L (fun i => A i.castSucc) (fun i => s i.castSucc)) z :=
      ih _ _ (fun i hi => hz i.castSucc hi)
    split_ifs with hlast
    · exact L.join_le _ _ z hrest (hz (Fin.last k) hlast)
    · exact hrest

lemma joinOf_mono {k : Nat} (A : Fin k → L.Elem) {s t : Fin k → Bool}
    (h : ∀ i, s i = true → t i = true) :
    L.le (joinOf L A s) (joinOf L A t) :=
  joinOf_le L A s _ (fun i hi => le_joinOf L A t i (h i hi))

lemma joinOf_empty {k : Nat} (A : Fin k → L.Elem) :
    joinOf L A (fun _ => false) = L.bot :=
  L.le_antisymm _ _
    (joinOf_le L A _ L.bot (fun _ h => by simp at h))
    (L.bot_le _)

lemma joinOf_union {k : Nat} (A : Fin k → L.Elem) (s t : Fin k → Bool) :
    joinOf L A (maskUnion s t) = L.join (joinOf L A s) (joinOf L A t) := by
  apply L.le_antisymm
  · apply joinOf_le
    intro i hi
    simp only [maskUnion, Bool.or_eq_true] at hi
    rcases hi with hs | ht
    · exact L.le_trans _ _ _ (le_joinOf L A s i hs) (L.le_join_left _ _)
    · exact L.le_trans _ _ _ (le_joinOf L A t i ht) (L.le_join_right _ _)
  · apply L.join_le
    · exact joinOf_mono L A (fun i hi => by simp [maskUnion, hi])
    · exact joinOf_mono L A (fun i hi => by simp [maskUnion, hi])

lemma cdim_join_le (x y : L.Elem) : L.cdim (L.join x y) ≤ L.cdim x + L.cdim y := by
  have h := L.cdim_submod x y
  omega

lemma disjoint_of_cdim_add_eq {k : Nat} (A : Fin k → L.Elem) (hpos : ∀ i, 0 < L.cdim (A i))
    (s t : Fin k → Bool)
    (heq : L.cdim (joinOf L A s) + L.cdim (joinOf L A t) = L.cdim (joinOf L A (maskUnion s t))) :
    ∀ i, !(s i && t i) = true := by
  intro i
  by_contra h
  have hst : s i = true ∧ t i = true := by
    cases hs : s i <;> cases ht : t i <;> simp_all
  have hm1 : L.le (A i) (joinOf L A s) := le_joinOf L A s i hst.1
  have hm2 : L.le (A i) (joinOf L A t) := le_joinOf L A t i hst.2
  have hm : L.le (A i) (L.meet (joinOf L A s) (joinOf L A t)) := L.le_meet _ _ _ hm1 hm2
  have hcm : 0 < L.cdim (L.meet (joinOf L A s) (joinOf L A t)) :=
    lt_of_lt_of_le (hpos i) (L.cdim_mono _ _ hm)
  have hsub := L.cdim_submod (joinOf L A s) (joinOf L A t)
  rw [← joinOf_union L A s t] at hsub
  omega

lemma cdim_joinOf_le_card {k : Nat} (A : Fin k → L.Elem) (h1 : ∀ i, L.cdim (A i) = 1)
    (s : Fin k → Bool) :
    L.cdim (joinOf L A s) ≤ maskCard s := by
  have hint : (L.cdim (joinOf L A s) : Int) ≤ (maskCard s : Int) := by
    rw [maskCard_int]
    induction k with
    | zero =>
      simp [joinOf, L.cdim_bot, finSum]
    | succ k ih =>
      simp only [joinOf, finSum]
      have hrec := ih (fun i => A i.castSucc) (fun i => h1 i.castSucc) (fun i => s i.castSucc)
      by_cases hlast : s (Fin.last k) = true
      · simp only [hlast, ite_true]
        have hsub := cdim_join_le L (joinOf L (fun i => A i.castSucc) (fun i => s i.castSucc)) (A (Fin.last k))
        have hA := h1 (Fin.last k)
        omega
      · have hlastf : s (Fin.last k) = false := by cases h : s (Fin.last k) <;> simp_all
        simp only [hlastf, Bool.false_eq_true, ite_false]
        omega
  omega

end LatticeHelpers

section DisjointMasks

lemma maskUnion_comm {k : Nat} (s t : Fin k → Bool) : maskUnion s t = maskUnion t s := by
  funext i; simp [maskUnion, Bool.or_comm]

lemma maskUnion_assoc {k : Nat} (s t u : Fin k → Bool) :
    maskUnion (maskUnion s t) u = maskUnion s (maskUnion t u) := by
  funext i; simp [maskUnion, Bool.or_assoc]

lemma maskUnion_empty_left {k : Nat} (s : Fin k → Bool) :
    maskUnion (fun _ => false) s = s := by
  funext i; simp [maskUnion]

lemma maskUnion_empty_right {k : Nat} (s : Fin k → Bool) :
    maskUnion s (fun _ => false) = s := by
  funext i; simp [maskUnion]

lemma maskInv_empty_left {k : Nat} (s : Fin k → Bool) :
    maskInv (fun _ => false) s = 0 := by
  have := maskInv_int (fun _ => false) s
  have hz : finSum k (fun i => finSum k (fun j =>
      if false && s j && decide (j.val < i.val) then (1 : Int) else 0)) = 0 :=
    finSum_eq_zero _ (fun _ => finSum_eq_zero _ (fun _ => rfl))
  omega

lemma maskInv_empty_right {k : Nat} (s : Fin k → Bool) :
    maskInv s (fun _ => false) = 0 := by
  have := maskInv_int s (fun _ => false)
  have hz : finSum k (fun i => finSum k (fun j =>
      if s i && false && decide (j.val < i.val) then (1 : Int) else 0)) = 0 :=
    finSum_eq_zero _ (fun _ => finSum_eq_zero _ (fun _ => by simp))
  omega

lemma maskInv_add_symm {k : Nat} (s t : Fin k → Bool) (hdisj : ∀ i, !(s i && t i) = true) :
    (maskInv s t : Int) + (maskInv t s : Int) = (maskCard s : Int) * (maskCard t : Int) := by
  rw [maskInv_int, maskInv_int, maskCard_int, maskCard_int]
  have hswap : finSum k (fun i => finSum k (fun j =>
      if t i && s j && decide (j.val < i.val) then (1 : Int) else 0)) =
      finSum k (fun i => finSum k (fun j =>
        if s i && t j && decide (i.val < j.val) then (1 : Int) else 0)) := by
    rw [finSum_comm]
    apply finSum_congr
    intro i
    apply finSum_congr
    intro j
    have : (t j && s i) = (s i && t j) := Bool.and_comm _ _
    rw [this]
  rw [hswap, ← finSum_add]
  have hinner : ∀ i : Fin k,
      finSum k (fun j => if s i && t j && decide (j.val < i.val) then (1 : Int) else 0) +
      finSum k (fun j => if s i && t j && decide (i.val < j.val) then (1 : Int) else 0) =
      (if s i then (1 : Int) else 0) * finSum k (fun j => if t j then 1 else 0) := by
    intro i
    rw [← finSum_add, ← finSum_smul]
    apply finSum_congr
    intro j
    by_cases hij : i = j
    · subst hij
      have hd := hdisj i
      have hlt : ¬ (i.val < i.val) := Nat.lt_irrefl _
      cases hs : s i <;> cases ht : t i <;> simp_all
    · have hne : j.val ≠ i.val := fun h => hij (Fin.ext h.symm)
      by_cases hlt1 : j.val < i.val
      · have hlt2 : ¬ (i.val < j.val) := by omega
        cases hs : s i <;> cases ht : t j <;> simp [hlt1, hlt2]
      · have hlt2 : i.val < j.val := by omega
        cases hs : s i <;> cases ht : t j <;> simp [hlt1, hlt2]
  rw [finSum_congr hinner, finSum_mul_right]

lemma maskInv_union_left {k : Nat} (s t u : Fin k → Bool)
    (hdisj : ∀ i, !(s i && t i) = true) :
    (maskInv (maskUnion s t) u : Int) = (maskInv s u : Int) + (maskInv t u : Int) := by
  rw [maskInv_int, maskInv_int, maskInv_int, ← finSum_add]
  apply finSum_congr
  intro i
  rw [← finSum_add]
  apply finSum_congr
  intro j
  have hd := hdisj i
  cases hs : s i <;> cases ht : t i <;> simp_all [maskUnion]

lemma maskInv_union_right {k : Nat} (s t u : Fin k → Bool)
    (hdisj : ∀ i, !(t i && u i) = true) :
    (maskInv s (maskUnion t u) : Int) = (maskInv s t : Int) + (maskInv s u : Int) := by
  rw [maskInv_int, maskInv_int, maskInv_int, ← finSum_add]
  apply finSum_congr
  intro i
  rw [← finSum_add]
  apply finSum_congr
  intro j
  have hd := hdisj j
  cases ht : t j <;> cases hu : u j <;> simp_all [maskUnion]

lemma maskUnion_erase_left {k : Nat} (s t : Fin k → Bool) (i : Fin k)
    (hdisj : ∀ j, !(s j && t j) = true) (hi : s i = true) :
    maskUnion (maskErase s i) t = maskErase (maskUnion s t) i := by
  funext j
  by_cases hji : j = i
  · subst hji
    have hti : t j = false := by
      have hd := hdisj j
      cases h : t j <;> simp_all
    simp [maskUnion, maskErase, hti]
  · simp [maskUnion, maskErase, hji]

lemma maskUnion_erase_right {k : Nat} (s t : Fin k → Bool) (i : Fin k)
    (hdisj : ∀ j, !(s j && t j) = true) (hi : t i = true) :
    maskUnion s (maskErase t i) = maskErase (maskUnion s t) i := by
  funext j
  by_cases hji : j = i
  · subst hji
    have hsi : s j = false := by
      have hd := hdisj j
      cases h : s j <;> simp_all
    simp [maskUnion, maskErase, hsi]
  · simp [maskUnion, maskErase, hji]

lemma maskInv_erase_left_mod {k : Nat} (s t : Fin k → Bool) (i : Fin k)
    (hdisj : ∀ j, !(s j && t j) = true) (hi : s i = true) :
    koszulSign ((maskInv s t : Int) + (maskPos (maskUnion s t) i : Int)) =
      koszulSign ((maskPos s i : Int) + (maskInv (maskErase s i) t : Int)) := by
  have h1 : (maskPos (maskUnion s t) i : Int) =
      (maskPos s i : Int) + finSum k (fun j => if t j && decide (j.val < i.val) then 1 else 0) := by
    rw [maskPos_int, maskPos_int, ← finSum_add]
    apply finSum_congr
    intro j
    have hd := hdisj j
    cases hs : s j <;> cases ht : t j <;> simp_all [maskUnion]
  have h2 : (maskInv s t : Int) =
      (maskInv (maskErase s i) t : Int) +
      finSum k (fun j => if t j && decide (j.val < i.val) then 1 else 0) := by
    rw [maskInv_int, maskInv_int]
    have hsplit : ∀ x : Fin k,
        finSum k (fun j => if s x && t j && decide (j.val < x.val) then (1 : Int) else 0) =
          finSum k (fun j => if maskErase s i x && t j && decide (j.val < x.val) then 1 else 0) +
          (if x == i then finSum k (fun j => if t j && decide (j.val < i.val) then 1 else 0) else 0) := by
      intro x
      by_cases hxi : x = i
      · subst hxi
        have hzero : finSum k (fun j => if maskErase s x x && t j && decide (j.val < x.val) then (1 : Int) else 0) = 0 :=
          finSum_eq_zero _ (fun j => by simp [maskErase])
        rw [hzero, zero_add]
        simp only [beq_self_eq_true, ↓reduceIte, hi, Bool.true_and]
      · simp [maskErase, hxi]
    rw [finSum_congr hsplit, finSum_add, finSum_ite_eq i]
  rw [h1, h2]
  have hmod : ((maskInv (maskErase s i) t : Int) +
      finSum k (fun j => if t j && decide (j.val < i.val) then 1 else 0) +
      ((maskPos s i : Int) + finSum k (fun j => if t j && decide (j.val < i.val) then 1 else 0))) =
      ((maskPos s i : Int) + (maskInv (maskErase s i) t : Int)) +
      2 * finSum k (fun j => if t j && decide (j.val < i.val) then 1 else 0) := by ring
  rw [hmod, koszulSign_add, koszulSign_two_mul, mul_one]

lemma maskInv_erase_right_mod {k : Nat} (s t : Fin k → Bool) (i : Fin k)
    (hdisj : ∀ j, !(s j && t j) = true) (hi : t i = true) :
    koszulSign ((maskInv s t : Int) + (maskPos (maskUnion s t) i : Int)) =
      koszulSign ((maskCard s : Int) + (maskPos t i : Int) + (maskInv s (maskErase t i) : Int)) := by
  have hsi_f : s i = false := by
    have hd := hdisj i
    cases h : s i <;> simp_all
  have h1 : (maskPos (maskUnion s t) i : Int) =
      finSum k (fun x => if s x && decide (x.val < i.val) then 1 else 0) + (maskPos t i : Int) := by
    rw [maskPos_int, maskPos_int, ← finSum_add]
    apply finSum_congr
    intro x
    have hd := hdisj x
    cases hs : s x <;> cases ht : t x <;> simp_all [maskUnion]
  have h2 : (maskInv s t : Int) =
      (maskInv s (maskErase t i) : Int) +
      finSum k (fun x => if s x && decide (i.val < x.val) then 1 else 0) := by
    rw [maskInv_int, maskInv_int]
    have hsplit : ∀ x : Fin k,
        finSum k (fun j => if s x && t j && decide (j.val < x.val) then (1 : Int) else 0) =
          finSum k (fun j => if s x && maskErase t i j && decide (j.val < x.val) then 1 else 0) +
          (if s x && decide (i.val < x.val) then 1 else 0) := by
      intro x
      rw [← finSum_ite_eq i (fun j => if s x && decide (j.val < x.val) then (1 : Int) else 0)]
      rw [← finSum_add]
      apply finSum_congr
      intro j
      by_cases hji : j = i
      · subst hji; simp [maskErase, hi]
      · simp [maskErase, hji]
    rw [finSum_congr hsplit, finSum_add]
  have h3 : (maskCard s : Int) =
      finSum k (fun x => if s x && decide (i.val < x.val) then 1 else 0) +
      finSum k (fun x => if s x && decide (x.val < i.val) then 1 else 0) := by
    rw [maskCard_int, ← finSum_add]
    apply finSum_congr
    intro x
    by_cases hxi : x = i
    · subst hxi; simp [hsi_f]
    · have hne : x.val ≠ i.val := fun h => hxi (Fin.ext h)
      by_cases hlt : i.val < x.val
      · have hgt : ¬ (x.val < i.val) := by omega
        cases hs : s x <;> simp [hlt, hgt]
      · have hgt : x.val < i.val := by omega
        cases hs : s x <;> simp [hlt, hgt]
  rw [h1, h2, h3]
  congr 1
  ring

end DisjointMasks

section AtomicCDGA

lemma diffBasisCoeff_eq_zero_of_ne {L : SubspaceLattice} {k : Nat} (A : Fin k → L.Elem)
    (s t : Fin k → Bool) (h : diffBasisCoeff L A s t ≠ 0) :
    ∃ i : Fin k, s i = true ∧ joinOf L A (maskErase s i) = joinOf L A s ∧ maskErase s i = t := by
  by_contra hnone
  apply h
  unfold diffBasisCoeff
  apply finSum_eq_zero
  intro i
  by_cases hc : (s i && L.beq (joinOf L A (maskErase s i)) (joinOf L A s) && maskEq (maskErase s i) t) = true
  · exfalso
    rcases Bool.and_eq_true _ _ |>.mp hc with ⟨hc1, hme⟩
    rcases Bool.and_eq_true _ _ |>.mp hc1 with ⟨hsi, hbeq⟩
    exact hnone ⟨i, hsi, (L.beq_iff _ _).mp hbeq, (maskEq_iff _ _).mp hme⟩
  · have hcf : (s i && L.beq (joinOf L A (maskErase s i)) (joinOf L A s) && maskEq (maskErase s i) t) = false := by
      cases hh : s i && L.beq (joinOf L A (maskErase s i)) (joinOf L A s) && maskEq (maskErase s i) t <;> simp_all
    simp [hcf]

lemma atomicDiff_basis {L : SubspaceLattice} {k : Nat} (A : Fin k → L.Elem) (s : Fin k → Bool) :
    atomicDiff L A (basis s) = fun t => diffBasisCoeff L A s t := by
  funext t
  unfold atomicDiff basis
  have h1 : ∀ s', (if maskEq s s' then (1 : Int) else 0) * diffBasisCoeff L A s' t =
      if maskEq s s' then diffBasisCoeff L A s' t else 0 := fun s' => by split_ifs <;> ring
  rw [maskSum_congr h1]
  exact maskSum_ite_eq s (fun s' => diffBasisCoeff L A s' t)

lemma atomicMul_basis {L : SubspaceLattice} {k : Nat} (A : Fin k → L.Elem) (s t : Fin k → Bool) :
    atomicMul L A (basis s) (basis t) = fun u => mulBasisCoeff L A s t u := by
  funext u
  unfold atomicMul basis
  have hinner : ∀ s' : Fin k → Bool,
      maskSum k (fun t' => (if maskEq s s' then 1 else 0) * (if maskEq t t' then 1 else 0) * mulBasisCoeff L A s' t' u) =
        if maskEq s s' then mulBasisCoeff L A s' t u else 0 := by
    intro s'
    by_cases hs : maskEq s s' = true
    · simp only [hs, ite_true, one_mul]
      have h1 : ∀ t', (if maskEq t t' then (1 : Int) else 0) * mulBasisCoeff L A s' t' u =
          if maskEq t t' then mulBasisCoeff L A s' t' u else 0 := fun t' => by
        split_ifs <;> ring
      rw [maskSum_congr h1]
      exact maskSum_ite_eq t (fun t' => mulBasisCoeff L A s' t' u)
    · have hsf : maskEq s s' = false := by cases h : maskEq s s' <;> simp_all
      simp only [hsf, ite_false]
      exact maskSum_eq_zero _ (fun t' => by simp)
  rw [maskSum_congr hinner]
  exact maskSum_ite_eq s (fun s' => mulBasisCoeff L A s' t u)

lemma diff_diff_basis {L : SubspaceLattice} {k : Nat} (A : Fin k → L.Elem) (s u : Fin k → Bool) :
    maskSum k (fun t => diffBasisCoeff L A s t * diffBasisCoeff L A t u) = 0 := by
  unfold diffBasisCoeff
  have h1 : ∀ t : Fin k → Bool,
      finSum k (fun i =>
        if s i && L.beq (joinOf L A (maskErase s i)) (joinOf L A s) && maskEq (maskErase s i) t
        then koszulSign (maskPos s i : Int)
        else 0) *
      finSum k (fun j =>
        if t j && L.beq (joinOf L A (maskErase t j)) (joinOf L A t) && maskEq (maskErase t j) u
        then koszulSign (maskPos t j : Int)
        else 0) =
      finSum k (fun i => finSum k (fun j =>
        if s i && L.beq (joinOf L A (maskErase s i)) (joinOf L A s) && maskEq (maskErase s i) t then
          if t j && L.beq (joinOf L A (maskErase t j)) (joinOf L A t) && maskEq (maskErase t j) u then
            koszulSign (maskPos s i : Int) * koszulSign (maskPos t j : Int)
          else 0
        else 0)) := by
    intro t
    rw [← finSum_mul_right]
    apply finSum_congr
    intro i
    rw [← finSum_smul]
    apply finSum_congr
    intro j
    split_ifs <;> ring
  rw [maskSum_congr h1, maskSum_finSum_comm]
  have h2 : ∀ i : Fin k,
      maskSum k (fun t => finSum k (fun j =>
        if s i && L.beq (joinOf L A (maskErase s i)) (joinOf L A s) && maskEq (maskErase s i) t then
          if t j && L.beq (joinOf L A (maskErase t j)) (joinOf L A t) && maskEq (maskErase t j) u then
            koszulSign (maskPos s i : Int) * koszulSign (maskPos t j : Int)
          else 0
        else 0)) =
      finSum k (fun j =>
        if s i && maskErase s i j &&
           L.beq (joinOf L A (maskErase s i)) (joinOf L A s) &&
           L.beq (joinOf L A (maskErase (maskErase s i) j)) (joinOf L A (maskErase s i)) &&
           maskEq (maskErase (maskErase s i) j) u then
          koszulSign (maskPos s i : Int) * koszulSign (maskPos (maskErase s i) j : Int)
        else 0) := by
    intro i
    rw [maskSum_finSum_comm]
    apply finSum_congr
    intro j
    have hsplit : ∀ t : Fin k → Bool,
        (if s i && L.beq (joinOf L A (maskErase s i)) (joinOf L A s) && maskEq (maskErase s i) t then
          if t j && L.beq (joinOf L A (maskErase t j)) (joinOf L A t) && maskEq (maskErase t j) u then
            koszulSign (maskPos s i : Int) * koszulSign (maskPos t j : Int)
          else 0
        else 0) =
        if maskEq (maskErase s i) t then
          if s i && t j && L.beq (joinOf L A (maskErase s i)) (joinOf L A s) &&
             L.beq (joinOf L A (maskErase t j)) (joinOf L A t) && maskEq (maskErase t j) u then
            koszulSign (maskPos s i : Int) * koszulSign (maskPos t j : Int)
          else 0
        else 0 := by
      intro t
      cases s i <;> cases L.beq (joinOf L A (maskErase s i)) (joinOf L A s) <;>
        cases maskEq (maskErase s i) t <;>
        cases t j <;> cases L.beq (joinOf L A (maskErase t j)) (joinOf L A t) <;>
        cases maskEq (maskErase t j) u <;> rfl
    rw [maskSum_congr hsplit]
    exact maskSum_ite_eq (maskErase s i) (fun t =>
      if s i && t j && L.beq (joinOf L A (maskErase s i)) (joinOf L A s) &&
         L.beq (joinOf L A (maskErase t j)) (joinOf L A t) && maskEq (maskErase t j) u then
        koszulSign (maskPos s i : Int) * koszulSign (maskPos t j : Int)
      else 0)
  rw [finSum_congr h2]
  apply finSum_pair_cancel
  · intro i
    simp [maskErase]
  · intro i j
    by_cases hij : i = j
    · subst hij; simp [maskErase]
    · by_cases hs : s i = true ∧ s j = true
      · have hcond_iff :
            (s i && maskErase s i j &&
             L.beq (joinOf L A (maskErase s i)) (joinOf L A s) &&
             L.beq (joinOf L A (maskErase (maskErase s i) j)) (joinOf L A (maskErase s i)) &&
             maskEq (maskErase (maskErase s i) j) u) =
            (s j && maskErase s j i &&
             L.beq (joinOf L A (maskErase s j)) (joinOf L A s) &&
             L.beq (joinOf L A (maskErase (maskErase s j) i)) (joinOf L A (maskErase s j)) &&
             maskEq (maskErase (maskErase s j) i) u) := by
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.and_eq_true, L.beq_iff, maskEq_iff]
          have hsi : s i = true := hs.1
          have hsj : s j = true := hs.2
          have hmi : maskErase s j i = true := by simp [maskErase, hij, hsi]
          have hmj : maskErase s i j = true := by simp [maskErase, Ne.symm hij, hsj]
          constructor
          · rintro ⟨⟨⟨⟨_, _⟩, h1⟩, h2⟩, h3⟩
            have hle1 : L.le (joinOf L A (maskErase (maskErase s j) i)) (joinOf L A (maskErase s j)) :=
              joinOf_mono L A (fun r hr => by
                by_cases hri : r = i
                · subst hri; simp [maskErase] at hr
                · simpa [maskErase, hri] using hr)
            have hle2 : L.le (joinOf L A (maskErase s j)) (joinOf L A s) :=
              joinOf_mono L A (fun r hr => by
                by_cases hrj : r = j
                · subst hrj; simp [maskErase] at hr
                · simpa [maskErase, hrj] using hr)
            have heq_sub : joinOf L A (maskErase (maskErase s j) i) = joinOf L A s := by
              rw [maskErase_comm, h2, h1]
            have hmid1 : joinOf L A (maskErase s j) = joinOf L A s :=
              L.le_antisymm _ _ hle2 (by rw [← heq_sub]; exact hle1)
            have hmid2 : joinOf L A (maskErase (maskErase s j) i) = joinOf L A (maskErase s j) := by
              rw [heq_sub, hmid1]
            rw [maskErase_comm] at h3
            exact ⟨⟨⟨⟨hsj, hmi⟩, hmid1⟩, hmid2⟩, h3⟩
          · rintro ⟨⟨⟨⟨_, _⟩, h1⟩, h2⟩, h3⟩
            have hle1 : L.le (joinOf L A (maskErase (maskErase s i) j)) (joinOf L A (maskErase s i)) :=
              joinOf_mono L A (fun r hr => by
                by_cases hrj : r = j
                · subst hrj; simp [maskErase] at hr
                · simpa [maskErase, hrj] using hr)
            have hle2 : L.le (joinOf L A (maskErase s i)) (joinOf L A s) :=
              joinOf_mono L A (fun r hr => by
                by_cases hri : r = i
                · subst hri; simp [maskErase] at hr
                · simpa [maskErase, hri] using hr)
            have heq_sub : joinOf L A (maskErase (maskErase s i) j) = joinOf L A s := by
              rw [maskErase_comm, h2, h1]
            have hmid1 : joinOf L A (maskErase s i) = joinOf L A s :=
              L.le_antisymm _ _ hle2 (by rw [← heq_sub]; exact hle1)
            have hmid2 : joinOf L A (maskErase (maskErase s i) j) = joinOf L A (maskErase s i) := by
              rw [heq_sub, hmid1]
            rw [maskErase_comm] at h3
            exact ⟨⟨⟨⟨hsi, hmj⟩, hmid1⟩, hmid2⟩, h3⟩
        rw [hcond_iff]
        split_ifs
        · exact koszulSign_erase_swap s i j hs.1 hs.2 hij
        · rfl
      · have hs1 : (s i && maskErase s i j) = false := by
          by_cases hsi : s i = true
          · have hsjf : s j = false := by cases h : s j <;> simp_all
            simp [maskErase, hsjf]
          · have hsif : s i = false := by cases h : s i <;> simp_all
            simp [hsif]
        have hs2 : (s j && maskErase s j i) = false := by
          by_cases hsj : s j = true
          · have hsif : s i = false := by cases h : s i <;> simp_all
            simp [maskErase, hsif]
          · have hsjf : s j = false := by cases h : s j <;> simp_all
            simp [hsjf]
        simp [hs1, hs2]

lemma mul_assoc_basis {L : SubspaceLattice} {k : Nat} (A : Fin k → L.Elem)
    (hpos : ∀ i, 0 < L.cdim (A i)) (s t v w : Fin k → Bool) :
    maskSum k (fun u => mulBasisCoeff L A s t u * mulBasisCoeff L A u v w) =
      maskSum k (fun u => mulBasisCoeff L A s u w * mulBasisCoeff L A t v u) := by
  have hlhs : maskSum k (fun u => mulBasisCoeff L A s t u * mulBasisCoeff L A u v w) =
      if (L.cdim (joinOf L A s) + L.cdim (joinOf L A t) == L.cdim (joinOf L A (maskUnion s t))) &&
         (L.cdim (joinOf L A (maskUnion s t)) + L.cdim (joinOf L A v) == L.cdim (joinOf L A (maskUnion (maskUnion s t) v))) &&
         maskEq (maskUnion (maskUnion s t) v) w then
        koszulSign ((maskInv s t : Int) + (maskInv (maskUnion s t) v : Int))
      else 0 := by
    unfold mulBasisCoeff
    have h1 : ∀ u,
        (if (L.cdim (joinOf L A s) + L.cdim (joinOf L A t) == L.cdim (joinOf L A (maskUnion s t))) &&
            maskEq (maskUnion s t) u
         then koszulSign (maskInv s t : Int) else 0) *
        (if (L.cdim (joinOf L A u) + L.cdim (joinOf L A v) == L.cdim (joinOf L A (maskUnion u v))) &&
            maskEq (maskUnion u v) w
         then koszulSign (maskInv u v : Int) else 0) =
        if maskEq (maskUnion s t) u then
          if (L.cdim (joinOf L A s) + L.cdim (joinOf L A t) == L.cdim (joinOf L A (maskUnion s t))) &&
             (L.cdim (joinOf L A u) + L.cdim (joinOf L A v) == L.cdim (joinOf L A (maskUnion u v))) &&
             maskEq (maskUnion u v) w then
            koszulSign (maskInv s t : Int) * koszulSign (maskInv u v : Int)
          else 0
        else 0 := by
      intro u
      cases (L.cdim (joinOf L A s) + L.cdim (joinOf L A t) == L.cdim (joinOf L A (maskUnion s t))) <;>
        cases maskEq (maskUnion s t) u <;>
        cases (L.cdim (joinOf L A u) + L.cdim (joinOf L A v) == L.cdim (joinOf L A (maskUnion u v))) <;>
        cases maskEq (maskUnion u v) w <;> simp
    rw [maskSum_congr h1, maskSum_ite_eq (maskUnion s t), koszulSign_add]
  have hrhs : maskSum k (fun u => mulBasisCoeff L A s u w * mulBasisCoeff L A t v u) =
      if (L.cdim (joinOf L A t) + L.cdim (joinOf L A v) == L.cdim (joinOf L A (maskUnion t v))) &&
         (L.cdim (joinOf L A s) + L.cdim (joinOf L A (maskUnion t v)) == L.cdim (joinOf L A (maskUnion s (maskUnion t v)))) &&
         maskEq (maskUnion s (maskUnion t v)) w then
        koszulSign ((maskInv t v : Int) + (maskInv s (maskUnion t v) : Int))
      else 0 := by
    unfold mulBasisCoeff
    have h1 : ∀ u,
        (if (L.cdim (joinOf L A s) + L.cdim (joinOf L A u) == L.cdim (joinOf L A (maskUnion s u))) &&
            maskEq (maskUnion s u) w
         then koszulSign (maskInv s u : Int) else 0) *
        (if (L.cdim (joinOf L A t) + L.cdim (joinOf L A v) == L.cdim (joinOf L A (maskUnion t v))) &&
            maskEq (maskUnion t v) u
         then koszulSign (maskInv t v : Int) else 0) =
        if maskEq (maskUnion t v) u then
          if (L.cdim (joinOf L A t) + L.cdim (joinOf L A v) == L.cdim (joinOf L A (maskUnion t v))) &&
             (L.cdim (joinOf L A s) + L.cdim (joinOf L A u) == L.cdim (joinOf L A (maskUnion s u))) &&
             maskEq (maskUnion s u) w then
            koszulSign (maskInv t v : Int) * koszulSign (maskInv s u : Int)
          else 0
        else 0 := by
      intro u
      cases (L.cdim (joinOf L A s) + L.cdim (joinOf L A u) == L.cdim (joinOf L A (maskUnion s u))) <;>
        cases maskEq (maskUnion s u) w <;>
        cases (L.cdim (joinOf L A t) + L.cdim (joinOf L A v) == L.cdim (joinOf L A (maskUnion t v))) <;>
        cases maskEq (maskUnion t v) u <;> simp [mul_comm]
    rw [maskSum_congr h1, maskSum_ite_eq (maskUnion t v), koszulSign_add]
  rw [hlhs, hrhs]
  have hsub1 : L.cdim (joinOf L A (maskUnion s t)) ≤ L.cdim (joinOf L A s) + L.cdim (joinOf L A t) := by
    rw [joinOf_union]; exact cdim_join_le L _ _
  have hsub2 : L.cdim (joinOf L A (maskUnion t v)) ≤ L.cdim (joinOf L A t) + L.cdim (joinOf L A v) := by
    rw [joinOf_union]; exact cdim_join_le L _ _
  have hsub12 : L.cdim (joinOf L A (maskUnion (maskUnion s t) v)) ≤
      L.cdim (joinOf L A (maskUnion s t)) + L.cdim (joinOf L A v) := by
    rw [joinOf_union]; exact cdim_join_le L _ _
  have hsub21 : L.cdim (joinOf L A (maskUnion s (maskUnion t v))) ≤
      L.cdim (joinOf L A s) + L.cdim (joinOf L A (maskUnion t v)) := by
    rw [joinOf_union]; exact cdim_join_le L _ _
  have heq_cond :
      ((L.cdim (joinOf L A s) + L.cdim (joinOf L A t) == L.cdim (joinOf L A (maskUnion s t))) &&
       (L.cdim (joinOf L A (maskUnion s t)) + L.cdim (joinOf L A v) == L.cdim (joinOf L A (maskUnion (maskUnion s t) v)))) =
      ((L.cdim (joinOf L A t) + L.cdim (joinOf L A v) == L.cdim (joinOf L A (maskUnion t v))) &&
       (L.cdim (joinOf L A s) + L.cdim (joinOf L A (maskUnion t v)) == L.cdim (joinOf L A (maskUnion s (maskUnion t v))))) := by
    apply Bool.eq_iff_iff.mpr
    rw [maskUnion_assoc] at hsub12
    simp only [Bool.and_eq_true, beq_iff_eq, maskUnion_assoc]
    omega
  by_cases hcond :
      ((L.cdim (joinOf L A s) + L.cdim (joinOf L A t) == L.cdim (joinOf L A (maskUnion s t))) &&
      (L.cdim (joinOf L A (maskUnion s t)) + L.cdim (joinOf L A v) == L.cdim (joinOf L A (maskUnion (maskUnion s t) v)))) = true
  · have hcond_rhs :
        ((L.cdim (joinOf L A t) + L.cdim (joinOf L A v) == L.cdim (joinOf L A (maskUnion t v))) &&
        (L.cdim (joinOf L A s) + L.cdim (joinOf L A (maskUnion t v)) == L.cdim (joinOf L A (maskUnion s (maskUnion t v))))) = true := by
      rw [← heq_cond]; exact hcond
    rcases Bool.and_eq_true _ _ |>.mp hcond with ⟨hc1, hc2⟩
    rcases Bool.and_eq_true _ _ |>.mp hcond_rhs with ⟨hc3, hc4⟩
    have hdisj_st : ∀ i, !(s i && t i) = true :=
      disjoint_of_cdim_add_eq L A hpos s t (beq_iff_eq.mp hc1)
    have hdisj_tv : ∀ i, !(t i && v i) = true :=
      disjoint_of_cdim_add_eq L A hpos t v (beq_iff_eq.mp hc3)
    simp only [hcond, hcond_rhs, Bool.true_and]
    rw [maskUnion_assoc]
    split_ifs
    · rw [maskInv_union_left s t v hdisj_st, maskInv_union_right s t v hdisj_tv]
      congr 1
      ring
    · rfl
  · have hcond_f :
        ((L.cdim (joinOf L A s) + L.cdim (joinOf L A t) == L.cdim (joinOf L A (maskUnion s t))) &&
         (L.cdim (joinOf L A (maskUnion s t)) + L.cdim (joinOf L A v) == L.cdim (joinOf L A (maskUnion (maskUnion s t) v)))) = false := by
      cases h : (L.cdim (joinOf L A s) + L.cdim (joinOf L A t) == L.cdim (joinOf L A (maskUnion s t))) &&
          (L.cdim (joinOf L A (maskUnion s t)) + L.cdim (joinOf L A v) == L.cdim (joinOf L A (maskUnion (maskUnion s t) v))) <;> simp_all
    have hcond_rhs_f :
        ((L.cdim (joinOf L A t) + L.cdim (joinOf L A v) == L.cdim (joinOf L A (maskUnion t v))) &&
         (L.cdim (joinOf L A s) + L.cdim (joinOf L A (maskUnion t v)) == L.cdim (joinOf L A (maskUnion s (maskUnion t v))))) = false := by
      rw [← heq_cond]; exact hcond_f
    simp only [hcond_f, hcond_rhs_f, Bool.false_and]
    simp

lemma leibniz_basis {L : SubspaceLattice} {k : Nat} (A : Fin k → L.Elem)
    (hpos : ∀ i, 0 < L.cdim (A i)) (s t : Fin k → Bool) :
    atomicDiff L A (atomicMul L A (basis s) (basis t)) =
      cochainAdd
        (atomicMul L A (atomicDiff L A (basis s)) (basis t))
        (cochainSmul (koszulSign (atomicDeg L A s))
          (atomicMul L A (basis s) (atomicDiff L A (basis t)))) := by
  funext u
  rw [atomicMul_basis, atomicDiff_basis, atomicDiff_basis]
  simp only [cochainAdd, cochainSmul, atomicDiff, atomicMul]
  have h1 : maskSum k (fun r => mulBasisCoeff L A s t r * diffBasisCoeff L A r u) =
      if L.cdim (joinOf L A s) + L.cdim (joinOf L A t) == L.cdim (joinOf L A (maskUnion s t)) then
        koszulSign (maskInv s t : Int) * diffBasisCoeff L A (maskUnion s t) u
      else 0 := by
    unfold mulBasisCoeff
    have hs : ∀ r,
        (if (L.cdim (joinOf L A s) + L.cdim (joinOf L A t) == L.cdim (joinOf L A (maskUnion s t))) &&
            maskEq (maskUnion s t) r then koszulSign (maskInv s t : Int) else 0) *
        diffBasisCoeff L A r u =
        if maskEq (maskUnion s t) r then
          if L.cdim (joinOf L A s) + L.cdim (joinOf L A t) == L.cdim (joinOf L A (maskUnion s t)) then
            koszulSign (maskInv s t : Int) * diffBasisCoeff L A r u
          else 0
        else 0 := by
      intro r
      cases (L.cdim (joinOf L A s) + L.cdim (joinOf L A t) == L.cdim (joinOf L A (maskUnion s t))) <;>
        cases maskEq (maskUnion s t) r <;> simp
    rw [maskSum_congr hs, maskSum_ite_eq (maskUnion s t)]
  have h2 : maskSum k (fun r => maskSum k (fun t' =>
      diffBasisCoeff L A s r * basis t t' * mulBasisCoeff L A r t' u)) =
      finSum k (fun i =>
        if s i && L.beq (joinOf L A (maskErase s i)) (joinOf L A s) then
          koszulSign (maskPos s i : Int) * mulBasisCoeff L A (maskErase s i) t u
        else 0) := by
    have hin : ∀ r, maskSum k (fun t' => diffBasisCoeff L A s r * basis t t' * mulBasisCoeff L A r t' u) =
        diffBasisCoeff L A s r * mulBasisCoeff L A r t u := by
      intro r
      have hterm : ∀ t', diffBasisCoeff L A s r * basis t t' * mulBasisCoeff L A r t' u =
          if maskEq t t' then diffBasisCoeff L A s r * mulBasisCoeff L A r t' u else 0 := by
        intro t'
        simp only [basis]
        split_ifs <;> ring
      rw [maskSum_congr hterm]
      exact maskSum_ite_eq t (fun t' => diffBasisCoeff L A s r * mulBasisCoeff L A r t' u)
    rw [maskSum_congr hin]
    unfold diffBasisCoeff
    have hmul : ∀ r,
        finSum k (fun i =>
          if s i && L.beq (joinOf L A (maskErase s i)) (joinOf L A s) && maskEq (maskErase s i) r
          then koszulSign (maskPos s i : Int)
          else 0) * mulBasisCoeff L A r t u =
        finSum k (fun i =>
          if maskEq (maskErase s i) r then
            if s i && L.beq (joinOf L A (maskErase s i)) (joinOf L A s) then
              koszulSign (maskPos s i : Int) * mulBasisCoeff L A r t u
            else 0
          else 0) := by
      intro r
      rw [← finSum_mul_right]
      apply finSum_congr
      intro i
      cases s i <;> cases L.beq (joinOf L A (maskErase s i)) (joinOf L A s) <;>
        cases maskEq (maskErase s i) r <;> simp
    rw [maskSum_congr hmul, maskSum_finSum_comm]
    apply finSum_congr
    intro i
    exact maskSum_ite_eq (maskErase s i) (fun r =>
      if s i && L.beq (joinOf L A (maskErase s i)) (joinOf L A s) then
        koszulSign (maskPos s i : Int) * mulBasisCoeff L A r t u
      else 0)
  have h3 : maskSum k (fun s' => maskSum k (fun r =>
      basis s s' * diffBasisCoeff L A t r * mulBasisCoeff L A s' r u)) =
      finSum k (fun j =>
        if t j && L.beq (joinOf L A (maskErase t j)) (joinOf L A t) then
          koszulSign (maskPos t j : Int) * mulBasisCoeff L A s (maskErase t j) u
        else 0) := by
    have hout : ∀ s', maskSum k (fun r => basis s s' * diffBasisCoeff L A t r * mulBasisCoeff L A s' r u) =
        if maskEq s s' then maskSum k (fun r => diffBasisCoeff L A t r * mulBasisCoeff L A s' r u) else 0 := by
      intro s'
      by_cases hs : maskEq s s' = true
      · simp only [hs, ite_true]
        apply maskSum_congr; intro r; simp [basis, hs]
      · have hsf : maskEq s s' = false := by cases h : maskEq s s' <;> simp_all
        simp only [hsf]
        exact maskSum_eq_zero _ (fun r => by simp [basis, hsf])
    rw [maskSum_congr hout, maskSum_ite_eq s]
    unfold diffBasisCoeff
    have hmul : ∀ r,
        finSum k (fun j =>
          if t j && L.beq (joinOf L A (maskErase t j)) (joinOf L A t) && maskEq (maskErase t j) r
          then koszulSign (maskPos t j : Int)
          else 0) * mulBasisCoeff L A s r u =
        finSum k (fun j =>
          if maskEq (maskErase t j) r then
            if t j && L.beq (joinOf L A (maskErase t j)) (joinOf L A t) then
              koszulSign (maskPos t j : Int) * mulBasisCoeff L A s r u
            else 0
          else 0) := by
      intro r
      rw [← finSum_mul_right]
      apply finSum_congr
      intro j
      cases t j <;> cases L.beq (joinOf L A (maskErase t j)) (joinOf L A t) <;>
        cases maskEq (maskErase t j) r <;> simp
    rw [maskSum_congr hmul, maskSum_finSum_comm]
    apply finSum_congr
    intro j
    exact maskSum_ite_eq (maskErase t j) (fun r =>
      if t j && L.beq (joinOf L A (maskErase t j)) (joinOf L A t) then
        koszulSign (maskPos t j : Int) * mulBasisCoeff L A s r u
      else 0)
  rw [h1, h2, h3]
  by_cases htrans : L.cdim (joinOf L A s) + L.cdim (joinOf L A t) = L.cdim (joinOf L A (maskUnion s t))
  · have htrans_b : (L.cdim (joinOf L A s) + L.cdim (joinOf L A t) == L.cdim (joinOf L A (maskUnion s t))) = true :=
      beq_iff_eq.mpr htrans
    have hdisj : ∀ i, !(s i && t i) = true := disjoint_of_cdim_add_eq L A hpos s t htrans
    simp only [htrans_b, ite_true]
    unfold diffBasisCoeff
    rw [← finSum_smul, ← finSum_smul, ← finSum_add]
    apply finSum_congr
    intro i
    have hs_term :
        (if s i && L.beq (joinOf L A (maskErase s i)) (joinOf L A s) then
          koszulSign (maskPos s i : Int) * mulBasisCoeff L A (maskErase s i) t u
        else 0) =
        if s i && L.beq (joinOf L A (maskErase (maskUnion s t) i)) (joinOf L A (maskUnion s t)) &&
           maskEq (maskErase (maskUnion s t) i) u then
          koszulSign (maskInv s t : Int) * koszulSign (maskPos (maskUnion s t) i : Int)
        else 0 := by
      by_cases hsi : s i = true
      · have hti : t i = false := by
          have hd := hdisj i; cases h : t i <;> simp_all
        have her : maskUnion (maskErase s i) t = maskErase (maskUnion s t) i :=
          maskUnion_erase_left s t i hdisj hsi
        have heq_cond :
            (L.beq (joinOf L A (maskErase s i)) (joinOf L A s) &&
            (L.cdim (joinOf L A (maskErase s i)) + L.cdim (joinOf L A t) ==
              L.cdim (joinOf L A (maskUnion (maskErase s i) t)))) =
            L.beq (joinOf L A (maskUnion (maskErase s i) t)) (joinOf L A (maskUnion s t)) := by
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.and_eq_true, L.beq_iff, beq_iff_eq]
          constructor
          · rintro ⟨hjeq, _⟩
            rw [joinOf_union, joinOf_union, hjeq]
          · intro hjeq
            rw [her] at hjeq
            have hle1 : joinOf L A (maskErase s i) = joinOf L A s := by
              have hle_es : L.le (joinOf L A (maskErase s i)) (joinOf L A s) :=
                joinOf_mono L A (fun r hr => by
                  by_cases hri : r = i
                  · subst hri; simp [maskErase] at hr
                  · simp [maskErase, hri] at hr; exact hr)
              have hcd_le : L.cdim (joinOf L A (maskErase s i)) ≤ L.cdim (joinOf L A s) :=
                L.cdim_mono _ _ hle_es
              have hsub := cdim_join_le L (joinOf L A (maskErase s i)) (joinOf L A t)
              rw [← joinOf_union, her, hjeq] at hsub
              have hcd_ge : L.cdim (joinOf L A s) ≤ L.cdim (joinOf L A (maskErase s i)) := by omega
              by_contra hne
              have hlt := L.cdim_strict_mono _ _ hle_es hne
              omega
            refine ⟨hle1, ?_⟩
            rw [joinOf_union, hle1, ← joinOf_union, htrans]
        unfold mulBasisCoeff
        rw [← her]
        by_cases hm : maskEq (maskUnion (maskErase s i) t) u = true
        · simp only [hsi, hm, Bool.true_and, Bool.and_true]
          have h1' :
              (if L.beq (joinOf L A (maskErase s i)) (joinOf L A s) then
                koszulSign (maskPos s i : Int) *
                  if L.cdim (joinOf L A (maskErase s i)) + L.cdim (joinOf L A t) ==
                      L.cdim (joinOf L A (maskUnion (maskErase s i) t))
                  then koszulSign (maskInv (maskErase s i) t : Int)
                  else 0
              else 0) =
              if L.beq (joinOf L A (maskErase s i)) (joinOf L A s) &&
                 (L.cdim (joinOf L A (maskErase s i)) + L.cdim (joinOf L A t) ==
                    L.cdim (joinOf L A (maskUnion (maskErase s i) t))) then
                koszulSign (maskPos s i : Int) * koszulSign (maskInv (maskErase s i) t : Int)
              else 0 := by
            cases L.beq (joinOf L A (maskErase s i)) (joinOf L A s) <;>
              cases (L.cdim (joinOf L A (maskErase s i)) + L.cdim (joinOf L A t) ==
                L.cdim (joinOf L A (maskUnion (maskErase s i) t))) <;> simp
          rw [h1', heq_cond]
          split_ifs
          · rw [← koszulSign_add, ← koszulSign_add, maskInv_erase_left_mod s t i hdisj hsi]
          · rfl
        · have hmf : maskEq (maskUnion (maskErase s i) t) u = false := by
            cases h : maskEq (maskUnion (maskErase s i) t) u <;> simp_all
          simp [hsi, hmf]
      · have hsif : s i = false := by cases h : s i <;> simp_all
        simp [hsif]
    have ht_term :
        koszulSign (atomicDeg L A s) *
          (if t i && L.beq (joinOf L A (maskErase t i)) (joinOf L A t) then
            koszulSign (maskPos t i : Int) * mulBasisCoeff L A s (maskErase t i) u
          else 0) =
        if t i && L.beq (joinOf L A (maskErase (maskUnion s t) i)) (joinOf L A (maskUnion s t)) &&
           maskEq (maskErase (maskUnion s t) i) u then
          koszulSign (maskInv s t : Int) * koszulSign (maskPos (maskUnion s t) i : Int)
        else 0 := by
      by_cases hti : t i = true
      · have hsi : s i = false := by
          have hd := hdisj i; cases h : s i <;> simp_all
        have her : maskUnion s (maskErase t i) = maskErase (maskUnion s t) i :=
          maskUnion_erase_right s t i hdisj hti
        have heq_cond :
            (L.beq (joinOf L A (maskErase t i)) (joinOf L A t) &&
            (L.cdim (joinOf L A s) + L.cdim (joinOf L A (maskErase t i)) ==
              L.cdim (joinOf L A (maskUnion s (maskErase t i))))) =
            L.beq (joinOf L A (maskUnion s (maskErase t i))) (joinOf L A (maskUnion s t)) := by
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.and_eq_true, L.beq_iff, beq_iff_eq]
          constructor
          · rintro ⟨hjeq, _⟩
            rw [joinOf_union, joinOf_union, hjeq]
          · intro hjeq
            rw [her] at hjeq
            have hle1 : joinOf L A (maskErase t i) = joinOf L A t := by
              have hle_et : L.le (joinOf L A (maskErase t i)) (joinOf L A t) :=
                joinOf_mono L A (fun r hr => by
                  by_cases hri : r = i
                  · subst hri; simp [maskErase] at hr
                  · simp [maskErase, hri] at hr; exact hr)
              have hcd_le : L.cdim (joinOf L A (maskErase t i)) ≤ L.cdim (joinOf L A t) :=
                L.cdim_mono _ _ hle_et
              have hsub := cdim_join_le L (joinOf L A s) (joinOf L A (maskErase t i))
              rw [← joinOf_union, her, hjeq] at hsub
              have hcd_ge : L.cdim (joinOf L A t) ≤ L.cdim (joinOf L A (maskErase t i)) := by omega
              by_contra hne
              have hlt := L.cdim_strict_mono _ _ hle_et hne
              omega
            refine ⟨hle1, ?_⟩
            rw [joinOf_union, hle1, ← joinOf_union, htrans]
        unfold mulBasisCoeff
        rw [← her]
        by_cases hm : maskEq (maskUnion s (maskErase t i)) u = true
        · simp only [hti, hm, Bool.true_and, Bool.and_true]
          have h1' :
              koszulSign (atomicDeg L A s) *
                (if L.beq (joinOf L A (maskErase t i)) (joinOf L A t) then
                  koszulSign (maskPos t i : Int) *
                    if L.cdim (joinOf L A s) + L.cdim (joinOf L A (maskErase t i)) ==
                        L.cdim (joinOf L A (maskUnion s (maskErase t i)))
                    then koszulSign (maskInv s (maskErase t i) : Int)
                    else 0
                else 0) =
              if L.beq (joinOf L A (maskErase t i)) (joinOf L A t) &&
                 (L.cdim (joinOf L A s) + L.cdim (joinOf L A (maskErase t i)) ==
                    L.cdim (joinOf L A (maskUnion s (maskErase t i)))) then
                koszulSign (atomicDeg L A s) *
                  (koszulSign (maskPos t i : Int) * koszulSign (maskInv s (maskErase t i) : Int))
              else 0 := by
            cases L.beq (joinOf L A (maskErase t i)) (joinOf L A t) <;>
              cases (L.cdim (joinOf L A s) + L.cdim (joinOf L A (maskErase t i)) ==
                L.cdim (joinOf L A (maskUnion s (maskErase t i)))) <;> simp
          rw [h1', heq_cond]
          split_ifs
          · have hdeg : koszulSign (atomicDeg L A s) = koszulSign (maskCard s : Int) := by
              unfold atomicDeg
              rw [koszulSign_sub, koszulSign_two_mul, one_mul]
            rw [hdeg, ← koszulSign_add, ← koszulSign_add, ← koszulSign_add,
                maskInv_erase_right_mod s t i hdisj hti, add_assoc]
          · rfl
        · have hmf : maskEq (maskUnion s (maskErase t i)) u = false := by
            cases h : maskEq (maskUnion s (maskErase t i)) u <;> simp_all
          simp [hti, hmf]
      · have htif : t i = false := by cases h : t i <;> simp_all
        simp [htif]
    rw [hs_term, ht_term]
    by_cases hsi : s i = true
    · have hti : t i = false := by
        have hd := hdisj i; cases h : t i <;> simp_all
      simp [maskUnion, hsi, hti]
    · have hsif : s i = false := by cases h : s i <;> simp_all
      by_cases hti : t i = true
      · simp [maskUnion, hsif, hti]
      · have htif : t i = false := by cases h : t i <;> simp_all
        simp [maskUnion, hsif, htif]
  · have hsub : L.cdim (joinOf L A (maskUnion s t)) ≤ L.cdim (joinOf L A s) + L.cdim (joinOf L A t) := by
      rw [joinOf_union]; exact cdim_join_le L _ _
    have hlt : L.cdim (joinOf L A (maskUnion s t)) < L.cdim (joinOf L A s) + L.cdim (joinOf L A t) := by
      omega
    have htrans_f : (L.cdim (joinOf L A s) + L.cdim (joinOf L A t) == L.cdim (joinOf L A (maskUnion s t))) = false := by
      cases h : L.cdim (joinOf L A s) + L.cdim (joinOf L A t) == L.cdim (joinOf L A (maskUnion s t))
      · rfl
      · have := beq_iff_eq.mp h; omega
    rw [htrans_f]
    simp only [Bool.false_eq_true, ite_false]
    have hs1 : finSum k (fun i =>
        if s i && L.beq (joinOf L A (maskErase s i)) (joinOf L A s) then
          koszulSign (maskPos s i : Int) * mulBasisCoeff L A (maskErase s i) t u
        else 0) = 0 := by
      apply finSum_eq_zero
      intro i
      split_ifs with hc
      · rcases Bool.and_eq_true _ _ |>.mp hc with ⟨_, hbeq⟩
        have hjeq := (L.beq_iff _ _).mp hbeq
        have hle_u : L.le (joinOf L A (maskUnion (maskErase s i) t)) (joinOf L A (maskUnion s t)) :=
          joinOf_mono L A (fun r hr => by
            simp only [maskUnion, Bool.or_eq_true] at hr ⊢
            rcases hr with hr1 | hr2
            · left
              by_cases hri : r = i
              · subst hri; simp [maskErase] at hr1
              · simp [maskErase, hri] at hr1; exact hr1
            · right; exact hr2)
        have hcd_le := L.cdim_mono _ _ hle_u
        have hcf : (L.cdim (joinOf L A (maskErase s i)) + L.cdim (joinOf L A t) ==
            L.cdim (joinOf L A (maskUnion (maskErase s i) t))) = false := by
          cases hh : L.cdim (joinOf L A (maskErase s i)) + L.cdim (joinOf L A t) ==
              L.cdim (joinOf L A (maskUnion (maskErase s i) t))
          · rfl
          · have heq := beq_iff_eq.mp hh
            rw [hjeq] at heq
            omega
        simp [mulBasisCoeff, hcf]
      · rfl
    have hs2 : finSum k (fun j =>
        if t j && L.beq (joinOf L A (maskErase t j)) (joinOf L A t) then
          koszulSign (maskPos t j : Int) * mulBasisCoeff L A s (maskErase t j) u
        else 0) = 0 := by
      apply finSum_eq_zero
      intro j
      split_ifs with hc
      · rcases Bool.and_eq_true _ _ |>.mp hc with ⟨_, hbeq⟩
        have hjeq := (L.beq_iff _ _).mp hbeq
        have hle_u : L.le (joinOf L A (maskUnion s (maskErase t j))) (joinOf L A (maskUnion s t)) :=
          joinOf_mono L A (fun r hr => by
            simp only [maskUnion, Bool.or_eq_true] at hr ⊢
            rcases hr with hr1 | hr2
            · left; exact hr1
            · right
              by_cases hrj : r = j
              · subst hrj; simp [maskErase] at hr2
              · simp [maskErase, hrj] at hr2; exact hr2)
        have hcd_le := L.cdim_mono _ _ hle_u
        have hcf : (L.cdim (joinOf L A s) + L.cdim (joinOf L A (maskErase t j)) ==
            L.cdim (joinOf L A (maskUnion s (maskErase t j)))) = false := by
          cases hh : L.cdim (joinOf L A s) + L.cdim (joinOf L A (maskErase t j)) ==
              L.cdim (joinOf L A (maskUnion s (maskErase t j)))
          · rfl
          · have heq := beq_iff_eq.mp hh
            rw [hjeq] at heq
            omega
        simp [mulBasisCoeff, hcf]
      · rfl
    rw [hs1, hs2, mul_zero, add_zero]

theorem part2 :
    ∀ (L : SubspaceLattice) (k : Nat) (A : Fin k → L.Elem),
      (∀ i, 0 < L.cdim (A i)) →
      (∀ f : Cochain k, atomicDiff L A (atomicDiff L A f) = cochainZero k) ∧
      (∀ s t : Fin k → Bool,
        diffBasisCoeff L A s t ≠ 0 →
        joinOf L A t = joinOf L A s ∧ atomicDeg L A t = atomicDeg L A s + 1) ∧
      (∀ f : Cochain k,
        atomicMul L A (unitCochain k) f = f ∧ atomicMul L A f (unitCochain k) = f) ∧
      (∀ f g h : Cochain k,
        atomicMul L A (atomicMul L A f g) h = atomicMul L A f (atomicMul L A g h)) ∧
      (∀ s t : Fin k → Bool,
        atomicMul L A (basis s) (basis t) =
          cochainSmul (koszulSign (atomicDeg L A s * atomicDeg L A t))
            (atomicMul L A (basis t) (basis s))) ∧
      (∀ s t : Fin k → Bool,
        atomicDiff L A (atomicMul L A (basis s) (basis t)) =
          cochainAdd
            (atomicMul L A (atomicDiff L A (basis s)) (basis t))
            (cochainSmul (koszulSign (atomicDeg L A s))
              (atomicMul L A (basis s) (atomicDiff L A (basis t))))) ∧
      (∀ s : Fin k → Bool,
        (∀ i, L.cdim (A i) = 1) →
        L.cdim (joinOf L A s) = maskCard s →
        atomicDiff L A (basis s) = cochainZero k) ∧
      (∀ s : Fin k → Bool,
        (∀ i, s i = true → joinOf L A (maskErase s i) = joinOf L A s) →
        atomicDiff L A (basis s) = osBoundary s) := by
  intro L k A hpos
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f
    funext u
    unfold atomicDiff cochainZero
    have h1 : ∀ t, maskSum k (fun s => f s * diffBasisCoeff L A s t) * diffBasisCoeff L A t u =
        maskSum k (fun s => f s * (diffBasisCoeff L A s t * diffBasisCoeff L A t u)) := by
      intro t
      rw [← maskSum_mul_right]
      apply maskSum_congr
      intro s; ring
    rw [maskSum_congr h1, maskSum_comm]
    apply maskSum_eq_zero
    intro s
    rw [maskSum_smul, diff_diff_basis, mul_zero]
  · intro s t hne
    rcases diffBasisCoeff_eq_zero_of_ne A s t hne with ⟨i, hsi, hjoin, her⟩
    subst her
    refine ⟨hjoin, ?_⟩
    unfold atomicDeg
    rw [hjoin]
    have hcard := maskCard_erase s i hsi
    omega
  · intro f
    constructor
    · funext u
      unfold atomicMul unitCochain basis
      have hin : ∀ s, maskSum k (fun t =>
          (if maskEq (fun _ => false) s then (1 : Int) else 0) * f t * mulBasisCoeff L A s t u) =
          if maskEq (fun _ => false) s then
            maskSum k (fun t => f t * mulBasisCoeff L A s t u)
          else 0 := by
        intro s
        by_cases hs : maskEq (fun _ => false) s = true
        · simp only [hs, ite_true, one_mul]
        · have hsf : maskEq (fun _ => false) s = false := by
            cases h : maskEq (fun _ => false) s <;> simp_all
          simp only [hsf]
          exact maskSum_eq_zero _ (fun t => by simp)
      rw [maskSum_congr hin, maskSum_ite_eq (fun _ => false)]
      have hterm : ∀ t, f t * mulBasisCoeff L A (fun _ => false) t u =
          if maskEq t u then f t else 0 := by
        intro t
        unfold mulBasisCoeff
        rw [joinOf_empty, L.cdim_bot, zero_add, maskUnion_empty_left, maskInv_empty_left]
        simp [koszulSign_zero]
      rw [maskSum_congr hterm]
      exact maskSum_ite_eq_right u f
    · funext u
      unfold atomicMul unitCochain basis
      have hin : ∀ s, maskSum k (fun t =>
          f s * (if maskEq (fun _ => false) t then (1 : Int) else 0) * mulBasisCoeff L A s t u) =
          f s * mulBasisCoeff L A s (fun _ => false) u := by
        intro s
        have ht : ∀ t, f s * (if maskEq (fun _ => false) t then (1 : Int) else 0) * mulBasisCoeff L A s t u =
            if maskEq (fun _ => false) t then f s * mulBasisCoeff L A s t u else 0 := by
          intro t; split_ifs <;> ring
        rw [maskSum_congr ht]
        exact maskSum_ite_eq (fun _ => false) (fun t => f s * mulBasisCoeff L A s t u)
      rw [maskSum_congr hin]
      have hterm : ∀ s, f s * mulBasisCoeff L A s (fun _ => false) u =
          if maskEq s u then f s else 0 := by
        intro s
        unfold mulBasisCoeff
        rw [joinOf_empty, L.cdim_bot, add_zero, maskUnion_empty_right, maskInv_empty_right]
        simp [koszulSign_zero]
      rw [maskSum_congr hterm]
      exact maskSum_ite_eq_right u f
  · intro f g h
    funext w
    unfold atomicMul
    have hlhs1 : ∀ u, maskSum k (fun s => maskSum k (fun t => f s * g t * mulBasisCoeff L A s t u)) *
        maskSum k (fun v => h v * mulBasisCoeff L A u v w) =
        maskSum k (fun s => maskSum k (fun t => maskSum k (fun v =>
          f s * g t * h v * (mulBasisCoeff L A s t u * mulBasisCoeff L A u v w)))) := by
      intro u
      rw [← maskSum_mul_right]
      apply maskSum_congr; intro s
      rw [← maskSum_mul_right]
      apply maskSum_congr; intro t
      rw [← maskSum_smul]
      apply maskSum_congr; intro v
      ring
    have hlhs2 : maskSum k (fun u =>
        (maskSum k (fun s => maskSum k (fun t => f s * g t * mulBasisCoeff L A s t u))) *
        (maskSum k (fun v => h v * mulBasisCoeff L A u v w))) =
        maskSum k (fun u => maskSum k (fun v =>
          (maskSum k (fun s => maskSum k (fun t => f s * g t * mulBasisCoeff L A s t u))) *
          h v * mulBasisCoeff L A u v w)) := by
      apply maskSum_congr; intro u
      rw [← maskSum_smul]
      apply maskSum_congr; intro v
      ring
    rw [← hlhs2]
    rw [maskSum_congr hlhs1]
    have hrhs1 : ∀ s, maskSum k (fun u =>
        f s * maskSum k (fun t => maskSum k (fun v => g t * h v * mulBasisCoeff L A t v u)) *
        mulBasisCoeff L A s u w) =
        maskSum k (fun t => maskSum k (fun v => maskSum k (fun u =>
          f s * g t * h v * (mulBasisCoeff L A s u w * mulBasisCoeff L A t v u)))) := by
      intro s
      have hin : ∀ u, f s * maskSum k (fun t => maskSum k (fun v => g t * h v * mulBasisCoeff L A t v u)) *
          mulBasisCoeff L A s u w =
          maskSum k (fun t => maskSum k (fun v =>
            f s * g t * h v * (mulBasisCoeff L A s u w * mulBasisCoeff L A t v u))) := by
        intro u
        have hre : f s * (maskSum k fun t => maskSum k fun v => g t * h v * mulBasisCoeff L A t v u) *
            mulBasisCoeff L A s u w =
            (f s * mulBasisCoeff L A s u w) *
              maskSum k (fun t => maskSum k fun v => g t * h v * mulBasisCoeff L A t v u) := by ring
        rw [hre, ← maskSum_smul]
        apply maskSum_congr; intro t
        rw [← maskSum_smul]
        apply maskSum_congr; intro v
        ring
      rw [maskSum_congr hin, maskSum_comm]
      apply maskSum_congr; intro t
      rw [maskSum_comm]
    rw [maskSum_congr hrhs1]
    rw [maskSum_comm]
    apply maskSum_congr; intro s
    rw [maskSum_comm]
    apply maskSum_congr; intro t
    rw [maskSum_comm]
    apply maskSum_congr; intro v
    rw [maskSum_smul, maskSum_smul, mul_assoc_basis A hpos s t v w]
  · intro s t
    funext u
    rw [atomicMul_basis, atomicMul_basis]
    simp only [cochainSmul, mulBasisCoeff]
    rw [maskUnion_comm t s]
    by_cases htrans : L.cdim (joinOf L A s) + L.cdim (joinOf L A t) = L.cdim (joinOf L A (maskUnion s t))
    · have h1 : (L.cdim (joinOf L A s) + L.cdim (joinOf L A t) == L.cdim (joinOf L A (maskUnion s t))) = true :=
        beq_iff_eq.mpr htrans
      have h2 : (L.cdim (joinOf L A t) + L.cdim (joinOf L A s) == L.cdim (joinOf L A (maskUnion s t))) = true :=
        beq_iff_eq.mpr (by omega)
      have hdisj : ∀ i, !(s i && t i) = true := disjoint_of_cdim_add_eq L A hpos s t htrans
      simp only [h1, h2, Bool.true_and]
      split_ifs
      · have hsign_deg : koszulSign (atomicDeg L A s * atomicDeg L A t) =
            koszulSign ((maskCard s : Int) * (maskCard t : Int)) := by
          unfold atomicDeg
          have hmod1 : (2 * (L.cdim (joinOf L A s) : Int) - (maskCard s : Int)) % 2 =
              ((maskCard s : Int)) % 2 := by omega
          have hmod2 : (2 * (L.cdim (joinOf L A t) : Int) - (maskCard t : Int)) % 2 =
              ((maskCard t : Int)) % 2 := by omega
          rw [koszulSign_mul, koszulSign_mul, hmod1, hmod2]
        rw [hsign_deg, ← maskInv_add_symm s t hdisj, koszulSign_add, mul_assoc,
            koszulSign_mul_self, mul_one]
      · ring
    · have h1 : (L.cdim (joinOf L A s) + L.cdim (joinOf L A t) == L.cdim (joinOf L A (maskUnion s t))) = false := by
        cases h : L.cdim (joinOf L A s) + L.cdim (joinOf L A t) == L.cdim (joinOf L A (maskUnion s t))
        · rfl
        · exfalso; exact htrans (beq_iff_eq.mp h)
      have h2 : (L.cdim (joinOf L A t) + L.cdim (joinOf L A s) == L.cdim (joinOf L A (maskUnion s t))) = false := by
        cases h : L.cdim (joinOf L A t) + L.cdim (joinOf L A s) == L.cdim (joinOf L A (maskUnion s t))
        · rfl
        · exfalso; exact htrans (by have := beq_iff_eq.mp h; omega)
      simp [h1, h2]
  · intro s t
    exact leibniz_basis A hpos s t
  · intro s h1 hcard
    rw [atomicDiff_basis]
    funext t
    unfold diffBasisCoeff cochainZero
    apply finSum_eq_zero
    intro i
    by_cases hsi : s i = true
    · have hne : L.beq (joinOf L A (maskErase s i)) (joinOf L A s) = false := by
        cases hb : L.beq (joinOf L A (maskErase s i)) (joinOf L A s)
        · rfl
        · exfalso
          have heq := (L.beq_iff _ _).mp hb
          have hle := cdim_joinOf_le_card L A h1 (maskErase s i)
          have hce := maskCard_erase s i hsi
          rw [heq, hcard] at hle
          omega
      simp [hsi, hne]
    · have hsif : s i = false := by cases h : s i <;> simp_all
      simp [hsif]
  · intro s hcirc
    rw [atomicDiff_basis]
    funext t
    unfold diffBasisCoeff osBoundary
    apply finSum_congr
    intro i
    by_cases hsi : s i = true
    · have hbeq : L.beq (joinOf L A (maskErase s i)) (joinOf L A s) = true :=
        (L.beq_iff _ _).mpr (hcirc i hsi)
      simp [hsi, hbeq]
    · have hsif : s i = false := by cases h : s i <;> simp_all
      simp [hsif]

end AtomicCDGA

/-! ### Part III: Concrete mixed-codimension arrangement in C^3 -/

def mixL : SubspaceLattice where
  Elem := Fin 5
  beq := fun x y => x == y
  beq_iff := by intro x y; simp
  le := fun x y => mixLe x y = true
  join := mixJoin
  meet := mixMeet
  bot := 0
  cdim := mixCdim
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide
  bot_le := by decide
  le_join_left := by decide
  le_join_right := by decide
  join_le := by decide
  meet_le_left := by decide
  meet_le_right := by decide
  le_meet := by decide
  cdim_bot := rfl
  cdim_mono := by decide
  cdim_strict_mono := by decide
  cdim_submod := by decide

def mixP : FinPoset 5 where
  le := mixLe
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide

def mixMu (x y : Fin 5) : Int :=
  if x == y then 1
  else if x == 0 && (y == 1 || y == 2 || y == 3) then -1
  else if x == 0 && y == 4 then 2
  else if (x == 1 || x == 2 || x == 3) && y == 4 then -1
  else 0

lemma cochain3_ext (f g : Cochain 3)
    (h : ∀ b0 b1 b2 : Bool, f (mask3 b0 b1 b2) = g (mask3 b0 b1 b2)) : f = g := by
  funext s
  have hs : s = mask3 (s 0) (s 1) (s 2) := by
    funext i
    fin_cases i <;> rfl
  rw [hs]
  exact h (s 0) (s 1) (s 2)

theorem part3 :
    ∃ (L : SubspaceLattice) (P : FinPoset 5) (mu : Fin 5 → Fin 5 → Int),
      (∃ (h : L.Elem = Fin 5),
        let cast : Fin 5 → L.Elem := fun x => h.symm.rec x
        let A : Fin 3 → L.Elem := fun i => cast (mixArr i)
        (∀ x, L.cdim (cast x) = mixCdim x) ∧
        (∀ x y, L.join (cast x) (cast y) = cast (mixJoin x y)) ∧
        (∀ x y, L.meet (cast x) (cast y) = cast (mixMeet x y)) ∧
        atomicDeg L A (mask3 true false false) = 1 ∧
        atomicDeg L A (mask3 false true false) = 3 ∧
        atomicDeg L A (mask3 false false true) = 3 ∧
        atomicDeg L A (mask3 true true false) = 4 ∧
        atomicDeg L A (mask3 true false true) = 4 ∧
        atomicDeg L A (mask3 false true true) = 4 ∧
        atomicDeg L A (mask3 true true true) = 3 ∧
        atomicDiff L A (basis (mask3 true false false)) = cochainZero 3 ∧
        atomicDiff L A (basis (mask3 false true false)) = cochainZero 3 ∧
        atomicDiff L A (basis (mask3 false false true)) = cochainZero 3 ∧
        atomicDiff L A (basis (mask3 true true false)) = cochainZero 3 ∧
        atomicDiff L A (basis (mask3 true false true)) = cochainZero 3 ∧
        atomicDiff L A (basis (mask3 false true true)) = cochainZero 3 ∧
        atomicMul L A (basis (mask3 true false false)) (basis (mask3 false true false)) =
          basis (mask3 true true false) ∧
        atomicMul L A (basis (mask3 true false false)) (basis (mask3 false false true)) =
          basis (mask3 true false true) ∧
        atomicMul L A (basis (mask3 false true false)) (basis (mask3 false false true)) =
          cochainZero 3 ∧
        atomicDiff L A (basis (mask3 true true true)) =
          cochainAdd (basis (mask3 false true true))
            (cochainAdd (cochainSmul (-1) (basis (mask3 true false true)))
              (basis (mask3 true true false)))) ∧
      P.le = mixLe ∧
      IsMobius P mu ∧
      mu 0 0 = 1 ∧ mu 0 1 = -1 ∧ mu 0 2 = -1 ∧ mu 0 3 = -1 ∧ mu 0 4 = 2 ∧
      gmEulerChar (fun x => 2 * mixCdim x) mu 0 = 0 := by
  refine ⟨mixL, mixP, mixMu, ?_, rfl, ?_, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · refine ⟨rfl, ?_⟩
    refine ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (apply cochain3_ext; decide)
  · refine ⟨by decide, by decide, by decide⟩
  · decide

end OMA.P_mo_373040

theorem OMA.solution : type_of% @OMA.S_mo_373040.main := by
  exact ⟨OMA.P_mo_373040.part1, OMA.P_mo_373040.part2, OMA.P_mo_373040.part3⟩
