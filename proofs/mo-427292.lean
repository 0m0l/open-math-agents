import OMAStatements.S_mo_427292

/- The pairing and alternating-cycle counts give the Stirling factor. -/
namespace MO427292

open Filter Topology Finset
open scoped Nat

def pairCount (n : ℕ) : ℕ := ∏ i ∈ range n, (2 * i + 1)

def cycleCount (n : ℕ) : ℕ := 2 ^ (n - 1) * (n - 1)!

theorem pairCount_succ (n : ℕ) : pairCount (n + 1) = pairCount n * (2 * n + 1) := by
  unfold pairCount
  rw [prod_range_succ]

theorem pairCount_pos (n : ℕ) : 0 < pairCount n := by
  unfold pairCount
  exact prod_pos fun _ _ => by positivity

theorem cycleCount_succ {n : ℕ} (hn : n ≠ 0) :
    cycleCount (n+1) = cycleCount n * (2*n) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  simp [cycleCount, pow_succ, Nat.factorial_succ]
  ring

theorem pairCount_factorial (n : ℕ) : pairCount n * 2 ^ n * n ! = (2*n)! := by
  induction n with
  | zero => simp [pairCount]
  | succ n ih =>
    rw [pairCount_succ, pow_succ, Nat.factorial_succ, show 2*(n+1)= 2*n+1+1 by omega,
      Nat.factorial_succ, Nat.factorial_succ, ← ih]
    ring

theorem cycleCount_factorial {n : ℕ} (hn : n ≠ 0) : cycleCount n * (2*n) = 2 ^ n * n ! := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  simp [cycleCount, pow_succ, Nat.factorial_succ]
  ring

noncomputable def binomWeight (n : ℕ) : ℝ := (pairCount n : ℝ) / (2^n * (n ! : ℕ))

theorem binomWeight_eq (n : ℕ) :
    binomWeight n = ((2*n)! : ℕ) / (2^(2*n) * ((n ! : ℕ) : ℝ)^2) := by
  have h := congrArg (fun k : ℕ => (k : ℝ)) (pairCount_factorial n)
  push_cast at h
  have hpow : (2:ℝ)^(2*n) = (2^n)^2 := by rw [mul_comm, pow_mul]
  rw [← h, binomWeight, hpow]
  field_simp

private theorem scaled_binomWeight_eq {n : ℕ} (hn : n ≠ 0) :
    Real.sqrt (n : ℝ) * binomWeight n =
      Stirling.stirlingSeq (2*n) / Stirling.stirlingSeq n ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn'
  have hsq := Real.sq_sqrt hn'.le
  rw [binomWeight_eq, Stirling.stirlingSeq, Stirling.stirlingSeq]
  push_cast
  have hmul : 2 * (2 * (n : ℝ)) = 4 * n := by ring
  have h₂ : 2 * (n : ℝ) / Real.exp 1 = 2 * ((n : ℝ) / Real.exp 1) := by ring
  have h₄ : Real.sqrt (4 * (n : ℝ)) = 2 * Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
  rw [hmul, h₄, h₂, mul_pow, div_pow (↑(n !) : ℝ), mul_pow, Real.sq_sqrt (by positivity),
    ← pow_mul, show n*2 = 2*n by omega]
  have hfac : (0 : ℝ) < (n ! : ℕ) := by exact_mod_cast Nat.factorial_pos n
  have hnr : (n : ℝ) / Real.exp 1 ≠ 0 := by positivity
  field_simp
  linear_combination hsq

theorem tendsto_scaled_binomWeight :
    Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * binomWeight n) atTop
      (𝓝 ((Real.sqrt Real.pi)⁻¹)) := by
  have hdouble : Tendsto (fun n : ℕ => 2*n) atTop atTop := by
    exact tendsto_atTop_mono (fun n => by change n ≤ 2*n; omega) tendsto_id
  have hs := Stirling.tendsto_stirlingSeq_sqrt_pi
  have hs' : (Real.sqrt Real.pi)^2 ≠ 0 := by positivity
  have ht := (hs.comp hdouble).div (hs.pow 2) hs'
  have hp : Real.sqrt Real.pi / (Real.sqrt Real.pi)^2 = (Real.sqrt Real.pi)⁻¹ := by
    have : Real.sqrt Real.pi ≠ 0 := by positivity
    field_simp
  rw [hp] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (scaled_binomWeight_eq (by omega : n ≠ 0)).symm

noncomputable def factor (n : ℕ) : ℝ :=
  Real.sqrt (3 * n) * (2 ^ (2*n) * (cycleCount n : ℝ) * (pairCount n : ℝ) / pairCount (2*n))

theorem factor_eq {n : ℕ} (hn : n ≠ 0) :
    factor n = Real.sqrt 6 / (2 * (Real.sqrt ((2*n : ℕ) : ℝ) * binomWeight (2*n))) := by
  have hpair : (0 : ℝ) < pairCount (2*n) := by exact_mod_cast pairCount_pos (2*n)
  have hcycle := congrArg (fun k : ℕ => (k : ℝ)) (cycleCount_factorial hn)
  have hpn := congrArg (fun k : ℕ => (k : ℝ)) (pairCount_factorial n)
  push_cast at hcycle hpn
  have he : (cycleCount n : ℝ) * pairCount n * (2 * n) = ((2*n)! : ℕ) := by
    rw [mul_assoc, mul_comm (pairCount n : ℝ), ← mul_assoc, hcycle, ← hpn]
    ring
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hs' : Real.sqrt (3 * n) * Real.sqrt (2 * n) = Real.sqrt 6 * n := by
    rw [← Real.sqrt_mul (by positivity), show (3*(n : ℝ)) * (2*n) = 6 * (n^2) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq hn'.le]
  unfold factor binomWeight
  push_cast
  have hfac : (0 : ℝ) < ((2*n)! : ℕ) := by exact_mod_cast Nat.factorial_pos (2*n)
  field_simp
  rw [← he]
  rw [mul_comm (n : ℝ) 2]
  linear_combination (2 : ℝ) * (cycleCount n : ℝ) * (pairCount n : ℝ) * hs'

theorem tendsto_factor : Tendsto factor atTop (𝓝 (Real.sqrt 6 * Real.sqrt Real.pi / 2)) := by
  have hdouble : Tendsto (fun n : ℕ => 2*n) atTop atTop := by
    exact tendsto_atTop_mono (fun n => by change n ≤ 2*n; omega) tendsto_id
  have hb := tendsto_scaled_binomWeight.comp hdouble
  have hden : (2 : ℝ) * (Real.sqrt Real.pi)⁻¹ ≠ 0 := by positivity
  have ht := (tendsto_const_nhds (x := Real.sqrt 6)).div
    ((tendsto_const_nhds (x := (2 : ℝ))).mul hb) hden
  have hlim : Real.sqrt 6 / (2 * (Real.sqrt Real.pi)⁻¹) =
      Real.sqrt 6 * Real.sqrt Real.pi / 2 := by
    have : Real.sqrt Real.pi ≠ 0 := by positivity
    field_simp
  rw [hlim] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (factor_eq (by omega : n ≠ 0)).symm

end MO427292

/- A pairing is a fixed-point-free involution, with contraction obtained by shortcutting a removed pair. -/
namespace MO427292

open scoped Classical

structure Pairing (α : Type*) where
  mate : α → α
  involutive : Function.Involutive mate
  ne (x : α) : mate x ≠ x

namespace Pairing

variable {α β : Type*}

instance : CoeFun (Pairing α) (fun _ => α → α) := ⟨mate⟩

theorem ext {a b : Pairing α} (h : ∀ x, a x = b x) : a = b := by
  cases a
  cases b
  congr
  exact funext h

@[simp] theorem twice (a : Pairing α) (x : α) : a (a x) = x := a.involutive x

theorem inj (a : Pairing α) : Function.Injective a := a.involutive.injective

theorem apply_eq_iff (a : Pairing α) {x y : α} : a x = y ↔ a y = x := by
  constructor <;> rintro rfl <;> simp

instance [Finite α] : Finite (Pairing α) :=
  Finite.of_injective mate (fun _ _ h => ext (congrFun h))

noncomputable instance [Finite α] : Fintype (Pairing α) := Fintype.ofFinite _

def relabel (e : α ≃ β) (a : Pairing α) : Pairing β where
  mate x := e (a (e.symm x))
  involutive x := by simp
  ne x h := a.ne _ (e.injective (h.trans (e.apply_symm_apply x).symm))

@[simp] theorem relabel_apply (e : α ≃ β) (a : Pairing α) (x : α) :
    relabel e a (e x) = e (a x) := by simp [relabel]

def congr (e : α ≃ β) : Pairing α ≃ Pairing β where
  toFun := relabel e
  invFun := relabel e.symm
  left_inv a := ext fun x => by
    simp [relabel]
  right_inv b := ext fun x => by
    simp [relabel]

def Together (a b : Pairing α) : Prop :=
  ∀ f : α → Bool, (∀ x, f (a x) = f x) → (∀ x, f (b x) = f x) → ∀ x y, f x = f y

theorem together_comm {a b : Pairing α} : a.Together b ↔ b.Together a := by
  constructor <;> exact fun h f ha hb => h f hb ha

theorem together_relabel (e : α ≃ β) (a b : Pairing α) :
    (a.relabel e).Together (b.relabel e) ↔ a.Together b := by
  constructor
  · intro h f hu hv x y
    simpa using h (f ∘ e.symm)
      (fun z => by obtain ⟨z, rfl⟩ := e.surjective z; simpa using hu z)
      (fun z => by obtain ⟨z, rfl⟩ := e.surjective z; simpa using hv z) (e x) (e y)
  · intro h f hu hv x y
    simpa using h (f ∘ e)
      (fun z => by simpa using hu (e z))
      (fun z => by simpa using hv (e z)) (e.symm x) (e.symm y)

abbrev Rest (x y : α) := {z : α // z ≠ x ∧ z ≠ y}

noncomputable def shortcut (a : Pairing α) (x y z : α) : α :=
  if a z = x then a y else if a z = y then a x else a z

theorem shortcut_mem (a : Pairing α) {x y z : α} (hz : z ≠ x ∧ z ≠ y) :
    a.shortcut x y z ≠ x ∧ a.shortcut x y z ≠ y := by
  unfold shortcut
  split_ifs with h h'
  · exact ⟨fun t => hz.2 (a.inj (h.trans t.symm)),
      a.ne y⟩
  · exact ⟨a.ne x, fun t => hz.1 (a.inj (h'.trans t.symm))⟩
  · exact ⟨h, h'⟩

noncomputable def remove (a : Pairing α) (x y : α) (hxy : x ≠ y) : Pairing (Rest x y) where
  mate z := ⟨a.shortcut x y z, a.shortcut_mem z.2⟩
  involutive z := by
    apply Subtype.ext
    change a.shortcut x y (a.shortcut x y z) = z.val
    by_cases h : a z = x
    · have he : a x = z.val := a.apply_eq_iff.mp h
      simp [shortcut, h, he, hxy.symm]
    by_cases h' : a z = y
    · have he : a y = z.val := a.apply_eq_iff.mp h'
      simp [shortcut, h', he, hxy.symm]
    · simp [shortcut, h, h', z.2.1, z.2.2]
  ne z hz := by
    have he := congrArg Subtype.val hz
    change a.shortcut x y z = z.val at he
    unfold shortcut at he
    split_ifs at he with h h'
    · exact hxy (h.symm.trans (a.apply_eq_iff.mp he))
    · exact hxy ((a.apply_eq_iff.mp he).symm.trans h')
    · exact a.ne _ he

@[simp] theorem remove_val (a : Pairing α) (x y : α) (hxy : x ≠ y) (z : Rest x y) :
    ((a.remove x y hxy) z).val = a.shortcut x y z := rfl

theorem shortcut_of_ne (a : Pairing α) {x y z : α} (hx : a z ≠ x) (hy : a z ≠ y) :
    a.shortcut x y z = a z := by simp [shortcut, hx, hy]

theorem remove_val_of_pair (a : Pairing α) {x y : α} (hxy : x ≠ y) (h : a x = y) (z : Rest x y) :
    ((a.remove x y hxy) z).val = a z := by
  have h' := a.apply_eq_iff.mp h
  simp [shortcut, show a z ≠ x from fun he => z.2.2 (a.inj (he.trans h'.symm)),
    show a z ≠ y from fun he => z.2.1 (a.inj (he.trans h.symm))]

noncomputable def put (x y : α) (hxy : x ≠ y) (a : Pairing (Rest x y)) : Pairing α where
  mate z := if hx : z = x then y else if hy : z = y then x else (a ⟨z, hx, hy⟩).val
  involutive z := by
    by_cases hx : z = x
    · simp [hx, hxy.symm]
    by_cases hy : z = y
    · simp [hy, hxy.symm]
    · have hx' := (a ⟨z, hx, hy⟩).2.1
      have hy' := (a ⟨z, hx, hy⟩).2.2
      simp [hx, hy, hx', hy']
  ne z := by
    by_cases hx : z = x
    · simpa [hx] using hxy.symm
    by_cases hy : z = y
    · simpa [hy, hxy.symm] using hxy
    · simp [hx, hy]
      exact fun h => a.ne ⟨z, hx, hy⟩ (Subtype.ext h)

@[simp] theorem put_x (x y : α) (hxy : x ≠ y) (a : Pairing (Rest x y)) :
    put x y hxy a x = y := by simp [put]

@[simp] theorem put_y (x y : α) (hxy : x ≠ y) (a : Pairing (Rest x y)) :
    put x y hxy a y = x := (put x y hxy a).apply_eq_iff.mp (put_x x y hxy a)

@[simp] theorem put_rest {x y : α} (hxy : x ≠ y) (a : Pairing (Rest x y)) (z : Rest x y) :
    put x y hxy a z = a z := by simp [put, z.2.1, z.2.2]

@[simp] theorem remove_put (x y : α) (hxy : x ≠ y) (a : Pairing (Rest x y)) :
    (put x y hxy a).remove x y hxy = a := by
  apply ext
  intro z
  apply Subtype.ext
  rw [remove_val_of_pair _ hxy (put_x x y hxy a), put_rest]

theorem put_remove (a : Pairing α) {x y : α} (hxy : x ≠ y) (h : a x = y) :
    put x y hxy (a.remove x y hxy) = a := by
  apply ext
  intro z
  by_cases hx : z = x
  · rw [hx, put_x, h]
  by_cases hy : z = y
  · rw [hy, put_y, a.apply_eq_iff.mp h]
  · exact (put_rest _ _ ⟨z, hx, hy⟩).trans (remove_val_of_pair a hxy h _)

noncomputable def mateEquiv (x : α) :
    Pairing α ≃ Σ y : {y : α // x ≠ y}, Pairing (Rest x y.val) where
  toFun a := ⟨⟨a x, (a.ne x).symm⟩, a.remove x (a x) (a.ne x).symm⟩
  invFun t := put x t.1 t.1.2 t.2
  left_inv a := put_remove a _ rfl
  right_inv := by
    rintro ⟨⟨y, hy⟩, a⟩
    dsimp only
    have h := put_x x y hy a
    generalize he : put x y hy a = b
    rw [he] at h
    subst y
    congr 1
    exact (congrArg (fun a' : Pairing α => a'.remove x (b x) hy) he.symm).trans
      (remove_put _ _ _ _)

theorem card_rest [Fintype α] {x y : α} (hxy : x ≠ y) :
    Fintype.card (Rest x y) = Fintype.card α - 2 := by
  have h := Fintype.card_subtype_compl (fun z : α => z = x ∨ z = y)
  rw [Fintype.card_subtype_eq_or_eq_of_ne hxy] at h
  exact (Fintype.card_congr
    (Equiv.subtypeEquivRight fun _ => not_or.symm)).trans h

noncomputable def splice {x y : α} (hxy : x ≠ y) (a : Pairing (Rest x y)) (z : Rest x y) :
    Pairing α :=
  (put x y hxy a).relabel (Equiv.swap y z)

theorem relabel_def (e : α ≃ β) (a : Pairing α) (z : β) :
    a.relabel e z = e (a (e.symm z)) := rfl

@[simp] theorem splice_x {x y : α} (hxy : x ≠ y) (a : Pairing (Rest x y)) (z : Rest x y) :
    splice hxy a z x = z := by
  rw [splice, relabel_def, Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hxy z.2.1.symm,
    put_x, Equiv.swap_apply_left]

@[simp] theorem splice_y {x y : α} (hxy : x ≠ y) (a : Pairing (Rest x y)) (z : Rest x y) :
    splice hxy a z y = a z := by
  rw [splice, relabel_def, Equiv.symm_swap, Equiv.swap_apply_left, put_rest]
  exact Equiv.swap_apply_of_ne_of_ne (a z).2.2 (fun h => a.ne z (Subtype.ext h))

theorem splice_other {x y : α} (hxy : x ≠ y) (a : Pairing (Rest x y)) {z w : Rest x y}
    (hw : w ≠ z) (hw' : w ≠ a z) :
    splice hxy a z w = a w := by
  rw [splice, relabel_def, Equiv.symm_swap,
    Equiv.swap_apply_of_ne_of_ne w.2.2 (fun h => hw (Subtype.ext h)), put_rest]
  exact Equiv.swap_apply_of_ne_of_ne (a w).2.2
    (fun h => hw' (a.apply_eq_iff.mp (Subtype.ext h)).symm)

@[simp] theorem remove_splice {x y : α} (hxy : x ≠ y) (a : Pairing (Rest x y)) (z : Rest x y) :
    (splice hxy a z).remove x y hxy = a := by
  apply ext
  intro w
  apply Subtype.ext
  rw [remove_val]
  by_cases h : w = z
  · subst w
    simp [shortcut, (splice hxy a z).apply_eq_iff.mp (splice_x hxy a z)]
  by_cases h' : w = a z
  · subst w
    have he := (splice hxy a z).apply_eq_iff.mp (splice_y hxy a z)
    simp [shortcut, he, hxy.symm]
  · rw [shortcut, splice_other hxy a h h']
    simp [(a w).2.1, (a w).2.2]

theorem splice_remove (a : Pairing α) {x y : α} (hxy : x ≠ y) (h : a x ≠ y) :
    splice hxy (a.remove x y hxy) ⟨a x, a.ne x, h⟩ = a := by
  have hy : a y ≠ x := fun he => h (a.apply_eq_iff.mp he)
  let z : Rest x y := ⟨a x, a.ne x, h⟩
  have hz : ((a.remove x y hxy) z).val = a y := by
    change a.shortcut x y (a x) = a y
    simp [shortcut]
  apply ext
  intro w
  by_cases hx' : w = x
  · subst w
    exact splice_x _ _ _
  by_cases hy' : w = y
  · subst w
    rw [splice_y, hz]
  by_cases hx'' : w = a x
  · subst w
    rw [(splice hxy (a.remove x y hxy) z).apply_eq_iff.mp (splice_x _ _ _), twice]
  by_cases hy'' : w = a y
  · subst w
    have he := splice_y hxy (a.remove x y hxy) z
    rw [hz] at he
    rw [(splice hxy (a.remove x y hxy) z).apply_eq_iff.mp he, twice]
  · let t : Rest x y := ⟨w, hx', hy'⟩
    change splice hxy (a.remove x y hxy) z t = a w
    rw [splice_other hxy _ (fun ht => hx'' (congrArg Subtype.val ht))
      (fun ht => hy'' ((congrArg Subtype.val ht).trans hz)), remove_val]
    exact a.shortcut_of_ne (fun e => hx'' (a.apply_eq_iff.mp e).symm)
      (fun e => hy'' (a.apply_eq_iff.mp e).symm)

noncomputable def expansionEquiv {x y : α} (hxy : x ≠ y) :
    Pairing α ≃ Option (Rest x y) × Pairing (Rest x y) where
  toFun a := ⟨if h : a x = y then none else some ⟨a x, a.ne x, h⟩, a.remove x y hxy⟩
  invFun ab := ab.1.elim (put x y hxy ab.2) (splice hxy ab.2)
  left_inv a := by
    dsimp only
    split_ifs with h
    · exact put_remove a hxy h
    · exact splice_remove a hxy h
  right_inv := by
    rintro ⟨_ | z, a⟩
    · simp
    · simp [z.2.2]

theorem together_of_isolated_pair (a b : Pairing α) {x y : α} (ha : a x = y)
    (hb : b x = y) (h : a.Together b) (z : α) : z = x ∨ z = y := by
  have aux (p : Pairing α) (hp : p x = y) (t : α) :
      p t = x ∨ p t = y ↔ t = x ∨ t = y := by
    rw [p.apply_eq_iff (x := t) (y := x), p.apply_eq_iff (x := t) (y := y),
      hp, p.apply_eq_iff.mp hp]
    tauto
  have he := h (fun t => decide (t = x ∨ t = y))
    (fun t => by simp [aux a ha t])
    (fun t => by simp [aux b hb t]) z x
  simpa using he

theorem together_remove_pair (a b : Pairing α) {x y : α} (hxy : x ≠ y)
    (ha : a x ≠ y) (hb : b x = y) :
    a.Together b ↔ (a.remove x y hxy).Together (b.remove x y hxy) := by
  let hx : Rest x y := ⟨a x, a.ne x, ha⟩
  let hy : Rest x y := ⟨a y, fun h => ha (a.apply_eq_iff.mp h), a.ne y⟩
  have hax : a.remove x y hxy hx = hy := by
    apply Subtype.ext
    change a.shortcut x y (a x) = a y
    simp [shortcut]
  constructor
  · intro h f fa fb u v
    let F (z : α) := if h : z = x ∨ z = y then f hx else
      f ⟨z, fun e => h (.inl e), fun e => h (.inr e)⟩
    have Fx : F x = f hx := by simp [F]
    have Fy : F y = f hx := by simp [F]
    have Fr (z : Rest x y) : F z = f z := by simp [F, z.2.1, z.2.2]
    have Fe : f hy = f hx := hax ▸ fa hx
    have Fa (z : α) : F (a z) = F z := by
      by_cases hzx : z = x
      · subst z
        exact (Fr hx).trans Fx.symm
      by_cases hzy : z = y
      · subst z
        exact (Fr hy).trans (Fe.trans Fy.symm)
      let zz : Rest x y := ⟨z, hzx, hzy⟩
      by_cases h1 : a z = x
      · have hz' : z = hx.val := (a.apply_eq_iff.mp h1).symm
        rw [h1, hz', Fx]
        exact (Fr hx).symm
      by_cases h2 : a z = y
      · have hz' : z = hy.val := (a.apply_eq_iff.mp h2).symm
        rw [h2, hz', Fy]
        exact (Fe.symm.trans (Fr hy).symm)
      have hr : ((a.remove x y hxy) zz).val = a z := a.shortcut_of_ne h1 h2
      rw [← hr, Fr, fa, ← Fr zz]
    have Fb (z : α) : F (b z) = F z := by
      by_cases h1 : z = x
      · rw [h1, hb, Fx, Fy]
      by_cases h2 : z = y
      · rw [h2, b.apply_eq_iff.mp hb, Fx, Fy]
      let zz : Rest x y := ⟨z, h1, h2⟩
      rw [← b.remove_val_of_pair hxy hb zz, Fr, fb, ← Fr zz]
    rw [← Fr, ← Fr v, h F Fa Fb]
  · intro h f fa fb u v
    have fxy : f y = f x := hb ▸ fb x
    have hfa (z : Rest x y) : f (a.remove x y hxy z) = f z := by
      rw [remove_val]
      unfold shortcut
      split_ifs with he he'
      · exact (fa y).trans (fxy.trans ((congrArg f he).symm.trans (fa z)))
      · exact (fa x).trans (fxy.symm.trans ((congrArg f he').symm.trans (fa z)))
      · exact fa z
    have hfb (z : Rest x y) : f (b.remove x y hxy z) = f z := by
      rw [b.remove_val_of_pair hxy hb, fb]
    have H (z : α) : f z = f hx := by
      by_cases h1 : z = x
      · simpa [h1] using (fa x).symm
      by_cases h2 : z = y
      · exact (h2 ▸ fxy).trans (fa x).symm
      exact h (fun z => f z) hfa hfb ⟨z, h1, h2⟩ hx
    exact (H u).trans (H v).symm


def base (α : Type*) : Pairing (α × Bool) where
  mate x := (x.1, !x.2)
  involutive x := by cases x; simp
  ne := by rintro ⟨i, _ | _⟩ <;> simp

@[simp] theorem base_apply (x : α × Bool) : base α x = (x.1, !x.2) := rfl

end Pairing
end MO427292

/- Fixing one partner gives the pairing recurrence, and inserting one pair into an alternating cycle gives the cycle recurrence. -/
namespace MO427292

open scoped Classical

namespace Pairing

variable {α : Type*} [Fintype α]

abbrev Ham (a : Pairing α) := {b : Pairing α // a.Together b}

theorem paired_pair_of_ham {a b : Pairing α} (h : a.Together b) (x : α)
    (hc : 2 < Fintype.card α) : b x ≠ a x := by
  intro he
  have hn : Nonempty (Rest x (a x)) := Fintype.card_pos_iff.1 (by
    rw [card_rest (a.ne x).symm]
    omega)
  obtain ⟨z⟩ := hn
  exact (together_of_isolated_pair a b rfl he h z).elim z.2.1 z.2.2

omit [Fintype α] in
theorem together_splice {x y : α} (a : Pairing α) (hxy : x ≠ y) (ha : a x = y)
    (b : Pairing (Rest x y)) (z : Rest x y) :
    a.Together (splice hxy b z) ↔ (a.remove x y hxy).Together b := by
  have h : splice hxy b z x ≠ y := by rw [splice_x]; exact z.2.2
  rw [together_comm, together_remove_pair _ a hxy h ha, remove_splice, together_comm]

noncomputable def hamExpansion (a : Pairing α) (x : α) (hc : 2 < Fintype.card α) :
    Rest x (a x) × (a.remove x (a x) (a.ne x).symm).Ham ≃ a.Ham :=
  Equiv.ofBijective
    (fun t => ⟨splice (a.ne x).symm t.2.val t.1, (together_splice a _ rfl _ _).2 t.2.2⟩) (by
      constructor
      · rintro ⟨z,b⟩ ⟨w,c⟩ h
        have he : splice (a.ne x).symm b.val z = splice (a.ne x).symm c.val w :=
          congrArg Subtype.val h
        have h1 := congrArg (fun d : Pairing α => d x) he
        simp only [splice_x] at h1
        have h2 := congrArg (fun d : Pairing α => d.remove x (a x) (a.ne x).symm) he
        simp only [remove_splice] at h2
        exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
      · intro b
        have hn := paired_pair_of_ham b.2 x hc
        have hb := splice_remove b.val (a.ne x).symm hn
        refine ⟨⟨⟨b.val x, b.val.ne x, hn⟩, ⟨b.val.remove x (a x) (a.ne x).symm, ?_⟩⟩,
          Subtype.ext hb⟩
        apply (together_splice a _ rfl _ _).1
        rw [hb]
        exact b.2)

theorem card_pairing (n : ℕ) (h : Fintype.card α = 2*n) :
    Fintype.card (Pairing α) = pairCount n := by
  induction n generalizing α with
  | zero =>
    have he : IsEmpty α := Fintype.card_eq_zero_iff.1 (by simpa using h)
    let : Unique (Pairing α) := {
      default := ⟨id, fun _ => rfl, isEmptyElim⟩
      uniq := fun a => ext fun x => isEmptyElim x }
    simp [pairCount]
  | succ n ih =>
    obtain ⟨x⟩ := Fintype.card_pos_iff.1 (by rw [h]; omega : 0 < Fintype.card α)
    rw [Fintype.card_congr (mateEquiv x), Fintype.card_sigma, pairCount_succ]
    have hpart (y : {y : α // x ≠ y}) : Fintype.card (Pairing (Rest x y)) = pairCount n := by
      apply ih
      rw [card_rest y.2, h]
      omega
    have hnum : Fintype.card {y : α // x ≠ y} = 2*n+1 := by
      rw [Fintype.card_congr (Equiv.subtypeEquivRight (fun y => ne_comm : ∀ y : α, x ≠ y ↔ y ≠ x)),
        Fintype.card_subtype_compl (fun y => y = x), Fintype.card_subtype_eq, h]
      omega
    simp [hpart, hnum, mul_comm]

theorem card_ham (n : ℕ) (h : Fintype.card α = 2*n) (hn : 0 < n) (a : Pairing α) :
    Fintype.card a.Ham = cycleCount n := by
  induction n generalizing α with
  | zero => omega
  | succ n ih =>
    obtain ⟨x⟩ := Fintype.card_pos_iff.1 (by rw [h]; omega : 0 < Fintype.card α)
    by_cases hn0 : n = 0
    · subst n
      have he : IsEmpty (Rest x (a x)) :=
        Fintype.card_eq_zero_iff.1 (by rw [card_rest (a.ne x).symm, h])
      have ha (z : α) : z = x ∨ z = a x := by
        by_contra h'
        exact isEmptyElim (⟨z, not_or.mp h'⟩ : Rest x (a x))
      have hab : a.Together a := by
        intro f hf _ z w
        have hfx (v : α) : f v = f x := by
          rcases ha v with hv|hv
          · rw [hv]
          · rw [hv, hf]
        exact (hfx z).trans (hfx w).symm
      have hur (b : a.Ham) : b.val = a := by
        have hx' : b.val x = a x := (ha _).resolve_left (b.val.ne x)
        apply ext
        intro v
        rcases ha v with hv|hv
        · rwa [hv]
        · rw [hv, a.twice, ← hx', b.val.twice]
      let : Unique a.Ham := {
        default := ⟨a,hab⟩
        uniq := fun b => Subtype.ext (hur b) }
      simp [cycleCount]
    · have hh : 2 < Fintype.card α := by rw [h]; omega
      rw [← Fintype.card_congr (hamExpansion a x hh), Fintype.card_prod,
        ih (by rw [card_rest (a.ne x).symm, h]; omega) (by omega),
        card_rest (a.ne x).symm, h, cycleCount_succ hn0, mul_comm]
      congr 1

end Pairing

open Finset

noncomputable def mean {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card α

theorem mean_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → ℝ) :
    mean (fun x => f (e x)) = mean f := by
  unfold mean
  rw [Fintype.card_congr e]
  congr 1
  exact Fintype.sum_equiv e _ _ fun _ => rfl

theorem mean_mono {α : Type*} [Fintype α] {f g : α → ℝ} (h : ∀ x, f x ≤ g x) :
    mean f ≤ mean g := by
  exact div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (by positivity)

theorem mean_nonneg {α : Type*} [Fintype α] {f : α → ℝ} (h : ∀ x, 0 ≤ f x) :
    0 ≤ mean f := by
  exact div_nonneg (sum_nonneg fun x _ => h x) (by positivity)

theorem mean_const {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    mean (fun _ : α => c) = c := by
  simp [mean, nsmul_eq_mul, (by positivity : (Fintype.card α : ℝ) ≠ 0)]

theorem mean_prod {α β : Type*} [Fintype α] [Fintype β] (f : α × β → ℝ) :
    mean f = mean (fun x => mean (fun y => f (x,y))) := by
  simp only [mean, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, sum_div]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  ring

theorem mean_expand {α : Type*} [Fintype α] {x y : α} (hxy : x ≠ y) (f : Pairing α → ℝ) :
    mean f = mean (fun (z : Option (Pairing.Rest x y)) => mean (fun a =>
      f (z.elim (Pairing.put x y hxy a) (Pairing.splice hxy a)))) := by
  rw [← mean_equiv (Pairing.expansionEquiv hxy).symm f, mean_prod]
  rfl

end MO427292

/- The degree sum and disjoint neighborhoods force every higher-degree vertex to meet exactly one degree-two vertex. -/
open Classical in
noncomputable def degreeTwo {m : ℕ} (G : SimpleGraph (Fin (3*m))) :
    Finset (Fin (3*m)) := Finset.univ.filter (G.degree · = 2)

open OMA.S_mo_427292
open scoped Classical

theorem admissible_shape {m : ℕ} {G : SimpleGraph (Fin (3*m))}
    (h : Admissible m G) :
    (degreeTwo G).card = m ∧
      (∀ v, G.degree v ≠ 2 → G.degree v = 3) ∧
      (∀ v, G.degree v ≠ 2 → ∃! u, G.degree u = 2 ∧ G.Adj u v) := by
  classical
  let D := degreeTwo G
  have hD (v) : v ∈ D ↔ G.degree v = 2 := by simp [D, degreeTwo]
  have hDc (v) : v ∈ Dᶜ ↔ G.degree v ≠ 2 := by simp [hD]
  have hcard : D.card + Dᶜ.card = 3*m := by
    have hdle := Finset.card_le_univ D
    simp only [Fintype.card_fin] at hdle
    simp only [Finset.card_compl, Fintype.card_fin, Nat.add_sub_of_le hdle]
  have hsumD : ∑ v ∈ D, G.degree v = 2 * D.card := by
    calc
      _ = ∑ _v ∈ D, 2 := Finset.sum_congr rfl fun v hv => (hD v).1 hv
      _ = _ := by simp [mul_comm]
  have hsplit : 2*D.card + (∑ v ∈ Dᶜ, G.degree v) = 8*m := by
    rw [← hsumD, Finset.sum_add_sum_compl, G.sum_degrees_eq_twice_card_edges, h.1]
    omega
  have hge : 3 * Dᶜ.card ≤ ∑ v ∈ Dᶜ, G.degree v := by
    calc
      _ = ∑ _v ∈ Dᶜ, 3 := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun v hv => by
        have := h.2.1 v
        have := (hDc v).1 hv
        omega
  have hdis : (↑D : Set (Fin (3*m))).PairwiseDisjoint (fun v => G.neighborFinset v) := by
    intro u hu v hv huv
    refine Finset.disjoint_left.mpr fun w hw hw' => ?_
    exact (h.2.2 u v huv ((hD u).1 hu) ((hD v).1 hv)).2
      ⟨w, (G.mem_neighborFinset u w).1 hw, ((G.mem_neighborFinset v w).1 hw').symm⟩
  let U := D.biUnion (fun v => G.neighborFinset v)
  have hsub : U ⊆ Dᶜ := by
    intro v hv
    obtain ⟨u, hu, huv⟩ := Finset.mem_biUnion.1 hv
    have huv' := (G.mem_neighborFinset u v).1 huv
    exact (hDc v).2 fun hv' =>
      (h.2.2 u v huv'.ne ((hD u).1 hu) hv').1 huv'
  have hcardU : U.card = 2*D.card := by
    rw [Finset.card_biUnion hdis]
    simpa using hsumD
  have hle := Finset.card_le_card hsub
  have hd : D.card = m := by omega
  have heq : U = Dᶜ := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hdeg : ∀ v, G.degree v ≠ 2 → G.degree v = 3 := by
    intro v hv
    have hv' := (hDc v).2 hv
    have hsmall : ∀ w ∈ Dᶜ, 3 ≤ G.degree w := fun w hw => by
      have := h.2.1 w
      have := (hDc w).1 hw
      omega
    by_contra ht
    have ht' : 3 < G.degree v := by have := hsmall v hv'; omega
    have hh := Finset.sum_lt_sum (fun w hw => hsmall w hw) ⟨v, hv', ht'⟩
    simp only [Finset.sum_const_nat, Finset.card_compl] at hh
    rw [← Finset.card_compl D] at hh
    omega
  have hone (v) (hv : G.degree v ≠ 2) : ∃! u, G.degree u = 2 ∧ G.Adj u v := by
    have hv' := (hDc v).2 hv
    rw [← heq] at hv'
    obtain ⟨u, hu, huv⟩ := Finset.mem_biUnion.1 hv'
    refine ⟨u, ⟨(hD u).1 hu, (G.mem_neighborFinset u v).1 huv⟩, ?_⟩
    rintro w ⟨hw, hwv⟩
    by_contra hwu
    exact Finset.disjoint_left.1 (hdis ((hD w).2 hw) hu hwu)
      ((G.mem_neighborFinset w v).2 hwv) huv
  exact ⟨hd, hdeg, hone⟩

namespace MO427292

open scoped Classical

abbrev Vertices (ι : Type*) := ι ⊕ (ι × Bool)

def attach {ι : Type*} (F : SimpleGraph (ι × Bool)) : SimpleGraph (Vertices ι) where
  Adj
    | .inl _, .inl _ => False
    | .inl i, .inr v => i = v.1
    | .inr v, .inl i => i = v.1
    | .inr v, .inr w => F.Adj v w
  symm := ⟨by rintro (i|v) (j|w) h <;> first | exact h | exact h.symm⟩
  loopless := ⟨by rintro (i|v) <;> first | exact id | exact fun h => F.irrefl h⟩

@[simp] theorem attach_ll {ι : Type*} (F : SimpleGraph (ι × Bool)) (i j : ι) :
    ¬ (attach F).Adj (.inl i) (.inl j) := id

@[simp] theorem attach_lr {ι : Type*} (F : SimpleGraph (ι × Bool)) (i : ι) (v : ι × Bool) :
    (attach F).Adj (.inl i) (.inr v) ↔ i = v.1 := Iff.rfl

@[simp] theorem attach_rl {ι : Type*} (F : SimpleGraph (ι × Bool)) (v : ι × Bool) (i : ι) :
    (attach F).Adj (.inr v) (.inl i) ↔ i = v.1 := Iff.rfl

@[simp] theorem attach_rr {ι : Type*} (F : SimpleGraph (ι × Bool)) (v w : ι × Bool) :
    (attach F).Adj (.inr v) (.inr w) ↔ F.Adj v w := Iff.rfl

def attachLeftNeighbors {ι : Type*} (F : SimpleGraph (ι × Bool)) (i : ι) :
    Bool ≃ (attach F).neighborSet (.inl i) where
  toFun b := ⟨.inr (i,b), rfl⟩
  invFun v := match v.val with | .inl _ => false | .inr w => w.2
  left_inv _ := rfl
  right_inv := by
    rintro ⟨j|⟨j,b⟩,hj⟩
    · exact hj.elim
    · have h : i = j := hj
      subst j
      rfl

def attachRightNeighbors {ι : Type*} (F : SimpleGraph (ι × Bool)) (v : ι × Bool) :
    Unit ⊕ F.neighborSet v ≃ (attach F).neighborSet (.inr v) where
  toFun x := match x with
    | .inl _ => ⟨.inl v.1, rfl⟩
    | .inr w => ⟨.inr w.val, w.2⟩
  invFun v' := match v' with
    | ⟨.inl _, _⟩ => .inl ()
    | ⟨.inr w, hw⟩ => .inr ⟨w, hw⟩
  left_inv := by rintro (_|_) <;> rfl
  right_inv := by
    rintro ⟨i|w, h⟩
    · have he : i = v.1 := h
      subst i
      rfl
    · rfl

@[simp] theorem attach_left_degree {ι : Type*} [Fintype ι] (F : SimpleGraph (ι × Bool))
    (i : ι) : (attach F).degree (.inl i) = 2 := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Fintype.card_congr (attachLeftNeighbors F i)]
  rfl

@[simp] theorem attach_right_degree {ι : Type*} [Fintype ι] (F : SimpleGraph (ι × Bool))
    (v : ι × Bool) : (attach F).degree (.inr v) = 1 + F.degree v := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Fintype.card_congr (attachRightNeighbors F v),
    Fintype.card_sum, Fintype.card_unit, SimpleGraph.card_neighborSet_eq_degree]

theorem hamiltonian_comap {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (F : SimpleGraph β)
    (e : α ≃ β) :
    (F.comap e).IsHamiltonian ↔ F.IsHamiltonian := by
  let g := SimpleGraph.Iso.comap e F
  have hcard := Fintype.card_congr e
  constructor
  · intro h h₁
    obtain ⟨a,p,hp⟩ := h (hcard ▸ h₁)
    exact ⟨e a, p.map g.toHom, hp.map e.bijective⟩
  · intro h h₁
    obtain ⟨a,p,hp⟩ := h (hcard.symm ▸ h₁)
    exact ⟨e.symm a, p.map g.symm.toHom, hp.map e.symm.bijective⟩

theorem preconnected_iff_invariant {α : Type*} (G : SimpleGraph α) :
    G.Preconnected ↔
      ∀ f : α → Bool, (∀ x y, G.Adj x y → f x = f y) → ∀ x y, f x = f y := by
  constructor
  · intro h f hf x y
    obtain ⟨p⟩ := h x y
    induction p with
    | nil => rfl
    | cons he _ ih => exact (hf _ _ he).trans ih
  · intro h x y
    let f (z : α) : Bool := decide (G.Reachable x z)
    have hf (u v : α) (huv : G.Adj u v) : f u = f v := by
      have he : G.Reachable x u ↔ G.Reachable x v :=
        ⟨fun h' => h'.trans huv.reachable, fun h' => h'.trans huv.symm.reachable⟩
      simp [f, he]
    have hx : f x = true := by simp [f]
    have hy := (h f hf x y).symm.trans hx
    simpa [f] using hy

theorem hamiltonian_subgraph_iff {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    (hcard : Fintype.card α ≠ 1) :
    G.IsHamiltonian ↔ ∃ H : SimpleGraph α, H ≤ G ∧ H.Connected ∧ ∀ v, H.degree v = 2 := by
  constructor
  · intro h
    obtain ⟨v,p,hp⟩ := h hcard
    refine ⟨p.toSubgraph.spanningCoe, p.toSubgraph.spanningCoe_le, ?_, ?_⟩
    · rw [SimpleGraph.connected_iff, preconnected_iff_invariant]
      refine ⟨?_, ⟨v⟩⟩
      intro f hf x y
      have hx := p.mem_verts_toSubgraph.2 (hp.mem_support x)
      have hy := p.mem_verts_toSubgraph.2 (hp.mem_support y)
      exact (preconnected_iff_invariant p.toSubgraph.coe).1
        p.toSubgraph_connected.preconnected (fun z => f z.val)
        (fun a b hab => hf a b hab) ⟨x,hx⟩ ⟨y,hy⟩
    · intro a
      rw [← SimpleGraph.card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard]
      exact hp.isCycle.ncard_neighborSet_toSubgraph_eq_two (hp.mem_support a)
  · rintro ⟨H, hle, hc, hd⟩
    have hcyc : H.IsCycles := by
      intro a _
      rw [← Set.fintypeCard_eq_ncard, SimpleGraph.card_neighborSet_eq_degree, hd]
    obtain ⟨a⟩ := hc.nonempty
    have hn : (H.neighborSet a).Nonempty := H.degree_pos_iff_nonempty.1 (by rw [hd a]; decide)
    have ha : a ∈ (H.connectedComponentMk a).supp := by simp
    obtain ⟨p, hp, hs⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp ha hn
    apply SimpleGraph.IsHamiltonian.mono hle
    intro _
    refine ⟨a,p,⟨hp, hp.isPath_tail.isHamiltonian_iff.2 ?_⟩⟩
    intro v
    have hv : v ∈ (H.connectedComponentMk a).supp :=
      SimpleGraph.ConnectedComponent.eq.2 (hc.preconnected v a)
    rw [← hs, SimpleGraph.Walk.mem_verts_toSubgraph] at hv
    by_cases h : v = a
    · subst v
      exact p.tail.end_mem_support
    · rw [← p.cons_support_tail hp.not_nil] at hv
      exact (List.mem_cons.mp hv).resolve_left h

end MO427292

/- The degree-two vertices and their neighbor pairs form a spanning union of two-edge stars. -/
namespace MO427292

open OMA.S_mo_427292
open scoped Classical

abbrev RegularTwo {α : Type*} [Fintype α] (F : SimpleGraph α) : Prop :=
  ∀ x, F.degree x = 2

theorem degree_ncard {α : Type*} (G : SimpleGraph α) (v : α)
    [Fintype (G.neighborSet v)] : G.degree v = (G.neighborSet v).ncard := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard]

theorem edgeFinset_ncard {α : Type*} (G : SimpleGraph α) [Fintype G.edgeSet] :
    G.edgeFinset.card = G.edgeSet.ncard := by
  exact (Set.ncard_eq_toFinset_card' G.edgeSet).symm

def starPart {α : Type*} [Fintype α] (G : SimpleGraph α) : SimpleGraph α where
  Adj u v := G.Adj u v ∧ (G.degree u = 2 ∨ G.degree v = 2)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

theorem starPart_comap {α β : Type*} [Fintype α] [Fintype β] (G : SimpleGraph β)
    (e : α ≃ β) : starPart (G.comap e) = (starPart G).comap e := by
  ext u v
  have hd (x : α) : (G.comap e).degree x = G.degree (e x) :=
    ((SimpleGraph.Iso.comap e G).degree_eq x).symm
  change G.Adj (e u) (e v) ∧ ((G.comap e).degree u = 2 ∨ (G.comap e).degree v = 2) ↔ _
  rw [hd, hd]
  rfl

@[simp] theorem starPart_attach {ι : Type*} [Fintype ι] {F : SimpleGraph (ι × Bool)}
    (hF : RegularTwo F) : starPart (attach F) = attach ⊥ := by
  ext (i|v) (j|w) <;> simp [starPart, hF]

theorem starPart_degree {m : ℕ} {G : SimpleGraph (Fin (3*m))} (hG : Admissible m G)
    (v : Fin (3*m)) :
    (starPart G).degree v = if G.degree v = 2 then 2 else 1 := by
  by_cases h : G.degree v = 2
  · have he : (starPart G).neighborFinset v = G.neighborFinset v := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset]
      change G.Adj v w ∧ (G.degree v = 2 ∨ G.degree w = 2) ↔ _
      simp [h]
    rw [if_pos h, ← SimpleGraph.card_neighborFinset_eq_degree, he,
      SimpleGraph.card_neighborFinset_eq_degree, h]
  · rw [if_neg h, SimpleGraph.degree_eq_one_iff_existsUnique_adj]
    obtain ⟨u, hu, hun⟩ := (admissible_shape hG).2.2 v h
    refine ⟨u, ⟨hu.2.symm, Or.inr hu.1⟩, fun w hw => ?_⟩
    exact hun w ⟨hw.2.resolve_left h, hw.1.symm⟩

noncomputable def labelCountEquiv (m : ℕ) : Vertices (Fin m) ≃ Fin (3*m) :=
  Fintype.equivOfCardEq (by simp [Vertices]; omega)

abbrev Frame {m : ℕ} (G : SimpleGraph (Fin (3*m))) :=
  {e : Vertices (Fin m) ≃ Fin (3*m) // (starPart G).comap e = attach ⊥}

theorem frame_nonempty {m : ℕ} {G : SimpleGraph (Fin (3*m))} (hG : Admissible m G) :
    Nonempty (Frame G) := by
  let D := {u : Fin (3*m) // G.degree u = 2}
  let W := {v : Fin (3*m) // G.degree v ≠ 2}
  have hc : Fintype.card D = m := by
    rw [show Fintype.card D = (degreeTwo G).card from
      Fintype.card_of_subtype _ (fun x => by simp [degreeTwo])]
    exact (admissible_shape hG).1
  let p : W → D := fun v => ⟨((admissible_shape hG).2.2 v v.2).exists.choose,
    ((admissible_shape hG).2.2 v v.2).exists.choose_spec.1⟩
  have hp (v : W) (u : D) : p v = u ↔ G.Adj (u : Fin (3*m)) (v : Fin (3*m)) := by
    have h := (admissible_shape hG).2.2 v v.2
    have hv : G.Adj (p v : Fin (3*m)) (v : Fin (3*m)) := h.exists.choose_spec.2
    refine ⟨fun he => he ▸ hv, fun he => ?_⟩
    obtain ⟨a, _, huniq⟩ := h
    exact Subtype.ext ((huniq _ ⟨(p v).2,hv⟩).trans (huniq _ ⟨u.2,he⟩).symm)
  have hW (u : D) (v : Fin (3*m)) (h : G.Adj (u : Fin (3*m)) v) : G.degree v ≠ 2 :=
    fun hd => (hG.2.2 u v h.ne u.2 hd).1 h
  let fibre (u : D) : {v : W // p v = u} ≃ G.neighborSet u := {
    toFun := fun v => ⟨v.val.val, (hp v.val u).1 v.2⟩
    invFun := fun v => ⟨⟨v.val, hW u v.val v.2⟩, (hp _ u).2 v.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  let order (u : D) : Bool ≃ {v : W // p v = u} :=
    (Fintype.equivOfCardEq (by rw [Fintype.card_bool, SimpleGraph.card_neighborSet_eq_degree, u.2])
      : Bool ≃ G.neighborSet u).trans (fibre u).symm
  let ef : D × Bool ≃ W :=
    (Equiv.sigmaEquivProd D Bool).symm |>.trans
      ((Equiv.sigmaCongrRight order).trans (Equiv.sigmaFiberEquiv p))
  have ef_fst (z : D × Bool) : p (ef z) = z.1 := (order z.1 z.2).2
  let eD : Fin m ≃ D := Fintype.equivOfCardEq (by simpa only [Fintype.card_fin] using hc.symm)
  let ef' : Fin m × Bool ≃ W := (Equiv.prodCongr eD (Equiv.refl Bool)).trans ef
  let e : Vertices (Fin m) ≃ Fin (3*m) :=
    (Equiv.sumCongr eD ef').trans (Equiv.Set.sumCompl {v | G.degree v = 2})
  have he (z : Fin m × Bool) : p (ef' z) = eD z.1 := ef_fst (eD z.1, z.2)
  refine ⟨⟨e, ?_⟩⟩
  ext (i|v) (j|w)
  · change G.Adj (eD i : Fin (3*m)) (eD j : Fin (3*m)) ∧ _ ↔ False
    exact ⟨fun h => (hG.2.2 _ _ h.1.ne (eD i).2 (eD j).2).1 h.1, False.elim⟩
  · change (G.Adj (eD i : Fin (3*m)) (ef' w : Fin (3*m)) ∧ _) ↔ i = w.1
    rw [← hp, he, eD.apply_eq_iff_eq]
    exact ⟨fun h => h.1.symm, fun h => ⟨h.symm, Or.inl (eD i).2⟩⟩
  · change (G.Adj (ef' v : Fin (3*m)) (eD j : Fin (3*m)) ∧ _) ↔ j = v.1
    rw [SimpleGraph.adj_comm G, ← hp, he, eD.apply_eq_iff_eq]
    exact ⟨fun h => h.1.symm, fun h => ⟨h.symm, Or.inr (eD j).2⟩⟩
  · change (_ ∧ (G.degree (ef' v) = 2 ∨ G.degree (ef' w) = 2)) ↔ False
    simp [(ef' v).2, (ef' w).2]

theorem frame_graph {m : ℕ} {G : SimpleGraph (Fin (3*m))} (hG : Admissible m G)
    (e : Frame G) : ∃ F : SimpleGraph (Fin m × Bool), RegularTwo F ∧ G.comap e.val = attach F := by
  have hb := e.2
  let J := G.comap e.val
  have he : starPart J = attach ⊥ := by simpa [J, starPart_comap] using hb
  have hl (i : Fin m) : G.degree (e.val (.inl i)) = 2 := by
    have eq := (SimpleGraph.Iso.comap e.val (starPart G)).degree_eq (.inl i)
    change (starPart G).degree (e.val (.inl i)) = _ at eq
    have eq' := congrArg (fun F : SimpleGraph (Vertices (Fin m)) => F.degree (.inl i)) hb
    rw [attach_left_degree] at eq'
    simp only [degree_ncard (SimpleGraph.comap _ _)] at eq eq'
    have eq := eq.trans eq'
    rw [starPart_degree hG] at eq
    split_ifs at eq with h
    · exact h
    · omega
  have hrne (v : Fin m × Bool) : G.degree (e.val (.inr v)) ≠ 2 := by
    have eq := (SimpleGraph.Iso.comap e.val (starPart G)).degree_eq (.inr v)
    change (starPart G).degree (e.val (.inr v)) = _ at eq
    have eq' := congrArg (fun F : SimpleGraph (Vertices (Fin m)) => F.degree (.inr v)) hb
    have hbot : (⊥ : SimpleGraph (Fin m × Bool)).degree v = 0 := by
      rw [SimpleGraph.degree_eq_zero]
      intro w h
      exact h
    rw [attach_right_degree] at eq'
    simp only [degree_ncard (⊥ : SimpleGraph (Fin m × Bool))] at eq' hbot
    rw [hbot] at eq'
    simp only [degree_ncard (SimpleGraph.comap _ _)] at eq eq'
    have eq := eq.trans eq'
    rw [starPart_degree hG] at eq
    split_ifs at eq with h
    · omega
    · exact h
  let F := J.comap Sum.inr
  have hJF : J = attach F := by
    ext (i|v) (j|w)
    · have hll : ¬ (starPart J).Adj (.inl i) (.inl j) :=
        he ▸ attach_ll ⊥ i j
      change _ ↔ False
      constructor
      · intro h
        exact hll ⟨h, Or.inl (((SimpleGraph.Iso.comap e.val G).degree_eq _).symm.trans (hl i))⟩
      · exact False.elim
    · have hh := iff_of_eq (congrFun (congrFun (SimpleGraph.ext_iff.1 he) (.inl i)) (.inr w))
      change (J.Adj (.inl i) (.inr w) ∧ _) ↔ i = w.1 at hh
      have hd : J.degree (.inl i) = 2 := ((SimpleGraph.Iso.comap e.val G).degree_eq _).symm.trans (hl i)
      exact ⟨fun h => hh.1 ⟨h, Or.inl hd⟩, fun h => (hh.2 h).1⟩
    · have hh := iff_of_eq (congrFun (congrFun (SimpleGraph.ext_iff.1 he) (.inr v)) (.inl j))
      change (J.Adj (.inr v) (.inl j) ∧ _) ↔ j = v.1 at hh
      have hd : J.degree (.inl j) = 2 := ((SimpleGraph.Iso.comap e.val G).degree_eq _).symm.trans (hl j)
      exact ⟨fun h => hh.1 ⟨h, Or.inr hd⟩, fun h => (hh.2 h).1⟩
    · rfl
  refine ⟨F, fun v => ?_, hJF⟩
  have hd : J.degree (.inr v) = 3 := ((SimpleGraph.Iso.comap e.val G).degree_eq _).symm.trans
    ((admissible_shape hG).2.1 _ (hrne v))
  have h := congrArg (fun J : SimpleGraph (Vertices (Fin m)) => J.degree (.inr v)) hJF
  rw [attach_right_degree] at h
  simp only [degree_ncard J] at h hd
  omega

theorem admissible_attach {m : ℕ} {F : SimpleGraph (Fin m × Bool)}
    (hF : RegularTwo F) (e : Fin (3*m) ≃ Vertices (Fin m)) :
    Admissible m ((attach F).comap e) := by
  let G := (attach F).comap e
  let ef := SimpleGraph.Iso.comap e (attach F)
  have hd (v : Fin (3*m)) : G.degree v = (attach F).degree (e v) := (ef.degree_eq _).symm
  have hsum : ∑ v, G.degree v = 8 * m := by
    calc
      _ = ∑ w, (attach F).degree w := Fintype.sum_equiv e _ _ hd
      _ = _ := by simp [Fintype.sum_sum_type, hF]; omega
  rw [G.sum_degrees_eq_twice_card_edges] at hsum
  change Admissible m G
  refine ⟨?_, fun v => ?_, fun u v huv hu hv => ?_⟩
  · simp only [edgeFinset_ncard] at hsum ⊢
    omega
  · change 2 ≤ G.degree v
    rw [hd]
    cases e v <;> simp [hF]
  · change G.degree u = 2 at hu
    change G.degree v = 2 at hv
    rw [hd] at hu hv
    have he : e u ≠ e v := fun h => huv (e.injective h)
    cases h1 : e u with
    | inr w => rw [h1, attach_right_degree, hF] at hu; omega
    | inl i =>
      cases h2 : e v with
      | inr w => rw [h2, attach_right_degree, hF] at hv; omega
      | inl j =>
        have hij : i ≠ j := fun h => he (by simp [h1,h2,h])
        change ¬ (attach F).Adj (e u) (e v) ∧
          ¬ ∃ w, (attach F).Adj (e u) (e w) ∧ (attach F).Adj (e w) (e v)
        rw [h1,h2]
        refine ⟨attach_ll F i j, ?_⟩
        rintro ⟨w,huw,hwv⟩
        cases h3 : e w with
        | inl k => exact attach_ll F i k (h3 ▸ huw)
        | inr z => exact hij ((attach_lr F i z).1 (h3 ▸ huw) |>.trans
            ((attach_rl F z j).1 (h3 ▸ hwv)).symm)

end MO427292

/- All admissible star frames have the same number of labelings, and a Hamilton cycle chooses one additional edge at each leaf. -/
namespace MO427292

open OMA.S_mo_427292
open scoped Classical

theorem comap_trans {α β γ : Type*} (G : SimpleGraph γ) (e : α ≃ β) (g : β ≃ γ) :
    G.comap (e.trans g) = (G.comap g).comap e := rfl

theorem comap_cancel {α β : Type*} (G : SimpleGraph β) (e : α ≃ β) :
    (G.comap e).comap e.symm = G := by
  ext v w
  simp

abbrev Aut (m : ℕ) := {e : Equiv.Perm (Vertices (Fin m)) //
    (attach (⊥ : SimpleGraph (Fin m × Bool))).comap e = attach ⊥}

noncomputable def frameEquiv {m : ℕ} {G : SimpleGraph (Fin (3*m))} (hG : Admissible m G) :
    Aut m ≃ Frame G := by
  let f : Frame G := (frame_nonempty hG).some
  let h : Equiv.Perm (Vertices (Fin m)) ≃ (Vertices (Fin m) ≃ Fin (3*m)) := {
    toFun := fun e => e.trans f.val
    invFun := fun e => e.trans f.val.symm
    left_inv := by intro e; ext x; simp
    right_inv := by intro e; ext x; simp }
  apply h.subtypeEquiv
  intro e
  change _ ↔ (starPart G).comap (e.trans f.val) = attach ⊥
  rw [comap_trans, f.2]

abbrev GoodGraph (m : ℕ) (b : Bool) :=
  {G : SimpleGraph (Fin (3*m)) // Admissible m G ∧ (b = true → G.IsHamiltonian)}

abbrev GoodFactor (m : ℕ) (b : Bool) :=
  {F : SimpleGraph (Fin m × Bool) // RegularTwo F ∧ (b = true → (attach F).IsHamiltonian)}

noncomputable def frameLottery (m : ℕ) (b : Bool) :
    (Vertices (Fin m) ≃ Fin (3*m)) × GoodFactor m b ≃ (Σ G : GoodGraph m b, Frame G.val) :=
  Equiv.ofBijective (fun (e,F) => by
    let G := (attach F.val).comap e.symm
    refine ⟨⟨G, admissible_attach F.2.1 e.symm, fun h => ?_⟩, ⟨e, ?_⟩⟩
    · exact (hamiltonian_comap _ _).2 (F.2.2 h)
    · rw [starPart_comap, starPart_attach F.2.1]
      exact comap_cancel (attach ⊥) e.symm) (by
    constructor
    · rintro ⟨e,F⟩ ⟨g,H⟩ h
      have e0 : (attach F.val).comap e.symm = (attach H.val).comap g.symm :=
        congrArg (fun p : Σ G : GoodGraph m b, Frame G.val => p.1.val) h
      have h0 : e = g :=
        congrArg (fun p : Σ G : GoodGraph m b, Frame G.val => p.2.val) h
      subst g
      have h1 := congrArg (fun G : SimpleGraph (Fin (3*m)) => G.comap e) e0
      have h1' : attach F.val = attach H.val := by
        exact (comap_cancel (attach F.val) e.symm).symm.trans
          (h1.trans (comap_cancel (attach H.val) e.symm))
      exact Prod.ext rfl (Subtype.ext (congrArg (fun G : SimpleGraph (Vertices (Fin m)) =>
        G.comap Sum.inr) h1'))
    · rintro ⟨G,e⟩
      obtain ⟨F,hF,h⟩ := frame_graph G.2.1 e
      have hp (hb : b = true) : (attach F).IsHamiltonian := by
        rw [← h]
        exact (hamiltonian_comap _ _).2 (G.2.2 hb)
      refine ⟨(e.val,⟨F,hF,hp⟩), ?_⟩
      have he : (attach F).comap e.val.symm = G.val := by
        rw [← h, comap_cancel]
      have he' : (⟨(attach F).comap e.val.symm, admissible_attach hF e.val.symm,
              fun h => (hamiltonian_comap _ _).2 (hp h)⟩ : GoodGraph m b) = G := Subtype.ext he
      have hdep (J : GoodGraph m b) (h : J = G) (z : Frame J.val)
          (hz : z.val = e.val) : HEq z e := by
        subst J
        exact heq_of_eq (Subtype.ext hz)
      exact Sigma.ext he' (hdep _ he' _ rfl))

theorem card_frameLottery (m : ℕ) (b : Bool) :
    Fintype.card (Vertices (Fin m) ≃ Fin (3*m)) * Fintype.card (GoodFactor m b) =
      Fintype.card (GoodGraph m b) * Fintype.card (Aut m) := by
  rw [← Fintype.card_prod, Fintype.card_congr (frameLottery m b), Fintype.card_sigma]
  have h (G : GoodGraph m b) : Fintype.card (Frame G.val) = Fintype.card (Aut m) :=
    (Fintype.card_congr (frameEquiv G.2.1)).symm
  simp [h]

theorem P_eq_factor (m : ℕ) :
    P m = (Fintype.card (GoodFactor m true) : ℝ) / Fintype.card (GoodFactor m false) := by
  have hg₁ : Fintype.card (GoodGraph m true) =
      (Finset.univ.filter (fun G => Admissible m G ∧ G.IsHamiltonian)).card :=
    Fintype.card_of_subtype _ (fun G => by simp)
  have hg₀ : Fintype.card (GoodGraph m false) =
      (Finset.univ.filter (Admissible m)).card :=
    Fintype.card_of_subtype _ (fun G => by simp)
  unfold P
  rw [← hg₁, ← hg₀]
  let g := (Fintype.card (Vertices (Fin m) ≃ Fin (3*m)) : ℝ)
  let a := (Fintype.card (Aut m) : ℝ)
  have he (b : Bool) : g * (Fintype.card (GoodFactor m b) : ℝ) =
      (Fintype.card (GoodGraph m b) : ℝ) * a := by
    dsimp [g,a]
    exact_mod_cast card_frameLottery m b
  have : Nonempty (Aut m) := ⟨⟨Equiv.refl _, rfl⟩⟩
  have : Nonempty (Vertices (Fin m) ≃ Fin (3*m)) := ⟨labelCountEquiv m⟩
  have hg : g ≠ 0 := by dsimp [g]; positivity
  have ha : a ≠ 0 := by dsimp [a]; positivity
  have h (b : Bool) : (Fintype.card (GoodGraph m b) : ℝ) =
      (g / a) * (Fintype.card (GoodFactor m b) : ℝ) := by
    rw [div_mul_eq_mul_div, eq_div_iff ha]
    exact (he b).symm
  rw [h true, h false, mul_div_mul_left _ _ (div_ne_zero hg ha)]

namespace Pairing

variable {α : Type*}

def graph (a : Pairing α) : SimpleGraph α where
  Adj x y := a x = y
  symm := ⟨fun _ _ h => a.apply_eq_iff.1 h⟩
  loopless := ⟨a.ne⟩

theorem graph_degree [Fintype α] (a : Pairing α) (v : α) : a.graph.degree v = 1 := by
  rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj]
  exact ⟨a v, rfl, fun w h => (show a v = w from h).symm⟩

noncomputable def ofDegreeOne [Fintype α] (G : SimpleGraph α) (h : ∀ v, G.degree v = 1) :
    Pairing α := by
  have he (v : α) : ∃! w, G.Adj v w := SimpleGraph.degree_eq_one_iff_existsUnique_adj.1 (h v)
  let f (v : α) := (he v).exists.choose
  have hf (v : α) : G.Adj v (f v) := (he v).exists.choose_spec
  refine ⟨f, fun v => ?_, fun _ => (hf _).ne.symm⟩
  obtain ⟨w,_,hw⟩ := he (f v)
  exact (hw _ (hf _)).trans (hw _ (hf v).symm).symm

theorem graph_ofDegreeOne [Fintype α] (G : SimpleGraph α) (h : ∀ v, G.degree v = 1) :
    (ofDegreeOne G h).graph = G := by
  ext v w
  have he : ∃! w, G.Adj v w := SimpleGraph.degree_eq_one_iff_existsUnique_adj.1 (h v)
  have hf : G.Adj v (ofDegreeOne G h v) := he.exists.choose_spec
  exact ⟨fun h => h ▸ hf, fun h => by
    obtain ⟨z,_,hz⟩ := he
    exact (hz _ hf).trans (hz _ h).symm⟩

end Pairing

theorem attach_graph_connected {ι : Type*} [Nonempty ι] (a : Pairing (ι × Bool)) :
    (attach a.graph).Connected ↔ (Pairing.base ι).Together a := by
  rw [SimpleGraph.connected_iff, preconnected_iff_invariant]
  constructor
  · rintro ⟨h,_⟩ f hf ha v w
    let F : Vertices ι → Bool := Sum.elim (fun i => f (i,false)) f
    have hF (i : ι) (b : Bool) : F (.inl i) = F (.inr (i,b)) := by
      cases b
      · rfl
      · exact hf (i,true)
    have h' (v w : Vertices ι) (hv : (attach a.graph).Adj v w) : F v = F w := by
      rcases v with i|⟨i,b⟩ <;> rcases w with j|⟨j,c⟩
      · exact hv.elim
      · have h : i = j := hv
        subst j
        exact hF i c
      · have h : j = i := hv
        subst j
        exact (hF i b).symm
      · have he : a (i,b) = (j,c) := hv
        change f (i,b) = f (j,c)
        rw [← he, ha]
    exact h F h' (.inr v) (.inr w)
  · intro h
    refine ⟨?_, by infer_instance⟩
    intro F hF v w
    let f (v : ι × Bool) := F (.inr v)
    have he (v : ι × Bool) : F (.inl v.1) = f v := hF _ _ rfl
    have hfa (v) : f (a v) = f v := hF (.inr (a v)) (.inr v) (a.twice v)
    have hfb (v) : f (Pairing.base ι v) = f v :=
      (he (Pairing.base ι v)).symm.trans (he v)
    obtain ⟨i⟩ := (inferInstance : Nonempty ι)
    have hat (v : Vertices ι) : F v = f (i,false) := by
      cases v with
      | inl v => exact (he (v,false)).trans (h f hfb hfa _ _)
      | inr v => exact h f hfb hfa _ _
    exact (hat v).trans (hat w).symm

theorem attach_hamiltonian_iff {m : ℕ} (hm : 0 < m) (F : SimpleGraph (Fin m × Bool)) :
    (attach F).IsHamiltonian ↔ ∃ a : Pairing (Fin m × Bool),
      a.graph ≤ F ∧ (Pairing.base (Fin m)).Together a := by
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  rw [hamiltonian_subgraph_iff _ (by simp [Vertices]; omega)]
  constructor
  · rintro ⟨H,hle,hc,hd⟩
    have hleft (i : Fin m) :
        H.neighborFinset (.inl i) = (attach F).neighborFinset (.inl i) := by
      refine Finset.eq_of_subset_of_card_le (fun v hv => ?_) ?_
      · simp only [SimpleGraph.mem_neighborFinset] at hv ⊢
        exact hle hv
      · simp [hd]
    let J := H.comap Sum.inr
    have hj : H = attach J := by
      ext (i|v) (j|w)
      · exact ⟨fun h => hle h, False.elim⟩
      · have hh := Finset.ext_iff.1 (hleft i) (Sum.inr w)
        simpa only [SimpleGraph.mem_neighborFinset, attach_lr] using hh
      · rw [SimpleGraph.adj_comm H]
        have hh := Finset.ext_iff.1 (hleft j) (Sum.inr v)
        simpa only [SimpleGraph.mem_neighborFinset, attach_lr, attach_rl] using hh
      · rfl
    have hd' (v : Fin m × Bool) : J.degree v = 1 := by
      have he := congrArg (fun G : SimpleGraph (Vertices (Fin m)) => G.degree (.inr v)) hj
      rw [hd, attach_right_degree] at he
      simp only [degree_ncard] at he ⊢
      omega
    let a := Pairing.ofDegreeOne J hd'
    have ha : a.graph = J := Pairing.graph_ofDegreeOne _ _
    refine ⟨a, ?_, (attach_graph_connected a).1 ?_⟩
    · rw [ha]
      intro x y huv
      exact hle (show H.Adj (.inr x) (.inr y) from huv)
    · rwa [ha, ← hj]
  · rintro ⟨a,ha,ht⟩
    refine ⟨attach a.graph, ?_, (attach_graph_connected a).2 ht, ?_⟩
    · rintro (i|v) (j|w) h <;> first | exact h | exact ha h
    · rintro (i|v)
      · exact attach_left_degree _ _
      · rw [attach_right_degree, Pairing.graph_degree]

end MO427292

/- The chance bound follows by exposing one partner at a time, contracting common pairs, and counting the exceptional partners that create common pairs. -/
namespace MO427292

open Finset
open scoped Classical

theorem mean_sigma_const {α : Type*} {β : α → Type*} [Fintype α] [∀ i, Fintype (β i)]
    {c : ℕ} (hc : ∀ i, Fintype.card (β i) = c) (f : (Σ i, β i) → ℝ) :
    mean f = mean (fun x => mean (fun y => f ⟨x,y⟩)) := by
  simp only [mean, Fintype.sum_sigma, Fintype.card_sigma, hc, sum_const, nsmul_eq_mul,
    Nat.cast_mul, card_univ, sum_div, Nat.cast_id]
  by_cases h : c = 0
  · simp [h]
  · refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    ring

theorem mean_indicator {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    mean (fun x => if p x then 1 else 0) = Nat.card {x // p x} / (Fintype.card α : ℝ) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp [mean]

theorem mean_add {α : Type*} [Fintype α] (f g : α → ℝ) :
    mean (fun x => f x + g x) = mean f + mean g := by
  simp only [mean, sum_add_distrib, add_div]

theorem mean_mul_const {α : Type*} [Fintype α] (f : α → ℝ) (r : ℝ) :
    mean (fun x => f x * r) = mean f * r := by
  simp only [mean, ← sum_mul, mul_div_right_comm]

noncomputable def q (n : ℕ) : ℝ := (cycleCount n : ℝ) / (pairCount n : ℝ)

theorem q_pos (n : ℕ) : 0 < q n := by
  unfold q cycleCount
  exact div_pos (by positivity) (by exact_mod_cast pairCount_pos n)

theorem q_succ {n : ℕ} (hn : 0 < n) : q (n+1) = q n * (2*n / (2*n+1)) := by
  rw [q, pairCount_succ, cycleCount_succ (Nat.ne_of_gt hn), q]
  push_cast
  field_simp

theorem q_mono : AntitoneOn q (Set.Ici 1) := by
  intro a ha b _ hab
  clear ‹b ∈ Set.Ici 1›
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b h ih =>
    refine le_trans ?_ ih
    rw [q_succ (by have : 1 ≤ a := ha; omega)]
    exact mul_le_of_le_one_right (q_pos b).le (by
      apply (div_le_one (by positivity)).2
      linarith)

theorem q_sq (n : ℕ) (hn : 0 < n) : q n ^ 2 * n ≤ 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      norm_num [q, cycleCount, pairCount]
    · have hn : 0 < n := Nat.pos_of_ne_zero h
      rw [q_succ hn, mul_pow]
      calc
        _ = q n ^ 2 * ((2 * n / (2 * n + 1)) ^ 2 * (n + 1)) := by push_cast; ring
        _ ≤ q n ^ 2 * n := by
          gcongr
          rw [div_pow]
          have ht : (0 : ℝ) < (2*n+1)^2 := by positivity
          field_simp
          have hn' : (0 : ℝ) ≤ n := by positivity
          nlinarith
        _ ≤ 1 := ih hn

theorem q_le_inv_sqrt (n : ℕ) (hn : 0 < n) : q n ≤ (Real.sqrt (n : ℝ))⁻¹ := by
  have hs : 0 < Real.sqrt (n : ℝ) := by positivity
  rw [inv_eq_one_div]
  apply (le_div_iff₀ hs).2
  by_contra! h
  have h1 : 1 < (q n * Real.sqrt (n : ℝ))^2 := by nlinarith
  rw [mul_pow, Real.sq_sqrt (by positivity)] at h1
  exact h1.not_ge (q_sq n hn)

theorem q_rec_bound {n : ℕ} (hn : 3 ≤ n) :
    (↑(2*n-3) * q (n-1+20) + 4 * (q (n-3+20) - q (n-1+20))) /
        ↑(2*n-2) ≤ q (n+20) := by
  let t : ℕ := n-3+20
  have ht : 20 ≤ t := by omega
  have h₁ : n-1+20 = (t+1)+1 := by dsimp [t]; omega
  have h₂ : n-1+20 = t+2 := h₁
  have q1 := q_succ (show 0 < t by omega)
  have q2 := q_succ (show 0 < t+1 by omega)
  have q3 := q_succ (show 0 < t+2 by omega)
  have hq' : q (t+2) = q t * ((2*t / (2*t+1)) * (2*(t+1 : ℕ) / (2*(t+1 : ℕ)+1))) := by
    rw [q2, q1]
    ring
  have hq : q t ≤ q (t+2) * (1+2/(t : ℝ)) := by
    rw [hq']
    conv_lhs => rw [← mul_one (q t)]
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (q_pos t).le
    push_cast
    have ht' : (20 : ℝ) ≤ t := by exact_mod_cast ht
    field_simp
    nlinarith
  change (↑(2*n-3) * q (n-1+20) + 4*(q t - q (n-1+20))) / _ ≤ _
  rw [h₂, show n+20 = t+2+1 by dsimp [t]; omega, q3]
  apply (div_le_iff₀ (by exact_mod_cast (show 0 < 2*n-2 by omega))).2
  have ht' : (20 : ℝ) ≤ t := by exact_mod_cast ht
  have hnt : (n : ℝ) + 17 = (t : ℝ) := by
    have h : t = n+17 := by dsimp [t]; omega
    exact_mod_cast h.symm
  have hr : (↑(2*n-3) + 8 / (t : ℝ)) ≤ (2 * (t+2 : ℕ) / (2*(t+2 : ℕ)+1)) * ↑(2*n-2) := by
    rw [Nat.cast_sub (by omega : 3 ≤ 2*n), Nat.cast_sub (by omega : 2 ≤ 2*n)]
    push_cast
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    rw [← hnt] at *
    field_simp
    nlinarith
  have hqpos := (q_pos (t+2)).le
  calc
    _ ≤ (↑(2*n-3) + 8 / (t : ℝ)) * q (t+2) := by
      refine (add_le_add_right
        (mul_le_mul_of_nonneg_left (sub_le_sub_right hq (q (t+2))) (by norm_num : (0:ℝ) ≤ 4))
        (↑(2*n-3) * q (t+2))).trans_eq ?_
      ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right hr hqpos
      linarith only [h]

namespace Pairing

variable {α : Type*} [Fintype α]

noncomputable def chance (a c : Pairing α) : ℝ :=
  mean (fun b : a.Ham => if c.Together b.val then 1 else 0)

abbrev Diff (a c : Pairing α) := {x : α // a x ≠ c x}

noncomputable def width (a c : Pairing α) : ℕ := Nat.card (Diff a c)

theorem chance_le_one (a c : Pairing α) [Nonempty a.Ham] : chance a c ≤ 1 := by
  rw [← mean_const (α := a.Ham) 1]
  exact mean_mono (fun x => by split_ifs <;> norm_num)

theorem chance_remove_common {a c : Pairing α} {x y : α} (hxy : x ≠ y)
    (ha : a x = y) (hc : c x = y) (hsize : 2 < Fintype.card α) :
    chance a c = chance (a.remove x y hxy) (c.remove x y hxy) := by
  subst y
  unfold chance
  rw [← mean_equiv (hamExpansion a x hsize), mean_prod]
  have hrest : Nonempty (Rest x (a x)) := Fintype.card_pos_iff.1 (by
    rw [card_rest (a.ne x).symm]
    omega)
  have h (z : Rest x (a x)) :
      mean (fun b : (a.remove x (a x) hxy).Ham =>
        if c.Together (hamExpansion a x hsize (z,b)).val then (1 : ℝ) else 0) =
      mean (fun b : (a.remove x (a x) hxy).Ham =>
        if (c.remove x (a x) hxy).Together b.val then (1 : ℝ) else 0) := by
    congr 1
    funext b
    change (if c.Together (splice _ b.val z) then (1 : ℝ) else 0) = _
    rw [together_splice c _ hc]
  simp_rw [h]
  exact mean_const _

omit [Fintype α] in
theorem width_remove_common {a c : Pairing α} {x y : α} (hxy : x ≠ y)
    (ha : a x = y) (hc : c x = y) :
    width (a.remove x y hxy) (c.remove x y hxy) = width a c := by
  have hne (v : Diff a c) : v.val ≠ x ∧ v.val ≠ y := by
    constructor
    · rintro hv
      exact v.2 (by rw [hv, ha, hc])
    · rintro hv
      exact v.2 (by rw [hv, a.apply_eq_iff.mp ha, c.apply_eq_iff.mp hc])
  have he (z : Rest x y) :
      a.remove x y hxy z ≠ c.remove x y hxy z ↔ a z ≠ c z := by
    exact not_congr (by
      rw [← Subtype.val_inj, a.remove_val_of_pair hxy ha, c.remove_val_of_pair hxy hc])
  let e : Diff (a.remove x y hxy) (c.remove x y hxy) ≃ Diff a c := {
    toFun := fun z => ⟨z.1.1, (he z.1).1 z.2⟩
    invFun := fun z => ⟨⟨z.val, hne z⟩, (he ⟨z.val, hne z⟩).2 z.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  exact Nat.card_congr e

noncomputable def hamMateEquiv (a : Pairing α) (x : α) (hsize : 2 < Fintype.card α) :
    (Σ y : Rest x (a x), (a.remove x y y.2.1.symm).Ham) ≃ a.Ham :=
  Equiv.ofBijective
    (fun t => ⟨put x t.1 t.1.2.1.symm t.2.val, by
      rw [together_remove_pair _ _ t.1.2.1.symm t.1.2.2.symm (put_x _ _ _ _), remove_put]
      exact t.2.2⟩) (by
    constructor
    · rintro ⟨y,b⟩ ⟨z,d⟩ h
      have he : put x y y.2.1.symm b.val = put x z z.2.1.symm d.val := congrArg Subtype.val h
      have hv := congrArg (fun c : Pairing α => c x) he
      simp only [put_x] at hv
      have hz : y = z := Subtype.ext hv
      subst z
      have hv := congrArg (fun c : Pairing α => c.remove x y y.2.1.symm) he
      simp only [remove_put] at hv
      congr 1
      exact Subtype.ext hv
    · intro b
      let y : Rest x (a x) := ⟨b.val x,b.val.ne x,paired_pair_of_ham b.2 x hsize⟩
      refine ⟨⟨y, ⟨b.val.remove x y y.2.1.symm, ?_⟩⟩, Subtype.ext (put_remove b.val y.2.1.symm rfl)⟩
      exact (together_remove_pair a b.val y.2.1.symm y.2.2.symm rfl).1 b.2)

omit [Fintype α] in
theorem exception_of_equal {a c : Pairing α} (h : ∀ x, a x ≠ c x)
    {x y : α} (hxy : x ≠ y) (z : Rest x y)
    (hz : a.remove x y hxy z = c.remove x y hxy z) :
    y = c (a x) ∨ y = a (c x) ∨ y = a (c (a x)) ∨ y = c (a (c x)) := by
  have h' := congrArg Subtype.val hz
  simp only [remove_val, shortcut] at h'
  have ha := a.twice z.val
  have hc := c.twice z.val
  have han := h z.val
  split_ifs at h' <;> grind [Pairing.twice]

theorem width_remove_disjoint {a c : Pairing α} (h : ∀ x, a x ≠ c x)
    {x y : α} (hxy : x ≠ y) :
    Fintype.card (Rest x y) ≤ width (a.remove x y hxy) (c.remove x y hxy) + 4 := by
  let E : Finset α := {a x, a y, c x, c y}
  have hE (z : Rest x y) (hz : a.remove x y hxy z = c.remove x y hxy z) : z.val ∈ E := by
    have h' := congrArg Subtype.val hz
    simp only [remove_val, shortcut] at h'
    have hd := h z.val
    simp [E]
    split_ifs at h' <;> grind [Pairing.twice]
  have hcard : E.card ≤ 4 := by
    dsimp [E]
    exact (card_insert_le _ _).trans (Nat.succ_le_succ
      ((card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))))
  have hM : Fintype.card {z : Rest x y // a.remove x y hxy z = c.remove x y hxy z} ≤ E.card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_le_of_injective (fun z : {z : Rest x y //
      a.remove x y hxy z = c.remove x y hxy z} => (⟨z.1.1, hE z.1 z.2⟩ : E))
      (fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun x : E => x.val) e)))
  have he := Fintype.card_subtype_compl (fun z : Rest x y => a.remove x y hxy z = c.remove x y hxy z)
  rw [← Nat.card_eq_fintype_card] at he
  change width _ _ = _ at he
  have hh := Fintype.card_subtype_le (fun z : Rest x y => a.remove x y hxy z = c.remove x y hxy z)
  omega

theorem chance_disjoint_expansion {a c : Pairing α} (x : α) (hsize : 2 < Fintype.card α)
    {n : ℕ} (_hn : 1 < n) (hcard : Fintype.card α = 2*n) :
    chance a c = mean (fun y : Rest x (a x) =>
      if _h : c x = y then 0 else
        chance (a.remove x y y.2.1.symm) (c.remove x y y.2.1.symm)) := by
  unfold chance
  rw [← mean_equiv (hamMateEquiv a x hsize)]
  have hc (y : Rest x (a x)) : Fintype.card (a.remove x y y.2.1.symm).Ham =
      cycleCount (n-1) := by
    apply card_ham
    · rw [card_rest y.2.1.symm, hcard]
      omega
    · omega
  rw [mean_sigma_const hc]
  apply congrArg mean
  funext y
  split_ifs with he
  · have hn : Nonempty (Rest x y.val) := Fintype.card_pos_iff.1 (by
      rw [card_rest y.2.1.symm]
      omega)
    obtain ⟨z⟩ := hn
    have hno (b : (a.remove x y y.2.1.symm).Ham) :
        ¬ c.Together (hamMateEquiv a x hsize ⟨y,b⟩).val := by
      intro hh
      have he' : (hamMateEquiv a x hsize ⟨y,b⟩).val x = y :=
        put_x x y y.2.1.symm b.val
      exact (together_of_isolated_pair _ _ he he' hh z).elim z.2.1 z.2.2
    simp [hno, mean]
  · apply congrArg mean
    funext b
    change (if c.Together (put x y y.2.1.symm b.val) then (1 : ℝ) else 0) = _
    rw [together_remove_pair _ _ y.2.1.symm he (put_x _ _ _ _), remove_put]

theorem chance_bound (n : ℕ) (hcard : Fintype.card α = 2*n) (hn : 0 < n)
    (a c : Pairing α) :
    chance a c * q 22 ≤ q (width a c / 2 + 20) := by
  induction n using Nat.strong_induction_on generalizing α with
  | h n ih =>
    by_cases hsmall : n < 3
    · have hh : Nonempty a.Ham := Fintype.card_pos_iff.1 (by
        rw [card_ham n hcard hn a]
        unfold cycleCount
        positivity)
      have hw : width a c ≤ 2*n := by
        rw [width, Nat.card_eq_fintype_card]
        exact (Fintype.card_subtype_le _).trans_eq hcard
      calc
        _ ≤ 1 * q 22 := mul_le_mul_of_nonneg_right (chance_le_one a c) (q_pos _).le
        _ = q 22 := one_mul _
        _ ≤ _ := q_mono (by simp) (by simp) (by omega)
    · have hsize : 2 < Fintype.card α := by rw [hcard]; omega
      by_cases hsame : ∃ x, a x = c x
      · obtain ⟨x,h⟩ := hsame
        rw [chance_remove_common (a.ne x).symm rfl h.symm hsize,
          ← width_remove_common (a.ne x).symm rfl h.symm]
        exact ih (n-1) (by omega) (by rw [card_rest (a.ne x).symm, hcard]; omega)
          (by omega) _ _
      push Not at hsame
      obtain ⟨x⟩ : Nonempty α := Fintype.card_pos_iff.1 (by omega)
      have hfull : width a c = 2*n := by
        rw [width, Nat.card_congr (Equiv.subtypeUnivEquiv hsame), Nat.card_eq_fintype_card, hcard]
      rw [hfull, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      let Y := Rest x (a x)
      let y₀ : Y := ⟨c x, c.ne x, (hsame x).symm⟩
      let E : Finset α := {c (a x), a (c x), a (c (a x)), c (a (c x))}
      let L := q (n-1+20)
      let U := q (n-3+20)
      have hLU : L ≤ U := q_mono (by simp) (by simp) (by omega)
      rw [chance_disjoint_expansion x hsize (by omega) hcard, ← mean_mul_const]
      have hy (y : Y) : (if _h : c x = y then 0 else
            chance (a.remove x y y.2.1.symm) (c.remove x y y.2.1.symm)) * q 22 ≤
          (if y ≠ y₀ then 1 else 0) * L +
            (if y.val ∈ E then 1 else 0) * (U-L) := by
        by_cases h0 : y = y₀
        · subst y
          simp [y₀, sub_nonneg.2 hLU, apply_ite]
        have hp0 : c x ≠ y.val := fun h => h0 (Subtype.ext h.symm)
        rw [dif_neg hp0, if_pos h0, one_mul]
        have hrest : Fintype.card (Rest x y.val) = 2*(n-1) := by
          rw [card_rest y.2.1.symm, hcard]
          omega
        have hb := ih (n-1) (by omega) hrest (by omega)
          (a.remove x y y.2.1.symm) (c.remove x y y.2.1.symm)
        by_cases hE : y.val ∈ E
        · rw [if_pos hE, one_mul, add_sub_cancel]
          have hw := width_remove_disjoint hsame y.2.1.symm
          rw [hrest] at hw
          apply hb.trans
          change _ ≤ q (n-3+20)
          exact q_mono (by simp) (by simp) (by omega)
        · rw [if_neg hE, zero_mul, add_zero]
          have hd' (z : Rest x y.val) :
              a.remove x y y.2.1.symm z ≠ c.remove x y y.2.1.symm z := by
            intro he
            apply hE
            simpa [E] using exception_of_equal hsame y.2.1.symm z he
          have hwidth : width (a.remove x y y.2.1.symm) (c.remove x y y.2.1.symm) =
              2*(n-1) := by rw [width, Nat.card_congr (Equiv.subtypeUnivEquiv hd'), Nat.card_eq_fintype_card, hrest]
          rwa [hwidth, Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at hb
      have hcY : Fintype.card Y = 2*n-2 := by rw [card_rest (a.ne x).symm, hcard]
      have hc0 : Fintype.card {y : Y // y ≠ y₀} = 2*n-3 := by
        rw [Fintype.card_subtype_compl (fun y : Y => y = y₀), Fintype.card_subtype_eq, hcY]
        omega
      have hcE : Fintype.card {y : Y // y.val ∈ E} ≤ 4 := by
        have he : E.card ≤ 4 := by
          dsimp [E]
          exact (card_insert_le _ _).trans (Nat.succ_le_succ
            ((card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))))
        refine (Fintype.card_le_of_injective
          (fun z : {y : Y // y.val ∈ E} => (⟨z.val.val,z.2⟩ : E))
          (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun t : E => t.val) h)))).trans ?_
        rwa [Fintype.card_coe]
      refine (mean_mono hy).trans ?_
      rw [mean_add, mean_mul_const, mean_mul_const]
      rw [mean_indicator (fun y : Y => y ≠ y₀), mean_indicator (fun y : Y => y.val ∈ E), hcY]
      rw [← Nat.card_eq_fintype_card] at hc0 hcE
      rw [hc0]
      have h1 : (↑(Nat.card {y : Y // y.val ∈ E}) : ℝ) ≤ 4 := by exact_mod_cast hcE
      have hden : 0 < (↑(2*n-2) : ℝ) := by exact_mod_cast (by omega : 0 < 2*n-2)
      calc
        _ ≤ ↑(2*n-3) / ↑(2*n-2) * L + 4 / ↑(2*n-2) * (U-L) := by
          gcongr
        _ = (↑(2*n-3) * L + 4 * (U-L)) / ↑(2*n-2) := by ring
        _ ≤ _ := q_rec_bound (by omega)

theorem chance_le_width (n : ℕ) (hcard : Fintype.card α = 2*n) (hn : 0 < n)
    (a c : Pairing α) :
    chance a c ≤ (q 22)⁻¹ / Real.sqrt ((width a c / 2 + 20 : ℕ) : ℝ) := by
  have h := (chance_bound n hcard hn a c).trans (q_le_inv_sqrt _ (by omega))
  apply (le_div_iff₀ (q_pos 22)).2 at h
  simpa only [div_eq_mul_inv, mul_comm] using h


end Pairing
end MO427292

/- A simple two-regular graph corresponds to pairings of its incidences with two possible orders of the incidences at each vertex. -/
namespace MO427292

open scoped Classical
open Pairing

variable {α : Type*}

def LocalSimple (q : Pairing (α × Bool)) : Prop :=
  ∀ x : α, (q (x,false)).1 ≠ x ∧ (q (x,true)).1 ≠ x ∧ (q (x,false)).1 ≠ (q (x,true)).1

def stubGraph (q : Pairing (α × Bool)) : SimpleGraph α where
  Adj x y := x ≠ y ∧ ∃ b : Bool, (q (x,b)).1 = y
  symm := ⟨by
    rintro x y ⟨h,b,hb⟩
    refine ⟨h.symm,(q (x,b)).2,?_⟩
    have he : q (x,b) = (y,(q (x,b)).2) := Prod.ext hb rfl
    exact congrArg Prod.fst ((congrArg q.mate he).symm.trans (q.twice _))⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

noncomputable def stubNeighbors (q : Pairing (α × Bool)) (h : LocalSimple q) (x : α) :
    Bool ≃ (stubGraph q).neighborSet x :=
  Equiv.ofBijective
    (fun b => ⟨(q (x,b)).1, by
      refine ⟨?_,b,rfl⟩
      cases b
      · exact (h x).1.symm
      · exact (h x).2.1.symm⟩)
    (by
      constructor
      · intro b c hbc
        have he := congrArg Subtype.val hbc
        cases b <;> cases c
        · rfl
        · exact ((h x).2.2 he).elim
        · exact ((h x).2.2 he.symm).elim
        · rfl
      · rintro ⟨y,_,b,hb⟩
        exact ⟨b,Subtype.ext hb⟩)

theorem stubGraph_regular [Fintype α] (q : Pairing (α × Bool)) (h : LocalSimple q) :
    RegularTwo (stubGraph q) := by
  intro x
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Fintype.card_congr (stubNeighbors q h x)]
  rfl

def withOrders (G : SimpleGraph α) (e : ∀ x, Bool ≃ G.neighborSet x) : Pairing (α × Bool) where
  mate xb :=
    let y := e xb.1 xb.2
    (y.val, (e y.val).symm ⟨xb.1, (show G.Adj xb.1 y.val from y.2).symm⟩)
  involutive xb := by
    rcases xb with ⟨x,b⟩
    let y := e x b
    let t : G.neighborSet y.val := ⟨x, (show G.Adj x y.val from y.2).symm⟩
    change (((e y.val) ((e y.val).symm t)).val,
      (e ((e y.val) ((e y.val).symm t)).val).symm ⟨y.val, _⟩) = (x,b)
    generalize ht : (e y.val) ((e y.val).symm t) = u
    have hu := ht.symm.trans ((e y.val).apply_symm_apply t)
    clear ht
    subst u
    exact Prod.ext rfl ((e x).symm_apply_apply b)
  ne xb hh := by
    have h : (e xb.1 xb.2).val = xb.1 := congrArg Prod.fst hh
    have hxy : G.Adj xb.1 (e xb.1 xb.2).val := (e xb.1 xb.2).2
    exact hxy.ne h.symm

@[simp] theorem withOrders_fst (G : SimpleGraph α) (e : ∀ x, Bool ≃ G.neighborSet x)
    (x : α) (b : Bool) : (withOrders G e (x,b)).1 = (e x b).val := rfl

theorem withOrders_simple (G : SimpleGraph α) (e : ∀ x, Bool ≃ G.neighborSet x) :
    LocalSimple (withOrders G e) := by
  intro x
  simp only [withOrders_fst]
  refine ⟨(show G.Adj x (e x false).val from (e x false).2).ne.symm,
    (show G.Adj x (e x true).val from (e x true).2).ne.symm, ?_⟩
  intro h
  have he := (e x).injective (Subtype.ext h)
  cases he

theorem stubGraph_withOrders (G : SimpleGraph α) (e : ∀ x, Bool ≃ G.neighborSet x) :
    stubGraph (withOrders G e) = G := by
  ext x y
  constructor
  · rintro ⟨_,b,h⟩
    rw [withOrders_fst] at h
    exact h ▸ (e x b).2
  · intro h
    obtain ⟨b,he⟩ := (e x).surjective ⟨y,h⟩
    exact ⟨h.ne,b,congrArg Subtype.val he⟩

theorem withOrders_stubGraph (q : Pairing (α × Bool)) (h : LocalSimple q) :
    withOrders (stubGraph q) (stubNeighbors q h) = q := by
  apply Pairing.ext
  rintro ⟨x,b⟩
  refine Prod.ext (by rfl) ?_
  let e := stubNeighbors q h (q (x,b)).1
  let t : (stubGraph q).neighborSet (q (x,b)).1 :=
    ⟨x, (show (stubGraph q).Adj x (q (x,b)).1 from (stubNeighbors q h x b).2).symm⟩
  change e.symm t = (q (x,b)).2
  apply e.injective
  have he : t = e (q (x,b)).2 := by
    apply Subtype.ext
    change x = (q ((q (x,b)).1,(q (x,b)).2)).1
    exact (congrArg Prod.fst (q.twice (x,b))).symm
  exact (e.apply_symm_apply t).trans he

noncomputable def stubEquiv [Fintype α] :
    {q : Pairing (α × Bool) // LocalSimple q} ≃
      Σ G : {G : SimpleGraph α // RegularTwo G}, ∀ x, Bool ≃ G.val.neighborSet x :=
  Equiv.ofBijective (fun q => ⟨⟨stubGraph q.val, stubGraph_regular q.val q.2⟩,
    stubNeighbors q.val q.2⟩) (by
    constructor
    · intro q p hp
      let h (z : Σ G : {G : SimpleGraph α // RegularTwo G}, ∀ x, Bool ≃ G.val.neighborSet x) :
          Pairing (α × Bool) := withOrders z.1.val z.2
      have h1 := congrArg h hp
      exact Subtype.ext ((withOrders_stubGraph q.val q.2).symm.trans
        (h1.trans (withOrders_stubGraph p.val p.2)))
    · rintro ⟨⟨G,hG⟩,e⟩
      let q := withOrders G e
      have h : LocalSimple q := withOrders_simple G e
      refine ⟨⟨q,h⟩, ?_⟩
      have he : stubGraph q = G := stubGraph_withOrders G e
      have h' : (⟨stubGraph q,stubGraph_regular q h⟩ : {F : SimpleGraph α // RegularTwo F}) =
          ⟨G,hG⟩ := Subtype.ext he
      apply Sigma.ext h'
      have haux (F : SimpleGraph α) (hF : F = G)
          (f : ∀ x, Bool ≃ F.neighborSet x)
          (hf : ∀ (x : α) (b : Bool), (f x b).val = (e x b).val) : HEq f e := by
        subst F
        apply heq_of_eq
        funext x
        apply Equiv.ext
        intro b
        exact Subtype.ext (hf x b)
      exact haux _ he _ (fun _ _ => rfl))

theorem card_stub [Fintype α] :
    Fintype.card {q : Pairing (α × Bool) // LocalSimple q} =
      Fintype.card {G : SimpleGraph α // RegularTwo G} * 2 ^ Fintype.card α := by
  rw [Fintype.card_congr stubEquiv, Fintype.card_sigma]
  have he (G : {G : SimpleGraph α // RegularTwo G}) (x : α) :
      Fintype.card (Bool ≃ G.val.neighborSet x) = 2 := by
    let e : Bool ≃ G.val.neighborSet x := Fintype.equivOfCardEq (by
      rw [Fintype.card_bool, SimpleGraph.card_neighborSet_eq_degree, G.2])
    let g : Equiv.Perm Bool ≃ (Bool ≃ G.val.neighborSet x) := {
      toFun := fun p => p.trans e
      invFun := fun p => p.trans e.symm
      left_inv := by intro p; ext t; simp
      right_inv := by intro p; ext t; simp }
    rw [← Fintype.card_congr g, Fintype.card_perm, Fintype.card_bool]
    decide
  simp [Fintype.card_pi, he]

noncomputable def simpleStubProbability (n : ℕ) : ℝ :=
  mean (fun q : Pairing (Fin n × Bool) => if LocalSimple q then 1 else 0)

end MO427292

/- Each Hamiltonian graph contributes once when every marked cycle is counted with the reciprocal of the number of choices. -/
namespace MO427292

open scoped Classical
open Pairing Finset

def Split {α : Type*} (a c : Pairing α) : Prop := ∀ x, a x ≠ c x

theorem split_disjoint {α : Type*} {a c : Pairing α} (h : Split a c) :
    Disjoint a.graph c.graph := by
  rw [disjoint_iff_inf_le]
  intro x y hxy
  have ha : a x = y := hxy.1
  have hc : c x = y := hxy.2
  exact h x (ha.trans hc.symm)

theorem split_regular {α : Type*} [Fintype α] {a c : Pairing α} (h : Split a c) :
    RegularTwo (a.graph ⊔ c.graph) := by
  intro x
  rw [degree_ncard]
  have he : (a.graph ⊔ c.graph).neighborSet x = {a x,c x} := by
    ext y
    change a x = y ∨ c x = y ↔ _
    simp [eq_comm]
  rw [he, Set.ncard_pair (h x)]

theorem complement_degree_one {α : Type*} [Fintype α] {G : SimpleGraph α}
    (hG : RegularTwo G) {a : Pairing α} (ha : a.graph ≤ G) :
    ∀ x, (G \ a.graph).degree x = 1 := by
  intro x
  have hs : a.graph.neighborFinset x ⊆ G.neighborFinset x := by
    intro y hy
    simp only [SimpleGraph.mem_neighborFinset] at hy ⊢
    exact ha hy
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_sdiff,
    card_sdiff_of_subset hs, SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.card_neighborFinset_eq_degree, hG, Pairing.graph_degree]

noncomputable def compPairing {α : Type*} [Fintype α] {G : SimpleGraph α}
    (hG : RegularTwo G) {a : Pairing α} (ha : a.graph ≤ G) : Pairing α :=
  ofDegreeOne (G \ a.graph) (fun x => by
    simpa only [degree_ncard] using complement_degree_one hG ha x)

@[simp] theorem graph_compPairing {α : Type*} [Fintype α] {G : SimpleGraph α}
    (hG : RegularTwo G) {a : Pairing α} (ha : a.graph ≤ G) :
    (compPairing hG ha).graph = G \ a.graph := graph_ofDegreeOne _ _

theorem compPairing_split {α : Type*} [Fintype α] {G : SimpleGraph α}
    (hG : RegularTwo G) {a : Pairing α} (ha : a.graph ≤ G) :
    Split a (compPairing hG ha) := by
  intro x he
  have h : (compPairing hG ha).graph.Adj x (compPairing hG ha x) := rfl
  rw [graph_compPairing, SimpleGraph.sdiff_adj] at h
  exact h.2 he

theorem split_eq_sup {α : Type*} [Fintype α] {a c : Pairing α}
    (h : Split a c) :
    compPairing (split_regular h) (le_sup_left : a.graph ≤ a.graph ⊔ c.graph) = c := by
  have hg : (compPairing (split_regular h) (le_sup_left : a.graph ≤ a.graph ⊔ c.graph)).graph =
      c.graph := by
    rw [graph_compPairing]
    ext x y
    change (a x = y ∨ c x = y) ∧ ¬ a x = y ↔ c x = y
    exact ⟨fun hh => hh.1.resolve_left hh.2,
      fun hc => ⟨Or.inr hc, fun ha => h x (ha.trans hc.symm)⟩⟩
  apply Pairing.ext
  intro x
  let d := compPairing (split_regular h) (le_sup_left : a.graph ≤ a.graph ⊔ c.graph)
  have ha : d.graph.Adj x (d x) := rfl
  have he : d.graph.Adj x (d x) = c.graph.Adj x (d x) :=
    congrArg (fun G : SimpleGraph α => G.Adj x (d x)) hg
  exact (show c x = d x from he.mp ha).symm

abbrev HamiltonChoices {α : Type*} (a : Pairing α) (G : SimpleGraph α) :=
  {b : a.Ham // b.val.graph ≤ G}

noncomputable def markedEquiv {α : Type*} [Fintype α] (a : Pairing α) :
    (Σ b : a.Ham, {c : Pairing α // Split b.val c}) ≃
      (Σ G : {F : SimpleGraph α // RegularTwo F}, HamiltonChoices a G.val) :=
  Equiv.ofBijective
    (fun p => ⟨⟨p.1.val.graph ⊔ p.2.val.graph, split_regular p.2.2⟩, ⟨p.1,le_sup_left⟩⟩) (by
      constructor
      · rintro ⟨b,c⟩ ⟨b',c'⟩ h
        let f (p : Σ G : {F : SimpleGraph α // RegularTwo F}, HamiltonChoices a G.val) :
            a.Ham := p.2.val
        have he : b = b' := congrArg f h
        subst b'
        let g (p : Σ G : {F : SimpleGraph α // RegularTwo F}, HamiltonChoices a G.val) :
            Pairing α := compPairing p.1.2 p.2.2
        have hg := congrArg g h
        change compPairing (split_regular c.2) (le_sup_left : b.val.graph ≤ b.val.graph ⊔ c.val.graph) =
          compPairing (split_regular c'.2) (le_sup_left : b.val.graph ≤ b.val.graph ⊔ c'.val.graph) at hg
        rw [split_eq_sup c.2, split_eq_sup c'.2] at hg
        exact Sigma.ext rfl (heq_of_eq (Subtype.ext hg))
      · rintro ⟨⟨G,hG⟩,b⟩
        let c := compPairing hG b.2
        let h : Split b.val.val c := compPairing_split hG b.2
        refine ⟨⟨b.val,⟨c,h⟩⟩, ?_⟩
        have he : b.val.val.graph ⊔ c.graph = G := by
          rw [show c.graph = _ from graph_compPairing hG b.2]
          ext x y
          change b.val.val.graph.Adj x y ∨ (G.Adj x y ∧ ¬ b.val.val.graph.Adj x y) ↔ _
          exact ⟨fun hh => hh.elim (fun h => b.2 h) And.left, fun hg =>
            (em (b.val.val.graph.Adj x y)).imp id (fun hn => ⟨hg,hn⟩)⟩
        have he' : (⟨_,split_regular h⟩ : {F : SimpleGraph α // RegularTwo F}) = ⟨G,hG⟩ :=
          Subtype.ext he
        apply Sigma.ext he'
        let G' : {F : SimpleGraph α // RegularTwo F} := ⟨G,hG⟩
        have haux (K : {F : SimpleGraph α // RegularTwo F}) (hk : K = G')
            (v : HamiltonChoices a K.val) (hv : v.val = b.val) :
            HEq v b := by
          subst K
          exact heq_of_eq (Subtype.ext hv)
        exact haux _ he' _ rfl)

theorem sum_reciprocal_choices {α : Type*} [Fintype α] (a : Pairing α) (G : SimpleGraph α) :
    (∑ _ : HamiltonChoices a G, ((Fintype.card (HamiltonChoices a G) : ℝ)⁻¹)) =
      if Nonempty (HamiltonChoices a G) then 1 else 0 := by
  simp only [sum_const, card_univ, nsmul_eq_mul]
  by_cases h : Nonempty (HamiltonChoices a G)
  · rw [if_pos h]
    exact mul_inv_cancel₀ (by positivity)
  · have : IsEmpty (HamiltonChoices a G) := not_nonempty_iff.mp h
    simp [h]

theorem card_marked (m : ℕ) (hm : 0 < m) :
    (Fintype.card (GoodFactor m true) : ℝ) =
      ∑ b : (base (Fin m)).Ham, ∑ c : {d : Pairing (Fin m × Bool) // Split b.val d},
        ((Fintype.card (HamiltonChoices (base (Fin m)) (b.val.graph ⊔ c.val.graph)) : ℝ)⁻¹) := by
  let a := base (Fin m)
  let f (p : Σ G : {F : SimpleGraph (Fin m × Bool) // RegularTwo F}, HamiltonChoices a G.val) :
      ℝ := ((Fintype.card (HamiltonChoices a p.1.val) : ℝ)⁻¹)
  have h := Fintype.sum_equiv (markedEquiv a) (fun p => f ((markedEquiv a) p)) f (fun _ => rfl)
  simp only [Fintype.sum_sigma] at h
  change _ = ∑ b : a.Ham, ∑ c : {d : Pairing (Fin m × Bool) // Split b.val d},
      ((Fintype.card (HamiltonChoices a (b.val.graph ⊔ c.val.graph)) : ℝ)⁻¹)
  change (∑ b : a.Ham, ∑ c : {d : Pairing (Fin m × Bool) // Split b.val d},
      ((Fintype.card (HamiltonChoices a (b.val.graph ⊔ c.val.graph)) : ℝ)⁻¹)) =
    ∑ G : {F : SimpleGraph (Fin m × Bool) // RegularTwo F},
      ∑ _ : HamiltonChoices a G.val, ((Fintype.card (HamiltonChoices a G.val) : ℝ)⁻¹) at h
  rw [h]
  simp_rw [sum_reciprocal_choices]
  let HG := {G : {F : SimpleGraph (Fin m × Bool) // RegularTwo F} //
    Nonempty (HamiltonChoices a G.val)}
  have hcard : Fintype.card (GoodFactor m true) = Fintype.card HG := by
    apply Fintype.card_congr
    refine (Equiv.subtypeEquivRight ?_).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter
        (RegularTwo (α := Fin m × Bool))
        (fun G => Nonempty (HamiltonChoices a G))).symm
    intro G
    simp only [true_implies, and_congr_right_iff]
    intro _
    rw [attach_hamiltonian_iff hm]
    constructor
    · rintro ⟨b,hb,ht⟩
      exact ⟨⟨⟨b,ht⟩,hb⟩⟩
    · rintro ⟨⟨b,hb⟩⟩
      exact ⟨b.val,hb,b.2⟩
  rw [hcard, Fintype.card_subtype]
  simp

end MO427292

/- The scaled probability is the Stirling factor times a ratio of two finite averages. -/
namespace MO427292

open scoped Classical
open OMA.S_mo_427292
open Filter Topology

noncomputable def stubAverage (m : ℕ) : ℝ :=
  mean (fun q : Pairing ((Fin m × Bool) × Bool) => if LocalSimple q then 1 else 0)

noncomputable def markedAverage (m : ℕ) : ℝ :=
  (Fintype.card (GoodFactor m true) : ℝ) / (cycleCount m * (pairCount m : ℝ))

theorem card_factor_denominator (m : ℕ) :
    (Fintype.card (GoodFactor m false) : ℝ) =
      pairCount (2*m) * stubAverage m / 2^(2*m) := by
  let I := Fin m × Bool
  have hc : Fintype.card I = 2*m := by simp [I, mul_comm]
  have hcc : Fintype.card (I × Bool) = 2*(2*m) := by simp [hc, mul_comm]
  have hfactor : Fintype.card (GoodFactor m false) =
      Fintype.card {G : SimpleGraph I // RegularTwo G} := by
    apply Fintype.card_congr (Equiv.subtypeEquivRight _)
    intro G
    change RegularTwo G ∧ (false = true → (attach G).IsHamiltonian) ↔ RegularTwo G
    exact ⟨And.left, fun h => ⟨h, fun hfalse => Bool.noConfusion hfalse⟩⟩
  have hcard := card_stub (α := I)
  rw [hc] at hcard
  simp only [← Nat.card_eq_fintype_card] at hfactor hcard ⊢
  rw [← hfactor] at hcard
  have hpair := Pairing.card_pairing (2*m) hcc
  simp only [← Nat.card_eq_fintype_card] at hpair
  unfold stubAverage
  rw [mean_indicator, ← Nat.card_eq_fintype_card, hpair, hcard]
  push_cast
  have hpos : (0 : ℝ) < pairCount (2*m) := by exact_mod_cast pairCount_pos (2*m)
  field_simp

theorem scaled_probability (m : ℕ) :
    Real.sqrt (3*m) * P m = factor m * (markedAverage m / stubAverage m) := by
  rw [P_eq_factor, card_factor_denominator]
  unfold factor markedAverage
  have hpc : (0 : ℝ) < pairCount m := by exact_mod_cast pairCount_pos m
  have hpc' : (0 : ℝ) < pairCount (2*m) := by exact_mod_cast pairCount_pos (2*m)
  have hcc : (0 : ℝ) < cycleCount m := by unfold cycleCount; positivity
  by_cases h : stubAverage m = 0
  · simp [h]
  · field_simp

theorem tendsto_from_average_limits
    {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (h₁ : Tendsto markedAverage atTop (𝓝 c))
    (h₂ : Tendsto stubAverage atTop (𝓝 d)) :
    type_of% @OMA.S_mo_427292.main := by
  refine ⟨(Real.sqrt 6 * Real.sqrt Real.pi / 2) * (c/d), by positivity, ?_⟩
  apply (tendsto_factor.mul (h₁.div h₂ hd.ne')).congr
  intro m
  exact (scaled_probability m).symm

end MO427292

/- Every switch selects whole alternating components. -/
namespace MO427292

open Pairing
open scoped Classical

variable {α : Type*}

abbrev Coloring (a c : Pairing α) :=
  {f : α → Bool // (∀ x, f (a x) = f x) ∧ (∀ x, f (c x) = f x)}

def switch (a c : Pairing α) (f : Coloring a c) : Pairing α where
  mate x := if f.val x then c x else a x
  involutive x := by
    by_cases h : f.val x = true
    · simp [h, f.2.2 x]
    · simp [h, f.2.1 x]
  ne x := by
    by_cases h : f.val x = true
    · simpa [h] using c.ne x
    · simpa [h] using a.ne x

theorem switch_le (a c : Pairing α) (f : Coloring a c) :
    (switch a c f).graph ≤ a.graph ⊔ c.graph := by
  intro x y h
  change (if f.val x then c x else a x) = y at h
  change a x = y ∨ c x = y
  split_ifs at h <;> tauto

noncomputable def switchEquiv (a c : Pairing α) (h : Split a c) :
    Coloring a c ≃ {b : Pairing α // b.graph ≤ a.graph ⊔ c.graph} :=
  Equiv.ofBijective (fun f => ⟨switch a c f, switch_le a c f⟩) (by
    constructor
    · intro f g he
      apply Subtype.ext
      funext x
      have hh := congrArg (fun p : {b : Pairing α // b.graph ≤ a.graph ⊔ c.graph} =>
        p.val x) he
      change (if f.val x then c x else a x) = (if g.val x then c x else a x) at hh
      cases hf : f.val x <;> cases hg : g.val x <;> simp [hf, hg] at hh ⊢
      · exact h x hh
      · exact h x hh.symm
    · intro b
      have hb (x : α) : a x = b.val x ∨ c x = b.val x :=
        b.2 (show b.val.graph.Adj x (b.val x) from rfl)
      let f (x : α) : Bool := decide (b.val x = c x)
      have hc (x : α) : f (c x) = f x := by
        have he : b.val (c x) = x ↔ b.val x = c x := b.val.apply_eq_iff
        simp [f, he]
      have ha (x : α) : f (a x) = f x := by
        have aux (x : α) : b.val x = c x ↔ ¬ b.val x = a x := by
          constructor
          · intro he hx
            exact h x (hx.symm.trans he)
          · intro he
            exact ((hb x).resolve_left (fun h => he h.symm)).symm
        have he : b.val (a x) = x ↔ b.val x = a x := b.val.apply_eq_iff
        simp [f, aux (a x), aux x, he]
      refine ⟨⟨f,ha,hc⟩, Subtype.ext (Pairing.ext (fun x => ?_))⟩
      change (if f x then c x else a x) = b.val x
      by_cases hx : b.val x = c x
      · simp [f,hx]
      · have he := (hb x).resolve_right (fun hh => hx hh.symm)
        simp [f,hx,he])

theorem switch_width (a c : Pairing α) (h : Split a c) (f : Coloring a c) :
    a.width (switch a c f) = Nat.card {x : α // f.val x = true} := by
  unfold Pairing.width
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro x
  change a x ≠ (if f.val x then c x else a x) ↔ _
  cases f.val x <;> simp [h x]

theorem switch_count {α : Type*} [Fintype α] {a b c : Pairing α} (h : Split b c) :
    Fintype.card (HamiltonChoices a (b.graph ⊔ c.graph)) =
      Fintype.card {f : Coloring b c // a.Together (switch b c f)} := by
  let e := (switchEquiv b c h).subtypeEquiv
    (p := fun f => a.Together (switch b c f))
    (q := fun d => a.Together d.val) (fun _ => Iff.rfl)
  let sw : {d : {d : Pairing α // d.graph ≤ b.graph ⊔ c.graph} // a.Together d.val} ≃
      HamiltonChoices a (b.graph ⊔ c.graph) := {
      toFun := fun d => ⟨⟨d.val.val, d.2⟩,d.val.2⟩
      invFun := fun d => ⟨⟨d.val.val,d.2⟩, d.val.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Fintype.card_congr (e.trans sw)).symm

end MO427292

/- The insertion choices represent the uniform pairing law, and deleting the last pair preserves the uniform alternating-cycle law. -/
namespace MO427292

open scoped Classical

abbrev Ends (n : ℕ) := Fin n × Bool

namespace Pairing

variable {α β γ : Type*}

theorem relabel_trans (a : Pairing α) (e : α ≃ β) (f : β ≃ γ) :
    (a.relabel e).relabel f = a.relabel (e.trans f) := by
  apply ext
  intro x
  rfl

@[simp] theorem relabel_refl (a : Pairing α) : a.relabel (Equiv.refl α) = a := rfl

theorem relabel_eq_iff (a : Pairing α) (b : Pairing β) (e : α ≃ β) :
    a.relabel e = b ↔ ∀ x, e (a x) = b (e x) := by
  constructor
  · intro h x
    rw [← h, relabel_apply]
  · intro h
    apply ext
    intro x
    obtain ⟨x,rfl⟩ := e.surjective x
    rw [relabel_apply, h]

theorem relabel_put {x y : α} [DecidablePred (fun z => z ≠ x ∧ z ≠ y)] (hxy : x ≠ y) (a : Pairing (Rest x y))
    (e : Equiv.Perm (Rest x y)) :
    (put x y hxy a).relabel (e.extendDomain (Equiv.refl _)) =
      put x y hxy (a.relabel e) := by
  apply (relabel_eq_iff _ _ _).2
  intro z
  let E := e.extendDomain (Equiv.refl (Rest x y))
  have hx : E x = x := Equiv.Perm.extendDomain_apply_not_subtype _ _ (fun h => h.1 rfl)
  have hy : E y = y := Equiv.Perm.extendDomain_apply_not_subtype _ _ (fun h => h.2 rfl)
  by_cases h : z = x
  · subst z
    change E _ = put _ _ _ _ (E _)
    simp [hx, hy]
  by_cases h' : z = y
  · subst z
    change E _ = put _ _ _ _ (E _)
    simp [hx, hy]
  let t : Rest x y := ⟨z,h,h'⟩
  change E (put x y hxy a t) = put x y hxy (a.relabel e) (E t)
  have hr (t : Rest x y) : E t = (e t).val := Equiv.Perm.extendDomain_apply_image _ _ t
  rw [put_rest, hr, hr, put_rest, relabel_apply]

theorem relabel_splice {x y : α} [DecidablePred (fun z => z ≠ x ∧ z ≠ y)] (hxy : x ≠ y) (a : Pairing (Rest x y))
    (e : Equiv.Perm (Rest x y)) (t : Rest x y) :
    (splice hxy a t).relabel (e.extendDomain (Equiv.refl _)) =
      splice hxy (a.relabel e) (e t) := by
  unfold splice
  rw [← relabel_put, relabel_trans, relabel_trans]
  congr 1
  let E := e.extendDomain (Equiv.refl (Rest x y))
  have hy : E y = y := Equiv.Perm.extendDomain_apply_not_subtype _ _ (fun h => h.2 rfl)
  have ht : E t = (e t).val := Equiv.Perm.extendDomain_apply_image _ _ t
  apply Equiv.ext
  intro z
  change E (Equiv.swap y t z) = Equiv.swap y (e t).val (E z)
  by_cases hz : z = y
  · rw [hz, Equiv.swap_apply_left, hy, Equiv.swap_apply_left, ht]
  by_cases hz' : z = t.val
  · rw [hz', Equiv.swap_apply_right, hy, ht, Equiv.swap_apply_right]
  rw [Equiv.swap_apply_of_ne_of_ne hz hz',
    Equiv.swap_apply_of_ne_of_ne (fun h => hz (E.injective (h.trans hy.symm)))
      (fun h => hz' (E.injective (h.trans ht.symm)))]

end Pairing

open Pairing

def newest (n : ℕ) (b : Bool) : Ends (n+1) := (Fin.last n,b)

theorem newest_ne (n : ℕ) : newest n false ≠ newest n true := by
  intro h
  have he := congrArg (fun t : Ends (n+1) => t.2) h
  cases he

def prefixEquiv (n : ℕ) :
    Ends n ≃ Rest (newest n false) (newest n true) where
  toFun z := ⟨(z.1.castSucc,z.2), fun h => by
    have he := congrArg (fun t : Ends (n+1) => t.1.val) h
    have := z.1.isLt
    change z.1.val = n at he
    omega, fun h => by
    have he := congrArg (fun t : Ends (n+1) => t.1.val) h
    have := z.1.isLt
    change z.1.val = n at he
    omega⟩
  invFun z := (z.val.1.castLT (by
    by_contra! h
    have he : z.val.1 = Fin.last n := Fin.ext (by
      have := z.val.1.isLt
      change z.val.1.val = n
      omega)
    have hh : z.val = (Fin.last n,z.val.2) := Prod.ext he rfl
    cases hb : z.val.2
    · exact z.2.1 (by simpa [hb,newest] using hh)
    · exact z.2.2 (by simpa [hb,newest] using hh)), z.val.2)
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem prefixEquiv_val (n : ℕ) (z : Ends n) :
    (prefixEquiv n z).val = (z.1.castSucc,z.2) := rfl


theorem base_prefix (n : ℕ) :
    (base (Fin n)).relabel (prefixEquiv n) =
      (base (Fin (n+1))).remove (newest n false) (newest n true) (newest_ne n) := by
  apply (relabel_eq_iff _ _ _).2
  intro z
  apply Subtype.ext
  rw [remove_val_of_pair _ (newest_ne n) (by rfl)]
  rfl

noncomputable def expand (n : ℕ) : Option (Ends n) × Pairing (Ends n) ≃ Pairing (Ends (n+1)) :=
  (Equiv.prodCongr (Equiv.optionCongr (prefixEquiv n)) (congr (prefixEquiv n))).trans
    (expansionEquiv (newest_ne n)).symm

@[simp] theorem expand_none (n : ℕ) (a : Pairing (Ends n)) :
    expand n (none,a) =
      put (newest n false) (newest n true) (newest_ne n) (a.relabel (prefixEquiv n)) := rfl

@[simp] theorem expand_some (n : ℕ) (a : Pairing (Ends n)) (z : Ends n) :
    expand n (some z,a) =
      splice (newest_ne n) (a.relabel (prefixEquiv n)) (prefixEquiv n z) := rfl

noncomputable def liftEndPerm (n : ℕ) (e : Equiv.Perm (Ends n)) : Equiv.Perm (Ends (n+1)) :=
  e.extendDomain (prefixEquiv n)

theorem expand_relabel (n : ℕ) (e : Equiv.Perm (Ends n)) (a : Pairing (Ends n))
    (s : Option (Ends n)) :
    (expand n (s,a)).relabel (liftEndPerm n e) = expand n (s.map e, a.relabel e) := by
  let d : Equiv.Perm (Rest (newest n false) (newest n true)) := (prefixEquiv n).symm.trans (e.trans (prefixEquiv n))
  have hd : (prefixEquiv n).trans d = e.trans (prefixEquiv n) := by apply Equiv.ext; intro z; simp [d]
  have he : (a.relabel (prefixEquiv n)).relabel d = (a.relabel e).relabel (prefixEquiv n) := by
    rw [relabel_trans, relabel_trans, hd]
  have h : d.extendDomain (Equiv.refl _) = liftEndPerm n e := by
    apply Equiv.ext
    intro z
    by_cases hz : z ≠ newest n false ∧ z ≠ newest n true
    · obtain ⟨x,hx⟩ := (prefixEquiv n).surjective ⟨z,hz⟩
      have hv : (prefixEquiv n x).val = z := congrArg Subtype.val hx
      subst z
      calc
        _ = (d (prefixEquiv n x)).val :=
          Equiv.Perm.extendDomain_apply_image d (Equiv.refl _) (prefixEquiv n x)
        _ = (prefixEquiv n (e x)).val := by simp [d]
        _ = _ := (Equiv.Perm.extendDomain_apply_image e (prefixEquiv n) x).symm
    · exact (Equiv.Perm.extendDomain_apply_not_subtype d (Equiv.refl _) hz).trans
        ((Equiv.Perm.extendDomain_apply_not_subtype e (prefixEquiv n) hz).symm)
  cases s with
  | none => rw [expand_none, ← h, relabel_put, he]; rfl
  | some z =>
    rw [expand_some, ← h, relabel_splice, he]
    simp [d]

theorem liftEndPerm_base (n : ℕ) (e : Equiv.Perm (Ends n))
    (h : (base (Fin n)).relabel e = base (Fin n)) :
    (base (Fin (n+1))).relabel (liftEndPerm n e) = base (Fin (n+1)) := by
  have hb : expand n (none,base (Fin n)) = base (Fin (n+1)) := by
    rw [expand_none, base_prefix]
    exact put_remove (base (Fin (n+1))) (newest_ne n) (by rfl)
  rw [← hb, expand_relabel, h]
  rfl

theorem liftEndPerm_newest (n : ℕ) (e : Equiv.Perm (Ends n)) (b : Bool) :
    liftEndPerm n e (newest n b) = newest n b := by
  apply Equiv.Perm.extendDomain_apply_not_subtype
  cases b with
  | false => exact fun h => h.1 rfl
  | true => exact fun h => h.2 rfl

def flipBits : Equiv.Perm Bool :=
  ⟨Bool.not, Bool.not, by decide, by decide⟩

def canonRoot {n : ℕ} (z : Ends n) : Ends n :=
  (⟨n-1, by have := z.1.isLt; omega⟩, false)

noncomputable def orient {n : ℕ} (s : Option (Ends n)) : Equiv.Perm (Ends n) :=
  match s with
  | none => Equiv.refl _
  | some z => Equiv.prodCongr (Equiv.swap (canonRoot z).1 z.1)
      (if z.2 then flipBits else Equiv.refl Bool)

theorem orient_root {n : ℕ} (z : Ends n) : orient (some z) (canonRoot z) = z := by
  apply Prod.ext
  · exact Equiv.swap_apply_left _ _
  · cases hz : z.2 <;> simp [orient, canonRoot, flipBits, hz]

theorem orient_base {n : ℕ} (s : Option (Ends n)) :
    (base (Fin n)).relabel (orient s) = base (Fin n) := by
  cases s with
  | none => rfl
  | some z =>
    apply (relabel_eq_iff _ _ _).2
    intro t
    cases hz : z.2 <;> simp [orient, hz, flipBits]

def Code : ℕ → Type
  | 0 => Unit
  | n+1 => Option (Ends n) × Code n

noncomputable instance codeFintype (n : ℕ) : Fintype (Code n) :=
  match n with
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 => @instFintypeProd _ _ inferInstance (codeFintype n)

noncomputable def codeTwist (n : ℕ) :
    Option (Ends n) × Pairing (Ends n) ≃ Option (Ends n) × Pairing (Ends n) where
  toFun p := (p.1, p.2.relabel (orient p.1))
  invFun p := (p.1, p.2.relabel (orient p.1).symm)
  left_inv p := Prod.ext rfl ((Pairing.congr (orient p.1)).left_inv p.2)
  right_inv p := Prod.ext rfl ((Pairing.congr (orient p.1)).right_inv p.2)

def emptyPairing : Pairing (Ends 0) := ⟨id, fun _ => rfl, isEmptyElim⟩

noncomputable def codeEquiv : (n : ℕ) → Code n ≃ Pairing (Ends n)
  | 0 => {
      toFun := fun _ => emptyPairing
      invFun := fun _ => ()
      left_inv := fun _ => rfl
      right_inv := fun _ => Pairing.ext fun z => isEmptyElim z }
  | n+1 =>
    (Equiv.prodCongr (Equiv.refl _) (codeEquiv n)).trans ((codeTwist n).trans (expand n))

noncomputable def canonical : (n : ℕ) → Code n → Pairing (Ends n)
  | 0, _ => emptyPairing
  | n+1, (s,c) => expand n (s.map canonRoot, canonical n c)

theorem code_conjugate (n : ℕ) (c : Code n) :
    ∃ e : Equiv.Perm (Ends n),
      (base (Fin n)).relabel e = base (Fin n) ∧
      (canonical n c).relabel e = codeEquiv n c ∧
      ∀ z : Ends n, e (canonRoot z) = canonRoot z := by
  induction n with
  | zero => exact ⟨Equiv.refl _, rfl, rfl, fun _ => rfl⟩
  | succ n ih =>
    rcases c with ⟨s,c⟩
    obtain ⟨e,he,hq,hr⟩ := ih c
    let d := e.trans (orient s)
    have hd : (base (Fin n)).relabel d = base (Fin n) := by
      rw [← relabel_trans, he, orient_base]
    refine ⟨liftEndPerm n d, liftEndPerm_base n d hd, ?_, ?_⟩
    · change (expand n (s.map canonRoot, canonical n c)).relabel (liftEndPerm n d) =
        expand n (s, (codeEquiv n c).relabel (orient s))
      rw [expand_relabel, ← relabel_trans, hq]
      congr 1
      refine Prod.ext ?_ rfl
      cases s with
      | none => rfl
      | some z =>
        simp only [Option.map_some, Option.some.injEq]
        change orient (some z) (e (canonRoot z)) = z
        rw [hr, orient_root]
    · intro z
      have hh : canonRoot z = newest n false := by
        apply Prod.ext (Fin.ext _) rfl
        simp [canonRoot]
      rw [hh, liftEndPerm_newest]

theorem mean_canonical (n : ℕ) (f : Pairing (Ends n) → ℝ)
    (hf : ∀ (e : Equiv.Perm (Ends n)) (a : Pairing (Ends n)),
      (base (Fin n)).relabel e = base (Fin n) → f (a.relabel e) = f a) :
    mean f = mean (fun c : Code n => f (canonical n c)) := by
  rw [← mean_equiv (codeEquiv n)]
  apply congrArg mean
  funext c
  obtain ⟨e,he,hr,_⟩ := code_conjugate n c
  rw [← hr, hf _ _ he]

noncomputable def relabelHam {α β : Type*} (a : Pairing α) (e : α ≃ β) :
    a.Ham ≃ (a.relabel e).Ham :=
  (Pairing.congr e).subtypeEquiv (fun b => (together_relabel e a b).symm)

noncomputable def expandHam (n : ℕ) (hn : 0 < n) :
    Ends n × (base (Fin n)).Ham ≃ (base (Fin (n+1))).Ham := by
  let a := base (Fin (n+1))
  let x := newest n false
  have hsize : 2 < Fintype.card (Ends (n+1)) := by simp; omega
  have he : (base (Fin n)).Ham ≃ (a.remove x (a x) (a.ne x).symm).Ham := by
    have hp : (base (Fin n)).relabel (prefixEquiv n) = a.remove x (a x) (a.ne x).symm :=
      base_prefix n
    exact (relabelHam (base (Fin n)) (prefixEquiv n)).trans
      ((Equiv.refl _).subtypeEquiv (fun b => by change ((base (Fin n)).relabel (prefixEquiv n)).Together b ↔ _; rw [hp]; rfl))
  exact (Equiv.prodCongr (prefixEquiv n) he).trans (hamExpansion a x hsize)

theorem mean_project_ham (n : ℕ) (hn : 0 < n)
    (f : (base (Fin n)).Ham → ℝ) :
    mean (fun b : (base (Fin (n+1))).Ham => f ((expandHam n hn).symm b).2) = mean f := by
  rw [← mean_equiv (expandHam n hn), mean_prod]
  simp only [Equiv.symm_apply_apply]
  have : Nonempty (Ends n) := ⟨⟨⟨0,hn⟩,false⟩⟩
  exact mean_const _


end MO427292

namespace MO427292

open Pairing Finset
open scoped Classical

noncomputable def event {α : Type*} [Fintype α] (p : α → Prop) : ℝ :=
  mean fun x => if p x then 1 else 0

theorem event_nonneg {α : Type*} [Fintype α] (p : α → Prop) : 0 ≤ event p :=
  mean_nonneg fun x => by split_ifs <;> norm_num

theorem event_le_one {α : Type*} [Fintype α] (p : α → Prop) : event p ≤ 1 := by
  by_cases h : Nonempty α
  · rw [← mean_const (α := α) 1]
    exact mean_mono fun x => by split_ifs <;> norm_num
  · letI := not_nonempty_iff.mp h
    simp [event, mean]

theorem event_mono {α : Type*} [Fintype α] {p q : α → Prop} (h : ∀ x, p x → q x) :
    event p ≤ event q :=
  mean_mono fun x => by split_ifs with hp hq <;> norm_num <;> exact hq (h x hp)

theorem event_iff {α : Type*} [Fintype α] {p q : α → Prop} (h : ∀ x, p x ↔ q x) :
    event p = event q := le_antisymm (event_mono fun x => (h x).mp) (event_mono fun x => (h x).mpr)

theorem event_compl {α : Type*} [Fintype α] [Nonempty α] (p : α → Prop) :
    event (fun x => ¬ p x) = 1 - event p := by
  apply eq_sub_of_add_eq
  calc
    event (fun x => ¬ p x) + event p = mean (fun _ : α => 1) := by
      rw [event, event, ← mean_add]
      congr 1
      funext x
      by_cases h : p x <;> simp [h]
    _ = 1 := mean_const 1

theorem event_or_le {α : Type*} [Fintype α] (p q : α → Prop) :
    event (fun x => p x ∨ q x) ≤ event p + event q := by
  unfold event
  rw [← mean_add]
  exact mean_mono fun x => by by_cases hp : p x <;> by_cases hq : q x <;> norm_num [hp,hq]

theorem event_exists_le {α β : Type*} [Fintype α] [Fintype β] (p : α → β → Prop) :
    event (fun x => ∃ y, p x y) ≤ ∑ y, event fun x => p x y := by
  classical
  unfold event mean
  simp only [← sum_div]
  rw [sum_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro x _
  by_cases hx : ∃ y, p x y
  · obtain ⟨y, hy⟩ := hx
    rw [if_pos ⟨y,hy⟩]
    have hle := single_le_sum (f := fun z => if p x z then (1 : ℝ) else 0)
      (fun z _ => by split_ifs <;> norm_num) (mem_univ y)
    simpa only [if_pos hy] using hle
  · rw [if_neg hx]
    exact sum_nonneg fun z _ => by split_ifs <;> norm_num

theorem mean_option_const {α : Type*} [Fintype α] (x y : ℝ) :
    mean (fun s : Option α => s.elim x (fun _ => y)) =
      (x + Fintype.card α * y) / (Fintype.card α + 1) := by
  simp [mean, Fintype.sum_option, nsmul_eq_mul]

theorem mean_option_ends (n : ℕ) (x y : ℝ) :
    mean (fun s : Option (Ends n) => s.elim x (fun _ => y)) =
      (x + (2 * n) * y) / (2 * n + 1) := by
  rw [mean_option_const, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.cast_mul]
  norm_num [mul_comm]

noncomputable def score {α : Type*} [Fintype α] (a b c : Pairing α) : ℝ :=
  if Split b c then (Fintype.card (HamiltonChoices a (b.graph ⊔ c.graph)) : ℝ)⁻¹ else 0

theorem score_relabel {α β : Type*} [Fintype α] [Fintype β]
    (a b c : Pairing α) (e : α ≃ β) :
    score (a.relabel e) (b.relabel e) (c.relabel e) = score a b c := by
  have hs : Split (b.relabel e) (c.relabel e) ↔ Split b c := by
    constructor
    · intro h x hx
      exact h (e x) (by rw [relabel_apply, relabel_apply, hx])
    · intro h x
      obtain ⟨x,rfl⟩ := e.surjective x
      rw [relabel_apply, relabel_apply]
      exact fun hh => h x (e.injective hh)
  have ha (p : Pairing α) (x y : α) : (p.relabel e).graph.Adj (e x) (e y) ↔ p.graph.Adj x y := by
    change (p.relabel e) (e x) = e y ↔ p x = y
    rw [relabel_apply, e.injective.eq_iff]
  have hsub (d : Pairing α) : (d.relabel e).graph ≤ (b.relabel e).graph ⊔ (c.relabel e).graph ↔
      d.graph ≤ b.graph ⊔ c.graph := by
    constructor
    · intro h x y hxy
      have hh := h ((ha d x y).2 hxy)
      simpa only [SimpleGraph.sup_adj, ha] using hh
    · intro h x y hxy
      obtain ⟨x,rfl⟩ := e.surjective x
      obtain ⟨y,rfl⟩ := e.surjective y
      have hh := h ((ha d x y).1 hxy)
      simpa only [SimpleGraph.sup_adj, ha] using hh
  unfold score
  rw [hs]
  split_ifs
  · let E : HamiltonChoices a (b.graph ⊔ c.graph) ≃
        HamiltonChoices (a.relabel e) ((b.relabel e).graph ⊔ (c.relabel e).graph) :=
      (relabelHam a e).subtypeEquiv (fun d => (hsub d.val).symm)
    rw [Fintype.card_congr E]
  · rfl

theorem markedAverage_eq (m : ℕ) (hm : 0 < m) :
    markedAverage m =
      mean (fun b : (base (Fin m)).Ham => mean (fun c : Pairing (Ends m) =>
        score (base (Fin m)) b.val c)) := by
  let a := base (Fin m)
  rw [markedAverage, card_marked m hm]
  unfold mean
  have ha : Fintype.card (Ends m) = 2*m := by simp [mul_comm]
  rw [card_pairing _ ha, card_ham m ha hm]
  rw [← sum_div, div_div, mul_comm (↑(pairCount m) : ℝ)]
  congr 1
  apply sum_congr rfl
  intro b _
  simp only [score]
  rw [← sum_filter, ← sum_subtype_eq_sum_filter]
  simp

/- The representative construction for conjugating a fixed-point-free involution
   is from TheWaler's exists_perm_realizing_fpfInv in
   Arxiv.2607.08630.balister_gyori_schelp_conjecture.lean. -/
theorem exists_relabel_base (n : ℕ) (a : Pairing (Ends n)) :
    ∃ e : Equiv.Perm (Ends n), (base (Fin n)).relabel e = a := by
  let idx : Ends n ↪ ℕ := ⟨fun x => (Fintype.equivFin (Ends n) x).val,
    fun x y h => (Fintype.equivFin _).injective (Fin.ext h)⟩
  let S : Finset (Ends n) := univ.filter fun x => idx x < idx (a x)
  have hdisj : Disjoint S (S.image a) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx'
    have h₁ := (mem_filter.1 hx).2
    have h₂ := (mem_filter.1 hy).2
    rw [a.twice] at h₁
    omega
  have hcover : S ∪ S.image a = univ := by
    ext x
    simp only [mem_union, mem_image, mem_univ, iff_true]
    rcases lt_or_gt_of_ne (fun h => a.ne x (idx.injective h.symm)) with h|h
    · exact .inl (mem_filter.2 ⟨mem_univ _, h⟩)
    · exact .inr ⟨a x, mem_filter.2 ⟨mem_univ _, by simpa using h⟩, a.twice x⟩
  have hcard : S.card = n := by
    have h := congrArg Finset.card hcover
    simp only [card_union_of_disjoint hdisj, card_image_of_injective _ a.inj, card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h
    omega
  let e : Fin n ≃ S := (Fintype.equivFinOfCardEq (by simpa using hcard)).symm
  let g : Ends n → Ends n := fun (i,b) => if b then a (e i) else e i
  have hg : Function.Injective g := by
    rintro ⟨i,b⟩ ⟨j,d⟩ h
    cases b <;> cases d <;> simp only [g, Bool.false_eq_true, ↓reduceIte] at h
    · exact Prod.ext (e.injective (Subtype.ext h)) rfl
    · exact (Finset.disjoint_left.1 hdisj (e i).2 (h ▸ mem_image_of_mem a (e j).2)).elim
    · exact (Finset.disjoint_left.1 hdisj (e j).2 (h.symm ▸ mem_image_of_mem a (e i).2)).elim
    · exact Prod.ext (e.injective (Subtype.ext (a.inj h))) rfl
  let π := Equiv.ofBijective g (Finite.injective_iff_bijective.1 hg)
  refine ⟨π, (relabel_eq_iff _ _ _).2 ?_⟩
  rintro ⟨i,b⟩
  cases b <;> simp [π, g]

noncomputable def scoreMean {α : Type*} [Fintype α] (a b : Pairing α) : ℝ :=
  mean fun c : Pairing α => score a b c

theorem scoreMean_relabel {α β : Type*} [Fintype α] [Fintype β]
    (a b : Pairing α) (e : α ≃ β) : scoreMean (a.relabel e) (b.relabel e) = scoreMean a b := by
  rw [scoreMean, ← mean_equiv (Pairing.congr e)]
  exact congrArg mean (funext fun c => score_relabel a b c e)

/- Averaging over the first two pairings allows the marked pairing to be fixed. -/

theorem markedAverage_swap (n : ℕ) (hn : 0 < n) :
    markedAverage n = mean (fun c : Pairing (Ends n) =>
      mean (fun a : (base (Fin n)).Ham => score a.val (base (Fin n)) c)) := by
  let b₀ := base (Fin n)
  let f (a b : Pairing (Ends n)) := if a.Together b then scoreMean a b else 0
  have hcard : Fintype.card (Ends n) = 2*n := by simp [mul_comm]
  have hham (a : Pairing (Ends n)) : (Fintype.card a.Ham : ℝ) = cycleCount n := by
    rw [card_ham n hcard hn]
  let r := mean (fun b : b₀.Ham => scoreMean b₀ b.val)
  let s := mean (fun a : b₀.Ham => scoreMean a.val b₀)
  have hrow (a : Pairing (Ends n)) : (∑ b, f a b) = cycleCount n * r := by
    obtain ⟨e, he⟩ := exists_relabel_base n a
    have hs : (∑ b : a.Ham, scoreMean a b.val) = ∑ b : b₀.Ham, scoreMean b₀ b.val := by
      subst a
      symm
      exact Fintype.sum_equiv (relabelHam b₀ e) _ _ (fun b => (scoreMean_relabel _ _ e).symm)
    rw [show (∑ b, f a b) = ∑ b : a.Ham, scoreMean a b.val by
      unfold f
      rw [← sum_filter, ← sum_subtype_eq_sum_filter]; simp]
    rw [hs]
    dsimp only [r, mean]
    rw [hham]
    have hp : (cycleCount n : ℝ) ≠ 0 := by unfold cycleCount; positivity
    field_simp
  have hcol (b : Pairing (Ends n)) : (∑ a, f a b) = cycleCount n * s := by
    obtain ⟨e, he⟩ := exists_relabel_base n b
    have hs : (∑ a : b.Ham, scoreMean a.val b) = ∑ a : b₀.Ham, scoreMean a.val b₀ := by
      subst b
      symm
      exact Fintype.sum_equiv (relabelHam b₀ e) _ _ (fun a => (scoreMean_relabel _ _ e).symm)
    rw [show (∑ a, f a b) = ∑ a : b.Ham, scoreMean a.val b by
      unfold f
      simp only [together_comm (b := b)]
      rw [← sum_filter, ← sum_subtype_eq_sum_filter]; simp]
    rw [hs]
    dsimp only [s, mean]
    rw [hham]
    have hp : (cycleCount n : ℝ) ≠ 0 := by unfold cycleCount; positivity
    field_simp
  have hh : (Fintype.card (Pairing (Ends n)) : ℝ) * (cycleCount n * r) =
      (Fintype.card (Pairing (Ends n)) : ℝ) * (cycleCount n * s) := by
    simpa only [hrow,hcol,sum_const,card_univ,nsmul_eq_mul] using
      (sum_comm (s := (univ : Finset (Pairing (Ends n)))) (t := univ) (f := f))
  rw [card_pairing n hcard] at hh
  have hp : (pairCount n : ℝ) ≠ 0 := by exact_mod_cast (pairCount_pos n).ne'
  have hq : (cycleCount n : ℝ) ≠ 0 := by unfold cycleCount; positivity
  have hr : r = s := mul_left_cancel₀ hq (mul_left_cancel₀ hp hh)
  rw [markedAverage_eq n hn]
  change r = _
  rw [hr]
  change mean (fun a : b₀.Ham => mean fun c : Pairing (Ends n) => score a.val b₀ c) = _
  simp only [mean, sum_div, div_div]
  rw [sum_comm, mul_comm]

theorem markedAverage_canonical (n : ℕ) (hn : 0 < n) :
    markedAverage n = mean (fun c : Code n =>
      mean (fun a : (base (Fin n)).Ham => score a.val (base (Fin n)) (canonical n c))) := by
  rw [markedAverage_swap n hn]
  apply mean_canonical n
  intro e c he
  let b := base (Fin n)
  let ee : b.Ham ≃ b.Ham := (relabelHam b e).trans
    ((Equiv.refl _).subtypeEquiv (fun _ => by rw [he]; rfl))
  rw [← mean_equiv ee]
  exact congrArg mean (funext fun a => by
    change score (a.val.relabel e) b (c.relabel e) = score a.val b c
    have h := score_relabel a.val b c e
    rw [show b.relabel e = b from he] at h
    exact h)

end MO427292

namespace MO427292

open Pairing Finset
open scoped Classical

/- A coloring is constant on each alternating component, and insertion either starts a component or extends the final component. -/

abbrev Colors {n : ℕ} (p : Pairing (Ends n)) := Coloring (base (Fin n)) p

def extendBits {n : ℕ} (f : Ends n → Bool) (t : Bool) (z : Ends (n+1)) : Bool :=
  if h : z.1.val < n then f (z.1.castLT h,z.2) else t

@[simp] theorem extendBits_prefix {n : ℕ} (f : Ends n → Bool) (t : Bool) (z : Ends n) :
    extendBits f t (prefixEquiv n z).val = f z := by simp [extendBits, z.1.isLt]

@[simp] theorem extendBits_newest {n : ℕ} (f : Ends n → Bool) (t b : Bool) :
    extendBits f t (newest n b) = t := by simp [extendBits, newest]

theorem ends_cases {n : ℕ} {P : Ends (n+1) → Prop}
    (h₁ : ∀ z : Ends n, P (prefixEquiv n z).val) (h₂ : ∀ b, P (newest n b)) (z : Ends (n+1)) :
    P z := by
  rcases z with ⟨i,b⟩
  exact Fin.lastCases (h₂ b) (fun i => h₁ (i,b)) i

@[simp] theorem base_prefix_apply (n : ℕ) (z : Ends n) :
    base (Fin (n+1)) (prefixEquiv n z).val = (prefixEquiv n (base (Fin n) z)).val := rfl

theorem newest_apply (n : ℕ) (b : Bool) : base (Fin (n+1)) (newest n b) = newest n (!b) := rfl

@[simp] theorem expand_none_old (n : ℕ) (q : Pairing (Ends n)) (z : Ends n) :
    expand n (none,q) (prefixEquiv n z).val = (prefixEquiv n (q z)).val := by
  rw [expand_none, put_rest, relabel_apply]

@[simp] theorem expand_none_new (n : ℕ) (q : Pairing (Ends n)) (b : Bool) :
    expand n (none,q) (newest n b) = newest n (!b) := by cases b <;> simp

@[simp] theorem expand_none_base (n : ℕ) :
    expand n (none,base (Fin n)) = base (Fin (n+1)) := by
  apply Pairing.ext
  apply ends_cases
  · intro z
    rw [expand_none_old, base_prefix_apply]
  · intro b
    rw [expand_none_new, newest_apply]

theorem extendBits_base {n : ℕ} {f : Ends n → Bool} (t : Bool)
    (hf : ∀ z, f (base (Fin n) z) = f z) :
    ∀ z, extendBits f t (base (Fin (n+1)) z) = extendBits f t z := by
  apply ends_cases
  · intro z
    rw [base_prefix_apply, extendBits_prefix, extendBits_prefix, hf]
  · intro b
    rw [newest_apply, extendBits_newest, extendBits_newest]

theorem view_bits {n : ℕ} {g : Ends (n+1) → Bool}
    (hg : ∀ z, g (base (Fin (n+1)) z) = g z) :
    extendBits (fun z => g (prefixEquiv n z).val) (g (newest n false)) = g := by
  funext z
  apply ends_cases (P := fun z => extendBits (fun z => g (prefixEquiv n z).val)
    (g (newest n false)) z = g z) _ _ z
  · intro w
    exact extendBits_prefix _ _ _
  · intro b
    rw [extendBits_newest]
    cases b
    · rfl
    · exact (hg (newest n false)).symm

theorem swap_preserves {α : Type*} {f : α → Bool} {x y : α} (h : f x = f y) (z : α) :
    f (Equiv.swap x y z) = f z := by
  by_cases hx : z = x
  · simp [hx,h]
  by_cases hy : z = y
  · simp [hy,h]
  rw [Equiv.swap_apply_of_ne_of_ne hx hy]

theorem extendBits_invar {n : ℕ} (s : Option (Ends n)) (q : Pairing (Ends n))
    (f : Ends n → Bool) (t : Bool) :
    (∀ z, extendBits f t (expand n (s,q) z) = extendBits f t z) ↔
      (∀ z, f (q z) = f z) ∧ ∀ w, s = some w → t = f w := by
  let F := extendBits f t
  have hn : (∀ z, F (expand n (none,q) z) = F z) ↔ (∀ z, f (q z) = f z) := by
    constructor
    · intro h z
      have h' := h (prefixEquiv n z).val
      dsimp only [F] at h'
      rw [expand_none_old, extendBits_prefix, extendBits_prefix] at h'
      exact h'
    · intro h
      apply ends_cases
      · intro z
        dsimp only [F]
        rw [expand_none_old, extendBits_prefix, extendBits_prefix, h]
      · intro b
        dsimp only [F]
        rw [expand_none_new, extendBits_newest, extendBits_newest]
  cases s with
  | none => simpa [F] using hn
  | some w =>
    have hnew : expand n (some w,q) (newest n false) = (prefixEquiv n w).val := by simp
    let e := @Equiv.swap _ (Classical.decEq _) (newest n true) (prefixEquiv n w).val
    have he : expand n (some w,q) = (expand n (none,q)).relabel e := by
      rw [expand_some, expand_none]
      rfl
    have hinv (ht : t = f w) (z : Ends (n+1)) : F (e z) = F z := by
      exact swap_preserves (f := F) (by
        change extendBits f t (newest n true) = extendBits f t (prefixEquiv n w).val
        rwa [extendBits_newest, extendBits_prefix]) z
    have hm (ht : t = f w) (z : Ends (n+1)) :
        F (expand n (some w,q) (e z)) = F (expand n (none,q) z) := by
      rw [he, relabel_apply, hinv ht]
    constructor
    · intro h
      have ht : t = f w := by
        have hh := h (newest n false)
        rw [hnew] at hh
        simpa only [extendBits_prefix, extendBits_newest] using hh.symm
      refine ⟨hn.1 (fun z => ?_), fun w' hw' => by cases hw'; exact ht⟩
      exact (hm ht z).symm.trans ((h (e z)).trans (hinv ht z))
    · rintro ⟨h,hw⟩
      have ht := hw w rfl
      intro z
      obtain ⟨z,rfl⟩ := e.surjective z
      exact (hm ht z).trans ((hn.2 h z).trans (hinv ht z).symm)

def extendColor {n : ℕ} {s : Option (Ends n)} {q : Pairing (Ends n)}
    (f : Colors q) (t : Bool) (ht : ∀ w, s = some w → t = f.val w) :
    Colors (expand n (s,q)) :=
  ⟨extendBits f.val t, extendBits_base t f.2.1, (extendBits_invar _ _ _ _).2 ⟨f.2.2,ht⟩⟩

def restrictColor {n : ℕ} {s : Option (Ends n)} {q : Pairing (Ends n)}
    (g : Colors (expand n (s,q))) : Colors q := by
  let f (z : Ends n) := g.val (prefixEquiv n z).val
  have hv : extendBits f (g.val (newest n false)) = g.val := view_bits g.2.1
  refine ⟨f, fun z => ?_, ((extendBits_invar s q f (g.val (newest n false))).1 ?_).1⟩
  · change g.val (prefixEquiv n (base (Fin n) z)).val = g.val (prefixEquiv n z).val
    rw [← base_prefix_apply]
    exact g.2.1 _
  · rw [hv]
    exact g.2.2

theorem restrictColor_value {n : ℕ} {s : Option (Ends n)} {q : Pairing (Ends n)}
    (g : Colors (expand n (s,q))) (z : Ends n) :
    (restrictColor g).val z = g.val (prefixEquiv n z).val := rfl

theorem extend_restrict_bits {n : ℕ} {s : Option (Ends n)} {q : Pairing (Ends n)}
    (g : Colors (expand n (s,q))) :
    extendBits (restrictColor g).val (g.val (newest n false)) = g.val :=
  view_bits g.2.1

theorem restrict_join_bit {n : ℕ} {w : Ends n} {q : Pairing (Ends n)}
    (g : Colors (expand n (some w,q))) :
    g.val (newest n false) = (restrictColor g).val w := by
  rw [restrictColor_value, ← show expand n (some w,q) (newest n false) =
    (prefixEquiv n w).val by simp, g.2.2]

noncomputable def colorsCut {n : ℕ} (q : Pairing (Ends n)) :
    Colors q × Bool ≃ Colors (expand n (none,q)) where
  toFun p := extendColor p.1 p.2 (by simp)
  invFun g := (restrictColor g,g.val (newest n false))
  left_inv p := by
    refine Prod.ext (Subtype.ext (funext fun z => ?_)) ?_
    · change extendBits p.1.val p.2 (prefixEquiv n z).val = _
      exact extendBits_prefix _ _ _
    · exact extendBits_newest _ _ _
  right_inv g := Subtype.ext (extend_restrict_bits g)

noncomputable def colorsJoin {n : ℕ} (q : Pairing (Ends n)) (z : Ends n) :
    Colors q ≃ Colors (expand n (some z,q)) where
  toFun f := extendColor f (f.val z) (by rintro w h; cases h; rfl)
  invFun := restrictColor
  left_inv f := Subtype.ext (funext fun _ => extendBits_prefix _ _ _)
  right_inv g := Subtype.ext (by
    change extendBits (restrictColor g).val ((restrictColor g).val z) = g.val
    rw [← restrict_join_bit g]
    exact extend_restrict_bits g)

def terminalBit : (n : ℕ) → (Ends n → Bool) → Bool
  | 0, _ => false
  | n+1, f => f (newest n false)

@[simp] theorem terminalBit_step (n : ℕ) (f : Ends (n+1) → Bool) :
    terminalBit (n+1) f = f (newest n false) := rfl

theorem canonRoot_newest {n : ℕ} (z : Ends (n+1)) :
    canonRoot z = newest n false := by
  apply Prod.ext (Fin.ext _) rfl
  simp [canonRoot]

theorem canonRoot_bit {n : ℕ} (z : Ends n) (f : Ends n → Bool) :
    f (canonRoot z) = terminalBit n f := by
  cases n with
  | zero => exact isEmptyElim z
  | succ n => rw [canonRoot_newest, terminalBit_step]

def terminalLength : (n : ℕ) → Code n → ℕ
  | 0, _ => 0
  | n+1, (none,_) => 1
  | n+1, (some _,c) => terminalLength n c + 1

def cutCount : (n : ℕ) → Code n → ℕ
  | 0, _ => 0
  | n+1, (none,c) => cutCount n c + 1
  | n+1, (some _,c) => cutCount n c

theorem terminalLength_pos {n : ℕ} (hn : 0 < n) (c : Code n) : 0 < terminalLength n c := by
  cases n with
  | zero => omega
  | succ n =>
    rcases c with ⟨_ | z,c⟩ <;> simp [terminalLength]

def mass {n : ℕ} (f : Ends n → Bool) : ℕ := ∑ z, if f z then 1 else 0

theorem mass_extend {n : ℕ} (f : Ends n → Bool) (t : Bool) :
    mass (extendBits f t) = mass f + if t then 2 else 0 := by
  have h₁ (i : Fin n) (b : Bool) : extendBits f t (i.castSucc,b) = f (i,b) :=
    extendBits_prefix f t (i,b)
  have h₂ (b : Bool) : extendBits f t (Fin.last n,b) = t := extendBits_newest f t b
  simp only [mass, Fintype.sum_prod_type, Fin.sum_univ_castSucc, h₁, h₂]
  cases t <;> simp

theorem mass_mono {n : ℕ} {f g : Ends n → Bool} (h : ∀ z, f z = true → g z = true) :
    mass f ≤ mass g := by
  unfold mass
  apply sum_le_sum
  intro z _
  by_cases hz : f z = true
  · simp [hz,h z hz]
  · simp [hz]

def terminalBits : (n : ℕ) → Code n → (Ends n → Bool)
  | 0, _ => fun _ => false
  | n+1, (none,_) => extendBits (fun _ => false) true
  | n+1, (some _,c) => extendBits (terminalBits n c) true

theorem terminalBits_bit {n : ℕ} (hn : 0 < n) (c : Code n) :
    terminalBit n (terminalBits n c) = true := by
  cases n with
  | zero => omega
  | succ n => rcases c with ⟨_ | z,c⟩ <;> simp [terminalBits]

theorem terminalBits_valid (n : ℕ) (c : Code n) :
    (∀ z, terminalBits n c (base (Fin n) z) = terminalBits n c z) ∧
    (∀ z, terminalBits n c (canonical n c z) = terminalBits n c z) := by
  induction n with
  | zero => exact ⟨isEmptyElim,isEmptyElim⟩
  | succ n ih =>
    rcases c with ⟨_ | w,c⟩
    · let f : Colors (canonical n c) := ⟨fun _ => false, fun _ => rfl, fun _ => rfl⟩
      exact (colorsCut (canonical n c) (f,true)).2
    · have hbit : terminalBits n c (canonRoot w) = true :=
        (canonRoot_bit w _).trans (terminalBits_bit (by have := w.1.isLt; omega) c)
      refine ⟨extendBits_base _ (ih c).1, ?_⟩
      exact (extendBits_invar (some (canonRoot w)) (canonical n c) _ _).2
        ⟨(ih c).2, fun z hz => by cases hz; exact hbit.symm⟩

theorem terminalBits_mass (n : ℕ) (c : Code n) :
    mass (terminalBits n c) = 2 * terminalLength n c := by
  induction n with
  | zero => simp [mass, terminalBits, terminalLength]
  | succ n ih =>
    rcases c with ⟨_ | w,c⟩
    · erw [mass_extend]
      simp [terminalLength, mass]
    · simp [terminalBits, terminalLength, mass_extend, ih, Nat.mul_add]

theorem terminalBits_min (n : ℕ) (c : Code n) (g : Colors (canonical n c))
    (hg : terminalBit n g.val = true) : ∀ z, terminalBits n c z = true → g.val z = true := by
  induction n with
  | zero => exact isEmptyElim
  | succ n ih =>
    rcases c with ⟨_ | w,c⟩
    · apply ends_cases
      · intro z h
        change extendBits (fun _ => false) true (prefixEquiv n z).val = true at h
        rw [extendBits_prefix] at h
        cases h
      · intro b _
        rw [← view_bits g.2.1, extendBits_newest]
        exact hg
    · let g' : Colors (expand n (some (canonRoot w),canonical n c)) := g
      have hv : terminalBit n (restrictColor g').val = true := by
        rw [← canonRoot_bit w, ← restrict_join_bit g']
        exact hg
      apply ends_cases
      · intro z hz
        change extendBits (terminalBits n c) true (prefixEquiv n z).val = true at hz
        rw [extendBits_prefix] at hz
        exact ih c (restrictColor g') hv z hz
      · intro b _
        rw [← view_bits g.2.1, extendBits_newest]
        exact hg

theorem terminal_mass_le {n : ℕ} (c : Code n) (g : Colors (canonical n c))
    (hg : terminalBit n g.val = true) : 2 * terminalLength n c ≤ mass g.val := by
  rw [← terminalBits_mass]
  exact mass_mono (terminalBits_min n c g hg)

theorem card_colors (n : ℕ) (c : Code n) :
    Fintype.card (Colors (canonical n c)) = 2 ^ cutCount n c := by
  induction n with
  | zero =>
    letI : Unique (Colors (canonical 0 c)) := {
      default := ⟨fun _ => false, fun _ => rfl, fun _ => rfl⟩
      uniq := fun _ => Subtype.ext (funext isEmptyElim) }
    simp [cutCount]
  | succ n ih =>
    rcases c with ⟨_ | w,c⟩
    · change Fintype.card (Colors (expand n (none,canonical n c))) = _
      rw [← Fintype.card_congr (colorsCut _), Fintype.card_prod, Fintype.card_bool, ih]
      rfl
    · change Fintype.card (Colors (expand n (some (canonRoot w),canonical n c))) = _
      rw [← Fintype.card_congr (colorsJoin _ _), ih]
      rfl

end MO427292

namespace MO427292

open Pairing Finset
open scoped Classical

/- Simplicity excludes alternating components with one or two vertex pairs. -/

def NoSmall {n : ℕ} (p : Pairing (Ends n)) (k : ℕ) : Prop :=
  ∀ f : Colors p, 0 < mass f.val → 2*k < mass f.val

def ClosedOK {n : ℕ} (c : Code n) (k : ℕ) : Prop :=
  ∀ f : Colors (canonical n c), terminalBit n f.val = false → 0 < mass f.val → 2*k < mass f.val

theorem noSmall_iff {n : ℕ} (hn : 0 < n) (c : Code n) (k : ℕ) :
    NoSmall (canonical n c) k ↔ ClosedOK c k ∧ k < terminalLength n c := by
  constructor
  · intro h
    refine ⟨fun f _ => h f, ?_⟩
    have ht := h ⟨terminalBits n c, terminalBits_valid n c⟩
    rw [terminalBits_mass] at ht
    have hp := terminalLength_pos hn c
    omega
  · rintro ⟨h, hl⟩ f hf
    by_cases ht : terminalBit n f.val = true
    · have hb := terminal_mass_le c f ht
      omega
    · exact h f (Bool.eq_false_iff.mpr ht) hf

theorem closedOK_cut {n : ℕ} (c : Code n) (k : ℕ) :
    ClosedOK (n := n+1) (none,c) k ↔ NoSmall (canonical n c) k := by
  let e := colorsCut (canonical n c)
  constructor
  · intro h f hf
    let g : Colors (canonical (n+1) (none,c)) := e (f,false)
    have hmass : mass g.val = mass f.val := by
      change mass (extendBits f.val false) = _
      simp [mass_extend]
    exact hmass ▸ (h g (extendBits_newest _ _ _) (hmass.symm ▸ hf))
  · intro h g hbit hpos
    let g' : Colors (expand n (none,canonical n c)) := g
    have hmass : mass g.val = mass (restrictColor g').val := by
      change mass g'.val = _
      rw [← extend_restrict_bits g', mass_extend]
      change g'.val (newest n false) = false at hbit
      simp [hbit]
    rw [hmass] at hpos ⊢
    exact h (restrictColor g') hpos

theorem closedOK_join {n : ℕ} (c : Code n) (w : Ends n) (k : ℕ) :
    ClosedOK (n := n+1) (some w,c) k ↔ ClosedOK c k := by
  let e := colorsJoin (canonical n c) (canonRoot w)
  constructor
  · intro h f hbit hpos
    let g : Colors (canonical (n+1) (some w,c)) := e f
    have ha : f.val (canonRoot w) = false := (canonRoot_bit w _).trans hbit
    have hmass : mass g.val = mass f.val := by
      change mass (extendBits f.val (f.val (canonRoot w))) = _
      simp [mass_extend,ha]
    exact hmass ▸ (h g ((extendBits_newest _ _ _).trans ha) (hmass.symm ▸ hpos))
  · intro h g hbit hpos
    let g' : Colors (expand n (some (canonRoot w),canonical n c)) := g
    change g'.val (newest n false) = false at hbit
    have ht : terminalBit n (restrictColor g').val = false := by
      rw [← canonRoot_bit w, ← restrict_join_bit g', hbit]
    have hmass : mass g.val = mass (restrictColor g').val := by
      change mass g'.val = _
      rw [← extend_restrict_bits g', mass_extend]
      simp [hbit]
    rw [hmass] at hpos ⊢
    exact h (restrictColor g') ht hpos

theorem closedOK_one (c : Code 1) (k : ℕ) : ClosedOK c k := by
  rcases c with ⟨_ | w,c⟩
  · apply (closedOK_cut c k).2
    intro f hf
    simp [mass] at hf
  · exact isEmptyElim w

noncomputable def selected {n : ℕ} (f : Ends n → Bool) : Finset (Fin n) :=
  univ.filter fun i => f (i,false) = true

theorem selected_iff {n : ℕ} {p : Pairing (Ends n)} (f : Colors p) (z : Ends n) :
    z.1 ∈ selected f.val ↔ f.val z = true := by
  rcases z with ⟨i,b⟩
  rw [selected, mem_filter_univ]
  cases b
  · rfl
  · rw [show f.val (i,true) = f.val (i,false) from f.2.1 (i,false)]

theorem mass_selected {n : ℕ} {p : Pairing (Ends n)} (f : Colors p) :
    mass f.val = 2 * (selected f.val).card := by
  have ht (i : Fin n) : f.val (i,true) = f.val (i,false) := f.2.1 (i,false)
  simp only [mass, Fintype.sum_prod_type, Fintype.sum_bool, ht]
  rw [selected, card_filter, mul_sum]
  exact sum_congr rfl (fun i _ => by cases f.val (i,false) <;> simp)

def colorFromSet {n : ℕ} (p : Pairing (Ends n)) (s : Finset (Fin n))
    (hs : ∀ z, z.1 ∈ s → (p z).1 ∈ s) : Colors p :=
  ⟨fun z => decide (z.1 ∈ s), fun _ => rfl, fun z => by
    have h : (p z).1 ∈ s ↔ z.1 ∈ s :=
      ⟨fun hz => by simpa only [p.twice] using hs (p z) hz, hs z⟩
    simp only [h]⟩

theorem selected_colorFromSet {n : ℕ} (p : Pairing (Ends n)) (s : Finset (Fin n))
    (hs : ∀ z, z.1 ∈ s → (p z).1 ∈ s) :
    selected (colorFromSet p s hs).val = s := by
  ext i
  simp [selected,colorFromSet]

theorem selected_mate {n : ℕ} {p : Pairing (Ends n)} (f : Colors p) {z : Ends n}
    (hz : z.1 ∈ selected f.val) : (p z).1 ∈ selected f.val := by
  rw [selected_iff, f.2.2]
  exact (selected_iff f z).1 hz

theorem pair_same_vertex {n : ℕ} (p : Pairing (Ends n)) (z : Ends n)
    (h : (p z).1 = z.1) : p z = base (Fin n) z := by
  apply Prod.ext (show (p z).1 = (base (Fin n) z).1 from h)
  have hne : (p z).2 ≠ z.2 := fun hh => p.ne z (Prod.ext h hh)
  cases hz : z.2 <;> cases hp : (p z).2 <;> simp_all

theorem noSmall_loop {n : ℕ} (p : Pairing (Ends n)) (k : ℕ) (hk : 1 ≤ k) (z : Ends n)
    (hz : (p z).1 = z.1) : ¬ NoSmall p k := by
  let S : Finset (Fin n) := {z.1}
  have he := pair_same_vertex p z hz
  have hs (w : Ends n) (hw : w.1 ∈ S) : (p w).1 ∈ S := by
    have hfst : w.1 = z.1 := mem_singleton.mp hw
    have hwz : w = z ∨ w = base (Fin n) z := by
      cases hw' : w.2 <;> cases hz' : z.2
      · exact .inl (Prod.ext hfst (by simp [hw',hz']))
      · exact .inr (Prod.ext hfst (by simp [hw',hz']))
      · exact .inr (Prod.ext hfst (by simp [hw',hz']))
      · exact .inl (Prod.ext hfst (by simp [hw',hz']))
    rcases hwz with rfl|hw'
    · exact mem_singleton.mpr hz
    · rw [hw', ← he, p.twice]
      exact mem_singleton_self _
  intro h
  let f := colorFromSet p S hs
  have hm : mass f.val = 2 := by rw [mass_selected, selected_colorFromSet]; rfl
  have hb := h f (by omega)
  omega

theorem noSmall_double {n : ℕ} (p : Pairing (Ends n)) (i : Fin n)
    (h : (p (i,false)).1 = (p (i,true)).1) : ¬ NoSmall p 2 := by
  let j := (p (i,false)).1
  by_cases hij : j = i
  · exact noSmall_loop p 2 (by omega) (i,false) hij
  let S : Finset (Fin n) := {i,j}
  have hj (b : Bool) : (p (i,b)).1 = j := by cases b; exacts [rfl, h.symm]
  have hh (b : Bool) : (p (j,b)).1 = i := by
    have hd : (p (i,false)).2 ≠ (p (i,true)).2 := by
      intro he
      have hne := congrArg Prod.snd (p.inj (Prod.ext h he))
      cases hne
    have hcases : (j,b) = p (i,false) ∨ (j,b) = p (i,true) := by
      by_cases hp : b = (p (i,false)).2
      · exact .inl (Prod.ext rfl hp)
      · right
        apply Prod.ext
        · exact h
        · cases b <;> cases h₁ : (p (i,false)).2 <;> cases h₂ : (p (i,true)).2 <;> simp_all
    rcases hcases with he|he <;> rw [he,p.twice]
  have hs (z : Ends n) (hz : z.1 ∈ S) : (p z).1 ∈ S := by
    rcases z with ⟨v,b⟩
    change v ∈ S at hz
    rcases mem_insert.mp hz with rfl|hv
    · rw [hj]
      exact mem_insert_of_mem (mem_singleton_self _)
    · have hv' : v = j := mem_singleton.mp hv
      subst v
      rw [hh]
      exact mem_insert_self _ _
  intro hsmall
  let f := colorFromSet p S hs
  have hm : mass f.val = 4 := by
    rw [mass_selected, selected_colorFromSet]
    change 2 * ({i,j} : Finset (Fin n)).card = 4
    simp [Ne.symm hij]
  have hb := hsmall f (by omega)
  omega

theorem localSimple_iff_noSmall {n : ℕ} (p : Pairing (Ends n)) :
    LocalSimple p ↔ NoSmall p 2 := by
  constructor
  · intro h f hf
    rw [mass_selected] at hf ⊢
    obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < (selected f.val).card)
    let j := (p (i,false)).1
    let k := (p (i,true)).1
    have hj : j ∈ selected f.val := selected_mate f (z := (i,false)) hi
    have hk : k ∈ selected f.val := selected_mate f (z := (i,true)) hi
    have hsub : ({i,j,k} : Finset (Fin n)) ⊆ selected f.val := by
      simp [insert_subset_iff, hi,hj,hk]
    have hcard : ({i,j,k} : Finset (Fin n)).card = 3 := by
      have hi' : i ∉ ({j,k} : Finset (Fin n)) := by
        have hj' : i ≠ j := Ne.symm (h i).1
        have hk' : i ≠ k := Ne.symm (h i).2.1
        simp [hj',hk']
      rw [card_insert_of_notMem hi']
      have hjk : j ≠ k := (h i).2.2
      simp [hjk]
    have hle := card_le_card hsub
    omega
  · intro h i
    refine ⟨fun hx => noSmall_loop p 2 (by omega) (i,false) hx h,
      fun hx => noSmall_loop p 2 (by omega) (i,true) hx h, fun hx => noSmall_double p i hx h⟩

theorem split_iff_noSmall {n : ℕ} (p : Pairing (Ends n)) :
    Split (base (Fin n)) p ↔ NoSmall p 1 := by
  constructor
  · intro h f hf
    rw [mass_selected] at hf ⊢
    obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < (selected f.val).card)
    let j := (p (i,false)).1
    have hj : j ∈ selected f.val := selected_mate f (z := (i,false)) hi
    have hn : j ≠ i := fun he => h (i,false) (pair_same_vertex p _ he).symm
    have hsub : ({i,j} : Finset (Fin n)) ⊆ selected f.val := by simp [insert_subset_iff, hi,hj]
    have hle := card_le_card hsub
    simp [hn.symm] at hle
    omega
  · intro h z hz
    have hh : (p z).1 = (base (Fin n) z).1 :=
      congrArg (fun v : Ends n => v.1) hz.symm
    exact noSmall_loop p 1 le_rfl z hh h

end MO427292

namespace MO427292

open Pairing Finset
open scoped Classical

/- The cut probabilities are reciprocals of odd numbers, which gives a power bound for the moment of the cut count. -/

noncomputable def cutP (n : ℕ) : ℝ := (2*(n : ℝ)+1)⁻¹

theorem cutP_nonneg (n : ℕ) : 0 ≤ cutP n := by unfold cutP; positivity
theorem cutP_le_one (n : ℕ) : cutP n ≤ 1 := inv_le_one_of_one_le₀ (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
theorem cutP_antitone : Antitone cutP := by
  intro i j h
  unfold cutP
  gcongr

theorem mean_code_step (n : ℕ) (f : Code (n+1) → ℝ) :
    mean f = mean (fun s : Option (Ends n) => mean (fun c : Code n => f (s,c))) :=
  mean_prod (α := Option (Ends n)) (β := Code n) f

theorem mean_code_cases (n : ℕ) (f g : Code n → ℝ) :
    mean (fun sc : Option (Ends n) × Code n => sc.1.elim
      (f sc.2) (fun _ => g sc.2)) =
      cutP n * mean f + (1-cutP n) * mean g := by
  rw [mean_prod]
  change mean (fun s : Option (Ends n) => mean (fun c : Code n => s.elim (f c) (fun _ => g c))) = _
  rw [show (fun s : Option (Ends n) => mean (fun c : Code n => s.elim (f c) (fun _ => g c))) =
    (fun s => s.elim (mean f) (fun _ => mean g)) by funext s; cases s <;> rfl]
  rw [mean_option_ends]
  unfold cutP
  have h : 0 < 2*(n : ℝ)+1 := by positivity
  field_simp
  ring

theorem terminal_le_succ (n k : ℕ) :
    event (fun c : Code (n+1) => terminalLength (n+1) c ≤ k+1) =
      cutP n + (1-cutP n) * event (fun c : Code n => terminalLength n c ≤ k) := by
  let g (c : Code n) : ℝ := if terminalLength n c ≤ k then 1 else 0
  have hne : Nonempty (Code n) := by
    induction n with
    | zero => exact ⟨()⟩
    | succ n ih => exact ⟨(none, ih.some)⟩
  calc
    _ = mean (fun sc : Option (Ends n) × Code n => sc.1.elim 1 (fun _ => g sc.2)) := by
      unfold event
      apply congrArg (@mean (Code (n+1)) _)
      funext sc
      rcases sc with ⟨_ | w,c⟩
      · simp [terminalLength]
      · by_cases h : terminalLength n c ≤ k <;> simp [g,terminalLength,h]
    _ = cutP n * mean (fun _ : Code n => 1) + (1-cutP n) * mean g :=
      mean_code_cases n (fun _ => 1) g
    _ = _ := by
      rw [mean_const, mul_one]
      apply congrArg (fun x : ℝ => cutP n + (1-cutP n) * x)
      unfold g event
      apply congrArg mean
      funext x
      by_cases h : terminalLength n x ≤ k <;> simp [h]

noncomputable instance codeNonempty (n : ℕ) : Nonempty (Code n) :=
  match n with
  | 0 => ⟨()⟩
  | n+1 => ⟨(none, Classical.choice (codeNonempty n))⟩

theorem event_false {α : Type*} [Fintype α] (p : α → Prop) (h : ∀ x, ¬ p x) :
    event p = 0 := by simp [event, mean,h]

theorem event_true {α : Type*} [Fintype α] [Nonempty α] (p : α → Prop) (h : ∀ x, p x) :
    event p = 1 := by simp only [event,h,if_true]; exact mean_const 1

theorem terminal_le_one (n : ℕ) (hn : 0 < n) :
    event (fun c : Code (n+1) => terminalLength (n+1) c ≤ 1) = cutP n := by
  rw [show 1 = 0+1 by omega, terminal_le_succ, event_false _ (fun c => by
    have := terminalLength_pos hn c; omega)]
  ring

theorem terminal_le_two (n : ℕ) :
    event (fun c : Code (n+2) => terminalLength (n+2) c ≤ 2) ≤ cutP (n+1)+cutP n := by
  cases n with
  | zero =>
    refine (event_le_one _).trans ?_
    norm_num [cutP]
  | succ n =>
    change event (fun c : Code ((n+1)+1+1) => terminalLength _ c ≤ 1+1) ≤ _
    rw [terminal_le_succ, terminal_le_one (n+1) (by omega)]
    have hp := cutP_nonneg (n+1+1)
    have hq := cutP_nonneg (n+1)
    nlinarith

theorem terminal_le_recent (n k : ℕ) (hk : k < n) :
    event (fun c : Code n => terminalLength n c ≤ k) ≤ (k : ℝ) * cutP (n-k) := by
  induction k generalizing n with
  | zero =>
    rw [event_false _ (fun c => by have := terminalLength_pos (by omega : 0 < n) c; omega)]
    simp
  | succ k ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [terminal_le_succ, show m+1-(k+1)=m-k by omega]
    have he := ih m (by omega)
    have hp := cutP_nonneg m
    have hq := cutP_antitone (show m-k ≤ m by omega)
    have hprod := mul_nonneg hp (event_nonneg (fun c : Code m => terminalLength m c ≤ k))
    push_cast
    linarith

noncomputable def cutMoment (n : ℕ) : ℝ :=
    mean (fun c : Code n => (6/5 : ℝ) ^ cutCount n c)

theorem cutMoment_succ (n : ℕ) : cutMoment (n+1) = (1 + cutP n / 5) * cutMoment n := by
  rw [cutMoment]
  change mean (fun c : Option (Ends n) × Code n => (6/5 : ℝ) ^ cutCount (n+1) c) = _
  rw [show (fun c : Option (Ends n) × Code n => (6/5 : ℝ) ^ cutCount (n+1) c) =
    (fun sc : Option (Ends n) × Code n => sc.1.elim (((6/5 : ℝ) ^ cutCount n sc.2) * (6/5))
      (fun _ => (6/5 : ℝ) ^ cutCount n sc.2)) by
        funext sc; rcases sc with ⟨_ | w,c⟩ <;> simp [cutCount,pow_succ]]
  rw [mean_code_cases n (fun c => (6/5 : ℝ) ^ cutCount n c * (6/5))
    (fun c => (6/5 : ℝ) ^ cutCount n c)]
  rw [mean_mul_const, ← cutMoment]
  ring

theorem cutMoment_le_exp (n : ℕ) :
    cutMoment n ≤ Real.exp ((∑ i ∈ range n, cutP i) / 5) := by
  induction n with
  | zero =>
    change mean (fun _ : Unit => (1 : ℝ)) ≤ _
    simp [mean_const]
  | succ n ih =>
    rw [cutMoment_succ, sum_range_succ, add_div, Real.exp_add, mul_comm]
    refine mul_le_mul ih (by simpa only [add_comm] using Real.add_one_le_exp (cutP n / 5)) ?_ (Real.exp_nonneg _)
    linarith [cutP_nonneg n]

theorem cast_harmonic_eq (n : ℕ) : (harmonic n : ℝ) = ∑ i ∈ range n, ((i : ℝ)+1)⁻¹ := by
  simp [harmonic, Nat.cast_succ]

theorem sum_cutP_le (n : ℕ) (hn : 0 < n) :
    ∑ i ∈ range n, cutP i ≤ 1 + (1 + Real.log n) / 2 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [sum_range_succ', cutP]
  norm_num only [Nat.cast_zero, mul_zero, zero_add, inv_one]
  have hsum : ∑ i ∈ range m, cutP (i+1) ≤ (harmonic m : ℝ)/2 := by
    rw [cast_harmonic_eq, sum_div]
    apply sum_le_sum
    intro i _
    have h : 0 < (i : ℝ)+1 := by positivity
    have h' : 0 < 2 * ((i : ℝ)+1) + 1 := by positivity
    simp only [cutP, Nat.cast_add, Nat.cast_one]
    rw [inv_eq_one_div, inv_eq_one_div]
    field_simp
    linarith
  have hm : (harmonic m : ℝ) ≤ 1 + Real.log ((m+1 : ℕ) : ℝ) := by
    refine le_trans ?_ (harmonic_le_one_add_log (m+1))
    rw [cast_harmonic_eq, cast_harmonic_eq, sum_range_succ]
    have : 0 ≤ ((m : ℝ)+1)⁻¹ := by positivity
    linarith
  linarith

theorem cutMoment_le (n : ℕ) (hn : 0 < n) :
    cutMoment n ≤ Real.exp (3/10) * (n : ℝ) ^ (1/10 : ℝ) := by
  have h := sum_cutP_le n hn
  refine (cutMoment_le_exp n).trans ?_
  rw [Real.rpow_def_of_pos (by exact_mod_cast hn), ← Real.exp_add]
  apply Real.exp_le_exp.2
  linarith

end MO427292

namespace MO427292

open Pairing Finset Filter Topology
open scoped Classical

theorem mean_sub {α : Type*} [Fintype α] (f g : α → ℝ) :
    mean (fun x => f x - g x) = mean f - mean g := by
  simp only [mean, sum_sub_distrib, sub_div]

theorem noSmall_relabel {n : ℕ} (q : Pairing (Ends n)) (k : ℕ) (e : Equiv.Perm (Ends n))
    (he : (base (Fin n)).relabel e = base (Fin n)) :
    NoSmall (q.relabel e) k ↔ NoSmall q k := by
  have h (p : Pairing (Ends n)) (e : Equiv.Perm (Ends n))
      (he : (base (Fin n)).relabel e = base (Fin n)) :
      NoSmall p k → NoSmall (p.relabel e) k := by
    intro hp f hf
    let g : Colors p := ⟨fun z => f.val (e z), fun z => by
      change f.val (e (base (Fin n) z)) = f.val (e z)
      rw [← relabel_apply, he, f.2.1], fun z => by
      change f.val (e (p z)) = f.val (e z)
      rw [← relabel_apply, f.2.2]⟩
    have hm : mass g.val = mass f.val :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [← hm] at hf ⊢
    exact hp g hf
  refine ⟨?_, h q e he⟩
  intro hq
  have hh (p : Pairing (Ends n)) : (p.relabel e).relabel e.symm = p :=
    (Pairing.congr e).left_inv p
  have he' : (base (Fin n)).relabel e.symm = base (Fin n) :=
    (congrArg (relabel e.symm) he).symm.trans (hh _)
  simpa only [hh] using h (q.relabel e) e.symm he' hq

theorem localSimple_relabel_prod {α β : Type*} (e : α ≃ β) (q : Pairing (α × Bool)) :
    LocalSimple (q.relabel (e.prodCongr (Equiv.refl Bool))) ↔ LocalSimple q := by
  have h (x : α) (b : Bool) :
      (q.relabel (e.prodCongr (Equiv.refl Bool)) (e x,b)).1 = e ((q (x,b)).1) :=
    congrArg Prod.fst (relabel_apply (e.prodCongr (Equiv.refl Bool)) q (x,b))
  constructor
  · intro hs x
    have hh := hs (e x)
    rw [h,h] at hh
    exact ⟨fun h => hh.1 (congrArg e h), fun h => hh.2.1 (congrArg e h),
      fun h => hh.2.2 (congrArg e h)⟩
  · intro hs x
    obtain ⟨x,rfl⟩ := e.surjective x
    rw [h,h]
    exact ⟨fun h => (hs x).1 (e.injective h), fun h => (hs x).2.1 (e.injective h),
      fun h => (hs x).2.2 (e.injective h)⟩

theorem stubAverage_canonical (m : ℕ) :
    stubAverage m = event (fun c : Code (2*m) => NoSmall (canonical (2*m) c) 2) := by
  let e : Fin (2*m) ≃ Fin m × Bool :=
    (Fintype.equivFinOfCardEq (by simp [mul_comm])).symm
  unfold stubAverage event
  rw [← mean_equiv (Pairing.congr (e.prodCongr (Equiv.refl Bool)))]
  simp only [Pairing.congr, Equiv.coe_fn_mk, localSimple_relabel_prod, localSimple_iff_noSmall]
  apply mean_canonical
  intro e q he
  rw [noSmall_relabel q 2 e he]

/- The sum of the probabilities of pairs of cuts at distance at most two is at most five sixths. -/

noncomputable def closedAverage (k n : ℕ) : ℝ := event (fun c : Code n => ClosedOK c k)

theorem closedAverage_zero (k : ℕ) : closedAverage k 0 = 1 := by
  apply event_true
  intro c f _ hf
  simp [mass] at hf

theorem closedAverage_one (k : ℕ) : closedAverage k 1 = 1 :=
  event_true _ (fun c => closedOK_one c k)

theorem closedAverage_step (k n : ℕ) (hn : 0 < n) :
    closedAverage k (n+1) =
      closedAverage k n - cutP n * event (fun c : Code n => ClosedOK c k ∧ terminalLength n c ≤ k) := by
  unfold closedAverage event
  change mean (fun sc : Option (Ends n) × Code n => if ClosedOK (n := n+1) sc k then 1 else 0) = _
  rw [show (fun sc : Option (Ends n) × Code n => if ClosedOK (n := n+1) sc k then (1 : ℝ) else 0) =
    (fun sc : Option (Ends n) × Code n => sc.1.elim
      (if ClosedOK sc.2 k ∧ k < terminalLength n sc.2 then 1 else 0)
      (fun _ => if ClosedOK sc.2 k then 1 else 0)) by
        funext sc
        rcases sc with ⟨_ | w,c⟩
        · simp only [Option.elim_none, closedOK_cut, noSmall_iff hn]
        · simp only [Option.elim_some, closedOK_join]]
  rw [mean_code_cases n (fun c => if ClosedOK c k ∧ k < terminalLength n c then 1 else 0)
    (fun c => if ClosedOK c k then 1 else 0)]
  rw [show (fun c : Code n => if ClosedOK c k ∧ k < terminalLength n c then (1 : ℝ) else 0) =
    (fun c : Code n => (if ClosedOK c k then 1 else 0) -
      (if ClosedOK c k ∧ terminalLength n c ≤ k then 1 else 0)) by
    funext c
    by_cases h : ClosedOK c k <;> by_cases h' : terminalLength n c ≤ k <;>
      simp [h,h',Nat.lt_of_not_ge,not_lt_of_ge]]
  rw [mean_sub]
  ring

theorem closedAverage_antitone (k : ℕ) : Antitone (closedAverage k) := by
  apply antitone_nat_of_succ_le
  intro n
  cases n with
  | zero => rw [closedAverage_zero, closedAverage_one]
  | succ n =>
    rw [closedAverage_step k (n+1) (by omega)]
    exact sub_le_self _ (mul_nonneg (cutP_nonneg _) (event_nonneg _))

theorem closedAverage_two_bound (n : ℕ) :
    1/6 + 3/4 * cutP (n+1) + 1/4 * cutP n ≤ closedAverage 2 (n+2) := by
  induction n with
  | zero =>
    rw [closedAverage_step 2 1 (by omega), closedAverage_one]
    have h := event_le_one (fun c : Code 1 => ClosedOK c 2 ∧ terminalLength 1 c ≤ 2)
    norm_num [cutP] at *
    linarith
  | succ n ih =>
    rw [show n+1+2 = (n+2)+1 by omega, closedAverage_step 2 (n+2) (by omega)]
    have he := (event_mono (q := fun c : Code (n+2) => terminalLength (n+2) c ≤ 2)
      (fun _ h => h.2 : ∀ c : Code (n+2), ClosedOK c 2 ∧ terminalLength (n+2) c ≤ 2 → _)).trans
        (terminal_le_two n)
    have hh := mul_le_mul_of_nonneg_left he (cutP_nonneg (n+2))
    have hid : cutP (n+2) * (cutP (n+1)+cutP n) =
        (1/2)*(cutP (n+1)-cutP (n+2)) + (1/4)*(cutP n-cutP (n+2)) := by
      simp only [cutP, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      have h₁ : 0 < 2 * (n : ℝ) + 1 := by positivity
      have h₂ : 0 < 2 * ((n : ℝ)+1) + 1 := by positivity
      have h₃ : 0 < 2 * ((n : ℝ)+2) + 1 := by positivity
      field_simp
      ring
    rw [hid] at hh
    linarith

theorem closedAverage_lower (k n : ℕ) (hk : k ≤ 2) : 1/6 ≤ closedAverage k n := by
  refine le_trans ?_ (event_mono (fun c (h : ClosedOK c 2) f hf hpos => by
    have := h f hf hpos
    omega))
  change 1/6 ≤ closedAverage 2 n
  cases n with
  | zero => rw [closedAverage_zero]; norm_num
  | succ n =>
    cases n with
    | zero => rw [closedAverage_one]; norm_num
    | succ n =>
      have hb := closedAverage_two_bound n
      have h₁ := cutP_nonneg (n+1)
      have h₂ := cutP_nonneg n
      linarith

theorem tendsto_cutP_zero : Tendsto cutP atTop (𝓝 0) := by
  unfold cutP
  apply tendsto_inv_atTop_zero.comp
  exact tendsto_atTop_mono (fun n => by have := Nat.cast_nonneg (α := ℝ) n; linarith)
    tendsto_natCast_atTop_atTop

theorem fullClosed_difference (k n : ℕ) (hn : 0 < n) :
    0 ≤ closedAverage k n - event (fun c : Code n => NoSmall (canonical n c) k) ∧
      closedAverage k n - event (fun c : Code n => NoSmall (canonical n c) k) ≤
        event (fun c : Code n => terminalLength n c ≤ k) := by
  constructor
  · apply sub_nonneg.mpr
    exact event_mono fun c h => ((noSmall_iff hn c k).1 h).1
  · unfold closedAverage event
    rw [← mean_sub]
    apply mean_mono
    intro c
    beta_reduce
    rw [noSmall_iff hn]
    by_cases h : ClosedOK c k <;> by_cases h' : terminalLength n c ≤ k <;>
      norm_num [h,h',Nat.lt_of_not_ge,not_lt_of_ge]

theorem stubAverage_limit : ∃ d : ℝ, 0 < d ∧ Tendsto stubAverage atTop (𝓝 d) := by
  have hd := tendsto_atTop_ciInf (closedAverage_antitone 2)
    (show BddBelow (Set.range (closedAverage 2)) from ⟨1/6, by
      rintro _ ⟨n,rfl⟩
      exact closedAverage_lower 2 n le_rfl⟩)
  have hpos : 0 < ⨅ n, closedAverage 2 n := by
    refine lt_of_lt_of_le (by norm_num : (0:ℝ)<1/6) ?_
    exact le_ciInf fun n => closedAverage_lower 2 n le_rfl
  have herror : Tendsto (fun n => closedAverage 2 n -
      event (fun c : Code n => NoSmall (canonical n c) 2)) atTop (𝓝 0) := by
    have hshift : Tendsto (fun n : ℕ => cutP (n+1) + cutP n) atTop (𝓝 0) := by
      simpa only [add_zero, Function.comp_apply] using (tendsto_cutP_zero.comp (tendsto_add_atTop_nat 1)).add
        tendsto_cutP_zero
    have hh : Tendsto (fun n : ℕ => cutP (n-1) + cutP (n-2)) atTop (𝓝 0) := by
      apply (tendsto_add_atTop_iff_nat 2).mp
      simpa only [show ∀ n : ℕ, n+2-1 = n+1 by omega, Nat.add_sub_cancel] using hshift
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    · filter_upwards [eventually_ge_atTop 1] with n hn
      exact (fullClosed_difference 2 n (by omega)).1
    · filter_upwards [eventually_ge_atTop 2] with n hn
      refine (fullClosed_difference 2 n (by omega)).2.trans ?_
      have h := terminal_le_two (n-2)
      rwa [show n-2+2=n by omega, show n-2+1=n-1 by omega] at h
  have hfull : Tendsto (fun n => event (fun c : Code n => NoSmall (canonical n c) 2))
      atTop (𝓝 (⨅ n, closedAverage 2 n)) := by
    simpa only [sub_zero, sub_sub_cancel] using hd.sub herror
  have hdouble : Tendsto (fun m : ℕ => 2*m) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 2*n; omega) tendsto_id
  refine ⟨_,hpos,(hfull.comp hdouble).congr ?_⟩
  intro m
  exact (stubAverage_canonical m).symm

end MO427292

namespace MO427292

open Pairing

def TerminalSuccess {n : ℕ} (c : Code n) (a : (base (Fin n)).Ham) : Prop :=
  ∃ f : Colors (canonical n c), terminalBit n f.val = true ∧
    a.val.Together (switch (base (Fin n)) (canonical n c) f)

def SwitchError {n : ℕ} (c : Code n) (a : (base (Fin n)).Ham) : Prop :=
    terminalLength n c ≤ 1 ∨ (Split (base (Fin n)) (canonical n c) ∧ TerminalSuccess c a)

end MO427292

namespace MO427292

open Pairing Finset
open scoped Classical

/- A switch omitting the final component is preserved when that component grows. -/

theorem switch_apply {α : Type*} (a c : Pairing α) (f : Coloring a c) (z : α) :
    switch a c f z = if f.val z then c z else a z := rfl

theorem switch_expand_closed {n : ℕ} (s : Option (Ends n)) (p : Pairing (Ends n))
    (f : Colors p) (ht : ∀ w, s = some w → f.val w = false) :
    switch (base (Fin (n+1))) (expand n (s,p))
        (extendColor f false (fun w hw => (ht w hw).symm)) =
      expand n (none, switch (base (Fin n)) p f) := by
  apply Pairing.ext
  apply ends_cases
  · intro z
    rw [switch_apply, expand_none_old, switch_apply]
    change (if extendBits f.val false (prefixEquiv n z).val then expand n (s,p) (prefixEquiv n z).val
      else base (Fin (n+1)) (prefixEquiv n z).val) = _
    rw [extendBits_prefix, base_prefix_apply]
    cases hz : f.val z
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [↓reduceIte]
      cases s with
      | none => exact expand_none_old n p z
      | some w =>
        have hn : z ≠ w := by
          rintro rfl
          exact Bool.false_ne_true ((ht _ rfl).symm.trans hz)
        have hn' : z ≠ p w := by rintro rfl; rw [f.2.2, ht w rfl] at hz; cases hz
        rw [expand_some, splice_other _ _
          (fun h => hn ((prefixEquiv n).injective h))
          (fun h => hn' (by apply (prefixEquiv n).injective; rwa [relabel_apply] at h)),
          relabel_apply]
  · intro b
    rw [switch_apply, expand_none_new]
    change (if extendBits f.val false (newest n b) then _ else _) = _
    rw [extendBits_newest, if_neg Bool.false_ne_true, newest_apply]

theorem expandHam_value {n : ℕ} (hn : 0 < n) (z : Ends n) (a : (base (Fin n)).Ham) :
    (expandHam n hn (z,a)).val = expand n (some z,a.val) := by
  rw [expand_some]
  rfl

theorem together_expand {n : ℕ} (z : Ends n) (a b : Pairing (Ends n)) :
    (expand n (some z,a)).Together (expand n (none,b)) ↔ a.Together b := by
  rw [expand_some, expand_none, together_comm]
  rw [together_splice _ _ (put_x _ _ _ _), remove_put, together_relabel, together_comm]

theorem succeeds_expand {n : ℕ} (hn : 0 < n) (z : Ends n) (a : (base (Fin n)).Ham)
    (s : Option (Ends n)) (p : Pairing (Ends n)) (f : Colors p)
    (ht : ∀ w, s = some w → f.val w = false) :
    (expandHam n hn (z,a)).val.Together
        (switch (base (Fin (n+1))) (expand n (s,p))
          (extendColor f false (fun w hw => (ht w hw).symm))) ↔
      a.val.Together (switch (base (Fin n)) p f) := by
  rw [expandHam_value, switch_expand_closed _ _ _ ht, together_expand]

abbrev ClosedColors {n : ℕ} (c : Code n) :=
    {f : Colors (canonical n c) // terminalBit n f.val = false}

noncomputable def totalCount {n : ℕ} (c : Code n) (a : (base (Fin n)).Ham) : ℕ :=
  Fintype.card {f : Colors (canonical n c) //
    a.val.Together (switch (base (Fin n)) (canonical n c) f)}

noncomputable def closedCount {n : ℕ} (c : Code n) (a : (base (Fin n)).Ham) : ℕ :=
  Fintype.card {f : ClosedColors c //
    a.val.Together (switch (base (Fin n)) (canonical n c) f.val)}

theorem closedCount_bounds {n : ℕ} (c : Code n) (a : (base (Fin n)).Ham) :
    0 < closedCount c a ∧ closedCount c a ≤ totalCount c a ∧ totalCount c a ≤ 2 ^ cutCount n c := by
  have h₁ : closedCount c a ≤ totalCount c a := Fintype.card_le_of_injective
    (f := fun f => ⟨f.val.val,f.2⟩) (fun _ _ h => by
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun d : {f : Colors (canonical n c) //
        a.val.Together (switch (base (Fin n)) (canonical n c) f)} => d.val) h)
  have h₂ : totalCount c a ≤ Fintype.card (Colors (canonical n c)) := Fintype.card_subtype_le _
  rw [card_colors] at h₂
  refine ⟨?_,h₁,h₂⟩
  apply Fintype.card_pos_iff.mpr
  let f : Colors (canonical n c) := ⟨fun _ => false,fun _ => rfl,fun _ => rfl⟩
  have hb : terminalBit n f.val = false := by cases n <;> rfl
  have hs : switch (base (Fin n)) (canonical n c) f = base (Fin n) := by
    apply Pairing.ext
    intro z
    rw [switch_apply]
    rfl
  exact ⟨⟨⟨f,hb⟩, hs.symm ▸ together_comm.mp a.2⟩⟩

theorem count_agree {n : ℕ} (c : Code n) (a : (base (Fin n)).Ham) (h : ¬ TerminalSuccess c a) :
    totalCount c a = closedCount c a := by
  unfold totalCount closedCount
  apply Fintype.card_congr
  refine ⟨fun f => ⟨⟨f.val, ?_⟩, f.2⟩, fun f => ⟨f.val.val, f.2⟩, fun _ => rfl, fun _ => rfl⟩
  exact Bool.eq_false_iff.mpr (fun hh => h ⟨f.val,hh,f.2⟩)

noncomputable def cutClosedColors {n : ℕ} (c : Code n) :
    Colors (canonical n c) ≃ ClosedColors (n := n+1) (none,c) where
  toFun f := ⟨extendColor f false (by simp), extendBits_newest _ _ _⟩
  invFun g := restrictColor g.val
  left_inv f := Subtype.ext (funext (extendBits_prefix f.val false))
  right_inv g := by
    apply Subtype.ext
    apply Subtype.ext
    change extendBits (restrictColor g.val).val false = g.val.val
    exact (congrArg (extendBits (restrictColor g.val).val)
      (show g.val.val (newest n false) = false from g.2).symm).trans (extend_restrict_bits g.val)

theorem closedCount_cut {n : ℕ} (hn : 0 < n) (z : Ends n) (c : Code n) (a : (base (Fin n)).Ham) :
    closedCount (n := n+1) (none,c) (expandHam n hn (z,a)) = totalCount c a := by
  unfold closedCount totalCount
  symm
  apply Fintype.card_congr
  refine (cutClosedColors c).subtypeEquiv ?_
  intro f
  exact (succeeds_expand hn z a none (canonical n c) f (by simp)).symm

noncomputable def joinClosedColors {n : ℕ} (c : Code n) (w : Ends n) :
    ClosedColors c ≃ ClosedColors (n := n+1) (some w,c) :=
  (colorsJoin (canonical n c) (canonRoot w)).subtypeEquiv (fun f => by
    change terminalBit n f.val = false ↔
      extendBits f.val (f.val (canonRoot w)) (newest n false) = false
    rw [extendBits_newest, canonRoot_bit w f.val])

theorem closedCount_join {n : ℕ} (hn : 0 < n) (z w : Ends n) (c : Code n)
    (a : (base (Fin n)).Ham) :
    closedCount (n := n+1) (some w,c) (expandHam n hn (z,a)) = closedCount c a := by
  unfold closedCount
  symm
  apply Fintype.card_congr
  refine (joinClosedColors c w).subtypeEquiv ?_
  intro f
  have ht : f.val.val (canonRoot w) = false := (canonRoot_bit w _).trans f.2
  have hf : (joinClosedColors c w f).val =
      extendColor f.val false (s := some (canonRoot w)) (by rintro w' h; cases h; exact ht.symm) := by
    apply Subtype.ext
    change extendBits f.val.val (f.val.val (canonRoot w)) = extendBits f.val.val false
    rw [ht]
  rw [hf]
  exact (succeeds_expand hn z a (some (canonRoot w)) (canonical n c) f.val
    (by rintro w' h; cases h; exact ht)).symm

theorem cutCount_le (n : ℕ) (c : Code n) : cutCount n c ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rcases c with ⟨_ | w,c⟩ <;> have := ih c <;> simp [cutCount] <;> omega

noncomputable def shortScore {n : ℕ} (c : Code n) (a : (base (Fin n)).Ham) : ℝ :=
  if ClosedOK c 1 then (closedCount c a : ℝ)⁻¹ else 0

theorem score_eq_of_split {α : Type*} [Fintype α] (a b c : Pairing α) (h : Split b c) :
    score a b c = (Nat.card {f : Coloring b c // a.Together (switch b c f)} : ℝ)⁻¹ := by
  rw [score, if_pos h, Nat.card_eq_fintype_card]
  exact congrArg (fun z : ℕ => (z : ℝ)⁻¹) (switch_count (a := a) h)

theorem longScore_eq {n : ℕ} (c : Code n) (a : (base (Fin n)).Ham) :
    score a.val (base (Fin n)) (canonical n c) =
      if NoSmall (canonical n c) 1 then (totalCount c a : ℝ)⁻¹ else 0 := by
  by_cases h : NoSmall (canonical n c) 1
  · have hs : Split (base (Fin n)) (canonical n c) := (split_iff_noSmall _).2 h
    have he := score_eq_of_split a.val (base (Fin n)) (canonical n c) hs
    rw [if_pos h, he]
    unfold totalCount
    rw [Nat.card_eq_fintype_card]
  · rw [if_neg h, score, if_neg (mt (split_iff_noSmall _).1 h)]

theorem shortScore_join {n : ℕ} (hn : 0 < n) (z w : Ends n) (c : Code n)
    (a : (base (Fin n)).Ham) :
    shortScore (n := n+1) (some w,c) (expandHam n hn (z,a)) = shortScore c a := by
  unfold shortScore
  rw [closedOK_join, closedCount_join hn z w c a]

theorem shortScore_cut {n : ℕ} (hn : 0 < n) (z : Ends n) (c : Code n)
    (a : (base (Fin n)).Ham) :
    shortScore (n := n+1) (none,c) (expandHam n hn (z,a)) =
      score a.val (base (Fin n)) (canonical n c) := by
  unfold shortScore
  rw [closedOK_cut, closedCount_cut hn z c a, longScore_eq c a]

theorem shortScore_mem {n : ℕ} (c : Code n) (a : (base (Fin n)).Ham) :
    shortScore c a ∈ Set.Icc (0:ℝ) 1 := by
  unfold shortScore
  split_ifs
  · exact ⟨by positivity, inv_le_one_of_one_le₀ (by exact_mod_cast (closedCount_bounds c a).1)⟩
  · exact ⟨le_rfl,zero_le_one⟩

theorem longScore_le_short {n : ℕ} (hn : 0 < n) (c : Code n) (a : (base (Fin n)).Ham) :
    score a.val (base (Fin n)) (canonical n c) ≤ shortScore c a := by
  rw [longScore_eq c a, noSmall_iff hn c 1]
  unfold shortScore
  by_cases h : ClosedOK c 1 ∧ 1 < terminalLength n c
  · rw [if_pos h, if_pos h.1]
    apply inv_anti₀
    · exact_mod_cast (closedCount_bounds c a).1
    · exact_mod_cast (closedCount_bounds c a).2.1
  · rw [if_neg h]
    split_ifs <;> positivity

theorem longScore_nonneg {n : ℕ} (c : Code n) (a : (base (Fin n)).Ham) :
    0 ≤ score a.val (base (Fin n)) (canonical n c) := by
  rw [longScore_eq c a]
  split_ifs <;> positivity

theorem scores_agree {n : ℕ} (hn : 0 < n) (c : Code n) (a : (base (Fin n)).Ham)
    (h : ¬ SwitchError c a) :
    score a.val (base (Fin n)) (canonical n c) = shortScore c a := by
  rw [longScore_eq c a, noSmall_iff hn c 1, shortScore]
  by_cases hg : ClosedOK c 1
  · have hl : 1 < terminalLength n c := lt_of_not_ge (fun hh => h (.inl hh))
    have hsplit := (split_iff_noSmall _).2 ((noSmall_iff hn c 1).2 ⟨hg,hl⟩)
    rw [if_pos ⟨hg,hl⟩, if_pos hg, count_agree c a (fun hs => h (.inr ⟨hsplit,hs⟩))]
  · rw [if_neg (fun hh => hg hh.1), if_neg hg]

end MO427292

namespace MO427292

open Pairing Finset Filter Topology
open scoped Classical

/- The chance of a successful switch involving the final component decays by a power of the number of pairs. -/

noncomputable def terminalProbability {n : ℕ} (c : Code n) : ℝ :=
  event (fun a : (base (Fin n)).Ham =>
    Split (base (Fin n)) (canonical n c) ∧ TerminalSuccess c a)

theorem terminalProbability_le {n : ℕ} (hn : 0 < n) (c : Code n) :
    terminalProbability c ≤
      (q 22)⁻¹ * (2 : ℝ) ^ cutCount n c / Real.sqrt (terminalLength n c : ℝ) := by
  let b := base (Fin n)
  let p := canonical n c
  have hlen : (0 : ℝ) < terminalLength n c := by exact_mod_cast terminalLength_pos hn c
  have hconst : 0 ≤ (q 22)⁻¹ := inv_nonneg.mpr (q_pos _).le
  by_cases hs : Split b p
  · let E (a : b.Ham) (f : Colors p) :=
      terminalBit n f.val = true ∧ a.val.Together (switch b p f)
    have h := event_exists_le E
    have he : terminalProbability c = event (fun a => ∃ f, E a f) :=
      event_iff (fun a => by change Split b p ∧ TerminalSuccess c a ↔ _; simp only [hs, true_and]; rfl)
    rw [he]
    refine h.trans ?_
    have hcard : Fintype.card (Ends n) = 2*n := by simp [mul_comm]
    have ht (f : Colors p) : event (fun a => E a f) ≤ (q 22)⁻¹ / Real.sqrt (terminalLength n c : ℝ) := by
      by_cases hf : terminalBit n f.val = true
      · rw [event_iff (q := fun a : b.Ham => (switch b p f).Together a.val)
          (fun a => by unfold E; simp only [hf, true_and, together_comm (a := a.val)])]
        change chance b (switch b p f) ≤ _
        refine (chance_le_width n hcard hn b (switch b p f)).trans ?_
        have hw : terminalLength n c ≤ width b (switch b p f) / 2 + 20 := by
          have hh : 2 * terminalLength n c ≤ width b (switch b p f) := by
            rw [switch_width b p hs f, Nat.card_eq_fintype_card, Fintype.card_subtype]
            simpa only [mass, Finset.card_filter] using terminal_mass_le c f hf
          omega
        apply div_le_div_of_nonneg_left hconst (Real.sqrt_pos.2 hlen)
        exact Real.sqrt_le_sqrt (by exact_mod_cast hw)
      · rw [event_false _ (fun a h => hf h.1)]
        positivity
    calc
      ∑ f : Colors p, event (fun a => E a f) ≤ ∑ _ : Colors p,
          (q 22)⁻¹ / Real.sqrt (terminalLength n c : ℝ) := sum_le_sum fun f _ => ht f
      _ = _ := by
        rw [sum_const, card_univ, nsmul_eq_mul, show Fintype.card (Colors p) = _ from card_colors n c]
        push_cast
        ring
  · rw [terminalProbability, event_false _ (fun _ h => hs h.1)]
    positivity

noncomputable def switchConstant : ℝ := ((q 22)⁻¹) ^ (1/4 : ℝ)

theorem switchConstant_pos : 0 < switchConstant := by
  unfold switchConstant
  exact Real.rpow_pos_of_pos (inv_pos.mpr (q_pos _)) _

theorem terminalProbability_fraction {n : ℕ} (hn : 0 < n) (c : Code n) :
    terminalProbability c ≤ switchConstant * (6/5 : ℝ) ^ cutCount n c *
      (terminalLength n c : ℝ) ^ (-1/8 : ℝ) := by
  let p := terminalProbability c
  let L : ℝ := terminalLength n c
  let W : ℝ := (6/5 : ℝ) ^ cutCount n c
  have hL : 0 < L := by
    change (0 : ℝ) < (terminalLength n c : ℝ)
    exact_mod_cast terminalLength_pos hn c
  have hA : 0 < (q 22)⁻¹ := inv_pos.mpr (q_pos _)
  have h1 : 0 ≤ p := event_nonneg _
  have h2 : p ≤ 1 := event_le_one _
  have hW : (2 : ℝ) ^ cutCount n c ≤ W ^ 4 := by
    dsimp [W]
    rw [← pow_mul, mul_comm (cutCount n c) 4, pow_mul]
    gcongr
    norm_num
  have hS : switchConstant ^ 4 = (q 22)⁻¹ := by
    unfold switchConstant
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hA.le]
    norm_num
  have hL' : (L ^ (-1/8 : ℝ)) ^ 4 = (Real.sqrt L)⁻¹ := by
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hL.le, Real.sqrt_eq_rpow, ← Real.rpow_neg hL.le]
    norm_num
  change p ≤ switchConstant * W * L ^ (-1/8 : ℝ)
  have hpos : 0 ≤ switchConstant * W * L ^ (-1/8 : ℝ) :=
    mul_nonneg (mul_nonneg switchConstant_pos.le (by dsimp [W]; positivity)) (Real.rpow_nonneg hL.le _)
  apply (pow_le_pow_iff_left₀ h1 hpos (by decide : (4 : ℕ) ≠ 0)).1
  calc
    p ^ 4 ≤ p := by
      have hp : p^2 ≤ p := by
        simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left h2 h1
      calc
        p^4 = (p^2)^2 := by ring
        _ ≤ p^2 := pow_le_pow_left₀ (by positivity) hp 2
        _ ≤ p := hp
    _ ≤ (q 22)⁻¹ * (2 : ℝ) ^ cutCount n c / Real.sqrt L := terminalProbability_le hn c
    _ ≤ (q 22)⁻¹ * W ^ 4 / Real.sqrt L := by gcongr
    _ = (switchConstant * W * L ^ (-1/8 : ℝ)) ^ 4 := by
      rw [mul_pow, mul_pow, hS, hL', div_eq_mul_inv]

noncomputable def terminalMean (n : ℕ) : ℝ :=
  mean (fun c : Code n => terminalProbability c)

noncomputable def switchErrorMean (n : ℕ) : ℝ :=
  mean (fun c : Code n => event (fun a : (base (Fin n)).Ham => SwitchError c a))

theorem switchErrorMean_nonneg (n : ℕ) : 0 ≤ switchErrorMean n :=
  mean_nonneg fun _ => event_nonneg _

theorem switchErrorMean_le (n : ℕ) :
    switchErrorMean n ≤ event (fun c : Code n => terminalLength n c ≤ 1) + terminalMean n := by
  unfold switchErrorMean event terminalMean
  rw [← mean_add]
  apply mean_mono
  intro c
  beta_reduce
  change event (fun a : (base (Fin n)).Ham => SwitchError c a) ≤ _
  by_cases hc : terminalLength n c ≤ 1
  · rw [if_pos hc]
    exact (event_le_one _).trans (le_add_of_nonneg_right (event_nonneg _))
  · rw [if_neg hc, zero_add]
    exact le_of_eq (event_iff fun a => by unfold SwitchError; simp [hc, TerminalSuccess])

theorem shortTerminal_bound (n : ℕ) (hn : 0 < n) :
    event (fun c : Code n => terminalLength n c ≤ ⌊(n : ℝ) ^ (9/10 : ℝ) / 2⌋₊) ≤
      (1/2) * (n : ℝ) ^ (-1/10 : ℝ) := by
  let r : ℝ := (n : ℝ) ^ (9/10 : ℝ) / 2
  let k : ℕ := ⌊r⌋₊
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hk : (k : ℝ) ≤ r := Nat.floor_le hr
  have hr' : r ≤ (n : ℝ) / 2 := by
    dsimp [r]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    have h := Real.rpow_le_rpow_of_exponent_le hn1 (show (9/10 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at h
  have hk' : (2*k : ℕ) ≤ n := by
    exact_mod_cast (show 2 * (k : ℝ) ≤ n by linarith)
  refine (terminal_le_recent n k (by omega)).trans ?_
  have hcut : cutP (n-k) ≤ (n : ℝ)⁻¹ := by
    unfold cutP
    apply inv_anti₀ hnR
    have h : n ≤ 2*(n-k)+1 := by omega
    exact_mod_cast h
  calc
    (k : ℝ) * cutP (n-k) ≤ r * (n : ℝ)⁻¹ := mul_le_mul hk hcut (cutP_nonneg _) hr
    _ = (1/2) * (n : ℝ) ^ (-1/10 : ℝ) := by
      unfold r
      rw [← Real.rpow_neg_one, div_eq_mul_inv, mul_right_comm, ← Real.rpow_add hnR]
      norm_num
      ring

theorem terminalMean_le (n : ℕ) (hn : 0 < n) :
    terminalMean n ≤ (1/2) * (n : ℝ) ^ (-1/10 : ℝ) +
      (switchConstant * (2 : ℝ) ^ (1/8 : ℝ) * Real.exp (3/10)) * (n : ℝ) ^ (-1/80 : ℝ) := by
  let r : ℝ := (n : ℝ) ^ (9/10 : ℝ) / 2
  let k : ℕ := ⌊r⌋₊
  let A := switchConstant * r ^ (-1/8 : ℝ)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : 0 < r := by dsimp [r]; positivity
  have hA : 0 ≤ A := mul_nonneg switchConstant_pos.le (Real.rpow_nonneg hr.le _)
  have hm : terminalMean n ≤ event (fun c : Code n => terminalLength n c ≤ k) +
      cutMoment n * A := by
    unfold terminalMean event cutMoment
    rw [← mean_mul_const, ← mean_add]
    apply mean_mono
    intro c
    by_cases hc : terminalLength n c ≤ k
    · rw [if_pos hc]
      exact (event_le_one _).trans (le_add_of_nonneg_right (by positivity))
    · rw [if_neg hc, zero_add]
      have hl : r ≤ (terminalLength n c : ℝ) :=
        ((Nat.floor_lt hr.le).1 (lt_of_not_ge hc)).le
      refine (terminalProbability_fraction hn c).trans ?_
      change switchConstant * (6/5 : ℝ) ^ cutCount n c * (terminalLength n c : ℝ) ^ (-1/8 : ℝ) ≤
        (6/5 : ℝ) ^ cutCount n c * (switchConstant * r ^ (-1/8 : ℝ))
      calc
        _ ≤ switchConstant * (6/5 : ℝ) ^ cutCount n c * r ^ (-1/8 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr hl
            (show (-1/8 : ℝ) ≤ 0 by norm_num))
            (mul_nonneg switchConstant_pos.le (by positivity))
        _ = _ := by ring
  refine hm.trans ?_
  have hcut := mul_le_mul_of_nonneg_right (cutMoment_le n hn) hA
  have he := add_le_add (shortTerminal_bound n hn) hcut
  refine he.trans_eq ?_
  dsimp only [A, r]
  congr 1
  rw [Real.div_rpow (by positivity) (by norm_num : (0:ℝ) ≤ 2), ← Real.rpow_mul hnR.le]
  have htwo : ((2 : ℝ) ^ (-1/8 : ℝ))⁻¹ = (2 : ℝ) ^ (1/8 : ℝ) := by
    rw [show (-1/8 : ℝ) = -(1/8 : ℝ) by ring, Real.rpow_neg (by norm_num), inv_inv]
  rw [div_eq_mul_inv ((n : ℝ) ^ ((9/10 : ℝ)*(-1/8))) ((2 : ℝ)^(-1/8 : ℝ)), htwo]
  have h : (n : ℝ) ^ (1/10 : ℝ) * (n : ℝ) ^ ((9/10 : ℝ)*(-1/8)) =
      (n : ℝ) ^ (-1/80 : ℝ) := by
    rw [← Real.rpow_add hnR]
    norm_num
  rw [← h]
  ring

theorem cutP_le_inv {n : ℕ} (hn : 0 < n) : cutP n ≤ (n : ℝ)⁻¹ := by
  unfold cutP
  apply inv_anti₀ (by exact_mod_cast hn)
  have := Nat.cast_nonneg (α := ℝ) n
  linarith

theorem singletonProbability_le (n : ℕ) (hn : 0 < n) :
    event (fun c : Code n => terminalLength n c ≤ 1) ≤ (n : ℝ)⁻¹ := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  by_cases h : n = 0
  · subst n
    simpa using event_le_one (fun c : Code 1 => terminalLength 1 c ≤ 1)
  rw [terminal_le_one n (by omega)]
  unfold cutP
  apply inv_anti₀ (by positivity)
  push_cast
  have := Nat.cast_nonneg (α := ℝ) n
  linarith

noncomputable def errorConstant : ℝ :=
  3/2 + switchConstant * (2 : ℝ) ^ (1/8 : ℝ) * Real.exp (3/10)

theorem errorConstant_nonneg : 0 ≤ errorConstant := by
  have := switchConstant_pos
  unfold errorConstant
  positivity

theorem switchErrorMean_bound (n : ℕ) (hn : 0 < n) :
    switchErrorMean n ≤ errorConstant * (n : ℝ) ^ (-1/80 : ℝ) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : (n : ℝ)⁻¹ ≤ (n : ℝ) ^ (-1/80 : ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have h₂ : (n : ℝ) ^ (-1/10 : ℝ) ≤ (n : ℝ) ^ (-1/80 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  refine (switchErrorMean_le n).trans ((add_le_add (singletonProbability_le n hn)
    (terminalMean_le n hn)).trans ?_)
  unfold errorConstant
  linarith

theorem switchErrorMean_zero : Tendsto switchErrorMean atTop (𝓝 0) := by
  have hpow : Tendsto (fun n : ℕ => (n : ℝ)^(-1/80:ℝ)) atTop (𝓝 0) := by
    rw [show (-1/80:ℝ) = -(1/80:ℝ) by ring]
    exact (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/80)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using hpow.const_mul errorConstant)
  · exact Filter.Eventually.of_forall switchErrorMean_nonneg
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact switchErrorMean_bound n (by omega)

theorem summable_switchError : Summable (fun n => cutP n * switchErrorMean n) := by
  apply (summable_nat_add_iff 1).1
  have h : Summable (fun n : ℕ => errorConstant * (↑(n+1 : ℕ) : ℝ) ^ (-81/80:ℝ)) :=
    (summable_nat_add_iff 1).2
      ((Real.summable_nat_rpow.2 (by norm_num : (-81/80:ℝ)< -1)).mul_left errorConstant)
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (cutP_nonneg _) (switchErrorMean_nonneg _)) ?_ h
  intro n
  have hn : 0 < n+1 := by omega
  have hnR : (0 : ℝ) < (↑(n+1 : ℕ) : ℝ) := by exact_mod_cast hn
  calc
    cutP (n+1) * switchErrorMean (n+1) ≤
        ((↑(n+1 : ℕ) : ℝ)⁻¹) * (errorConstant * (↑(n+1 : ℕ) : ℝ) ^ (-1/80 : ℝ)) :=
      mul_le_mul (cutP_le_inv hn) (switchErrorMean_bound _ hn)
        (switchErrorMean_nonneg _) (by positivity)
    _ = _ := by
      rw [← Real.rpow_neg_one, ← mul_assoc, mul_comm _ errorConstant, mul_assoc, ← Real.rpow_add hnR]
      norm_num [Function.comp_def]

end MO427292

namespace MO427292

open Pairing Finset Filter Topology
open scoped Classical

abbrev BaseHam (n : ℕ) := (base (Fin n)).Ham

theorem baseHam_nonempty {n : ℕ} (hn : 0 < n) : Nonempty (BaseHam n) := by
  apply Fintype.card_pos_iff.mp
  rw [card_ham n (by simp [mul_comm]) hn]
  unfold cycleCount
  positivity

noncomputable def jointMean (n : ℕ) (f : Code n → BaseHam n → ℝ) : ℝ :=
  mean (fun c : Code n => mean (f c))

theorem jointMean_mono {n : ℕ} {f g : Code n → BaseHam n → ℝ}
    (h : ∀ c a, f c a ≤ g c a) : jointMean n f ≤ jointMean n g :=
  mean_mono fun c => mean_mono fun a => h c a

theorem jointMean_nonneg {n : ℕ} {f : Code n → BaseHam n → ℝ}
    (h : ∀ c a, 0 ≤ f c a) : 0 ≤ jointMean n f :=
  mean_nonneg fun c => mean_nonneg fun a => h c a

theorem jointMean_sub {n : ℕ} (f g : Code n → BaseHam n → ℝ) :
    jointMean n (fun c a => f c a - g c a) = jointMean n f - jointMean n g := by
  simp only [jointMean, mean_sub]

theorem jointMean_scale {n : ℕ} (B : ℝ) (f : Code n → BaseHam n → ℝ) :
    jointMean n (fun c a => B * f c a) = B * jointMean n f := by
  simp only [jointMean, mul_comm B, mean_mul_const]

theorem jointMean_step {n : ℕ} (hn : 0 < n) (F : Code (n+1) → BaseHam (n+1) → ℝ)
    (f g : Code n → BaseHam n → ℝ)
    (hf : ∀ z c a, F (none,c) (expandHam n hn (z,a)) = f c a)
    (hg : ∀ w z c a, F (some w,c) (expandHam n hn (z,a)) = g c a) :
    jointMean (n+1) F = cutP n * jointMean n f + (1-cutP n) * jointMean n g := by
  have hne : Nonempty (Ends n) := ⟨(⟨0,hn⟩,false)⟩
  have h (s : Option (Ends n)) (c : Code n) :
      mean (F (s,c)) = s.elim (mean (f c)) (fun _ => mean (g c)) := by
    rw [← mean_equiv (expandHam n hn), mean_prod]
    cases s with
    | none => simp only [hf, Option.elim_none, mean_const]
    | some w => simp only [hg, Option.elim_some, mean_const]
  unfold jointMean
  rw [mean_code_step]
  simp only [h]
  rw [show (fun s : Option (Ends n) => mean (fun c : Code n =>
    s.elim (mean (f c)) (fun _ => mean (g c)))) =
        (fun s => s.elim (mean (fun c : Code n => mean (f c)))
          (fun _ => mean (fun c : Code n => mean (g c)))) by
    funext s
    cases s <;> rfl]
  rw [mean_option_ends]
  unfold cutP
  have hp : 0 < 2 * (n : ℝ) + 1 := by positivity
  field_simp
  ring

noncomputable def cap (B x : ℝ) : ℝ := min 1 (B*x)

theorem cap_one {x : ℝ} (hx : x ≤ 1) : cap 1 x = x := by simp [cap,hx]

theorem cap_nonneg {B x : ℝ} (hB : 0 ≤ B) (hx : 0 ≤ x) : 0 ≤ cap B x :=
  le_min zero_le_one (mul_nonneg hB hx)

theorem cap_le_one (B x : ℝ) : cap B x ≤ 1 := min_le_left _ _

theorem cap_mono {B x y : ℝ} (hB : 0 ≤ B) (hxy : x ≤ y) : cap B x ≤ cap B y :=
  min_le_min_left 1 (mul_le_mul_of_nonneg_left hxy hB)

noncomputable def clippedShort (B : ℝ) (n : ℕ) : ℝ :=
  jointMean n (fun c a => cap B (shortScore c a))

noncomputable def clippedLong (B : ℝ) (n : ℕ) : ℝ :=
  jointMean n (fun c a => cap B (score a.val (base (Fin n)) (canonical n c)))

theorem clipped_step (B : ℝ) {n : ℕ} (hn : 0 < n) :
    clippedShort B (n+1) = cutP n * clippedLong B n + (1-cutP n) * clippedShort B n := by
  unfold clippedShort clippedLong
  apply jointMean_step hn
  · intro z c a
    rw [shortScore_cut hn z c a]
  · intro w z c a
    rw [shortScore_join hn z w c a]

theorem clipped_diff {B : ℝ} (hB : 0 ≤ B) {n : ℕ} (hn : 0 < n) :
    0 ≤ clippedShort B n - clippedLong B n ∧
      clippedShort B n - clippedLong B n ≤ switchErrorMean n := by
  unfold clippedShort clippedLong
  constructor
  · apply sub_nonneg.mpr
    exact jointMean_mono fun c a => cap_mono hB (longScore_le_short hn c a)
  · rw [← jointMean_sub]
    change _ ≤ jointMean n (fun c a => if SwitchError c a then 1 else 0)
    apply jointMean_mono
    intro c a
    by_cases he : SwitchError c a
    · rw [if_pos he]
      exact (sub_le_self _ (cap_nonneg hB (longScore_nonneg c a))).trans (cap_le_one _ _)
    · rw [if_neg he, scores_agree hn c a he, sub_self]

/- A cut is needed for a switch on the final component to affect the completed count, so the losses are summable. -/

theorem clipped_step_diff {B : ℝ} (hB : 0 ≤ B) {n : ℕ} (hn : 0 < n) :
    0 ≤ clippedShort B n - clippedShort B (n+1) ∧
      clippedShort B n - clippedShort B (n+1) ≤ cutP n * switchErrorMean n := by
  rw [clipped_step B hn, show clippedShort B n -
      (cutP n * clippedLong B n + (1-cutP n) * clippedShort B n) =
      cutP n * (clippedShort B n - clippedLong B n) by ring]
  exact ⟨mul_nonneg (cutP_nonneg _) (clipped_diff hB hn).1,
    mul_le_mul_of_nonneg_left (clipped_diff hB hn).2 (cutP_nonneg _)⟩

theorem clipped_initial {n : ℕ} (hn : 0 < n) :
    clippedShort (2^n) n = closedAverage 1 n := by
  have hh := baseHam_nonempty hn
  have h (c : Code n) (a : BaseHam n) :
      cap (2^n) (shortScore c a) = if ClosedOK c 1 then 1 else 0 := by
    unfold shortScore cap
    by_cases hg : ClosedOK c 1
    · rw [if_pos hg, if_pos hg, min_eq_left_iff]
      have hb : closedCount c a ≤ 2^n := (closedCount_bounds c a).2.1.trans
        ((closedCount_bounds c a).2.2.trans (Nat.pow_le_pow_right (by decide) (cutCount_le n c)))
      rw [← div_eq_mul_inv, le_div_iff₀ (by exact_mod_cast (closedCount_bounds c a).1), one_mul]
      exact_mod_cast hb
    · simp [hg]
  simp only [clippedShort, jointMean, h, mean_const, closedAverage, event]

theorem clipped_compare (B : ℝ) (n : ℕ) :
    clippedShort B n ≤ B * clippedShort 1 n := by
  unfold clippedShort
  rw [← jointMean_scale]
  apply jointMean_mono
  intro c a
  rw [cap_one (shortScore_mem c a).2]
  exact min_le_right _ _

theorem clippedShort_pos_lower : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, δ ≤ clippedShort 1 n := by
  let error (n : ℕ) := cutP n * switchErrorMean n
  have he : Summable error := summable_switchError
  have hzero : Tendsto (fun k : ℕ => ∑' i, error (i+k)) atTop (𝓝 0) :=
    tendsto_sum_nat_add error
  obtain ⟨K,hKpos,hK⟩ := ((eventually_ge_atTop (1:ℕ)).and
    (hzero.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/12)))).exists
  let B : ℝ := 2^K
  have hB : 0 < B := by dsimp [B]; positivity
  have hKsum : Summable (fun j => error (j+K)) :=
    (summable_nat_add_iff K).2 he
  have htel (j : ℕ) :
      clippedShort B K - (∑ i ∈ range j, error (i+K)) ≤ clippedShort B (K+j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [sum_range_succ, show K + (j+1) = K+j+1 by omega]
      have hh := (clipped_step_diff hB.le (show 0<K+j by omega)).2
      change clippedShort B (K+j) - clippedShort B (K+j+1) ≤ error (K+j) at hh
      rw [show error (K+j) = error (j+K) by rw [Nat.add_comm K j]] at hh
      linarith
  have hstart : (1/6 : ℝ) ≤ clippedShort B K := by
    rw [show B = (2 : ℝ)^K from rfl, clipped_initial (by omega : 0 < K)]
    exact closedAverage_lower 1 K (by omega)
  refine ⟨1/(12*B), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop K] with n hn
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  have hsum : (∑ i ∈ range j, error (i+K)) ≤ ∑' i, error (i+K) :=
    hKsum.sum_le_tsum _ (fun i _ => mul_nonneg (cutP_nonneg _) (switchErrorMean_nonneg _))
  have hb : (1/12 : ℝ) ≤ B * clippedShort 1 (K+j) := by
    linarith [htel j, clipped_compare B (K+j)]
  rw [div_mul_eq_div_div, div_le_iff₀ hB]
  nlinarith only [hb]

theorem markedAverage_eq_clipped {n : ℕ} (hn : 0 < n) :
    markedAverage n = clippedLong 1 n := by
  rw [markedAverage_canonical n hn, clippedLong, jointMean]
  apply congrArg mean
  funext c
  apply congrArg mean
  funext a
  rw [cap_one ((longScore_le_short hn c a).trans (shortScore_mem c a).2)]

theorem markedAverage_limit : ∃ c : ℝ, 0 < c ∧ Tendsto markedAverage atTop (𝓝 c) := by
  let f (n : ℕ) := clippedShort 1 (n+1)
  have hanti : Antitone f := by
    apply antitone_nat_of_succ_le
    intro n
    exact sub_nonneg.mp (clipped_step_diff zero_le_one (show 0 < n+1 by omega)).1
  have hbdd : BddBelow (Set.range f) := ⟨0, by
    rintro _ ⟨n,rfl⟩
    exact jointMean_nonneg (fun c a => cap_nonneg zero_le_one (shortScore_mem c a).1)⟩
  have hlim : Tendsto (clippedShort 1) atTop (𝓝 (⨅ n, f n)) :=
    (tendsto_add_atTop_iff_nat 1).mp (tendsto_atTop_ciInf hanti hbdd)
  obtain ⟨δ,hδ,hδ'⟩ := clippedShort_pos_lower
  have hpos : 0 < ⨅ n, f n := hδ.trans_le (ge_of_tendsto hlim hδ')
  have hdiff : Tendsto (fun n => clippedShort 1 n - markedAverage n) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds switchErrorMean_zero
    · filter_upwards [eventually_ge_atTop 1] with n hn
      simpa only [markedAverage_eq_clipped (by omega : 0 < n)] using
        (clipped_diff zero_le_one (by omega : 0 < n)).1
    · filter_upwards [eventually_ge_atTop 1] with n hn
      simpa only [markedAverage_eq_clipped (by omega : 0 < n)] using
        (clipped_diff zero_le_one (by omega : 0 < n)).2
  exact ⟨_,hpos,by simpa only [sub_zero, sub_sub_cancel] using hlim.sub hdiff⟩

end MO427292

theorem OMA.solution : type_of% @OMA.S_mo_427292.main := by
  obtain ⟨c, hc, h₁⟩ := MO427292.markedAverage_limit
  obtain ⟨d, hd, h₂⟩ := MO427292.stubAverage_limit
  exact MO427292.tendsto_from_average_limits hc hd h₁ h₂
