import OMAStatements.S_mo_336977

/-!
# Radical-square-zero algebra `Alg N` and thin module `ModN N`

For any `N : ℕ`, `Alg N` is the `(3N + 2)`-dimensional radical-square-zero `ℂ`-algebra on
`N + 1` vertices with loops `α_i : i → i` (`i : Fin (N + 1)`) and arrows
`β_j : j + 1 → j` (`j : Fin N`).
`ModN N` is the `(2N + 2)`-dimensional full thin module whose endomorphism ring is
`ℂ[t_0, …, t_N] / (t_0, …, t_N)^2`, hence indecomposable with `(N + 1)`-dimensional
square-zero Jacobson radical not generated as a left ideal by `N` elements.
-/

namespace MO336977

open OMA.S_mo_336977

/-- Explicit radical-square-zero `ℂ`-algebra on `N + 1` vertices with `N + 1` loops and `N` steps. -/
structure Alg (N : ℕ) where
  diag : Fin (N + 1) → ℂ
  loop : Fin (N + 1) → ℂ
  step : Fin N → ℂ

lemma Alg.ext {N : ℕ} {x y : Alg N}
    (hd : x.diag = y.diag) (hl : x.loop = y.loop) (hs : x.step = y.step) : x = y := by
  cases x; cases y; congr

lemma Alg.ext_iff {N : ℕ} {x y : Alg N} :
    x = y ↔ x.diag = y.diag ∧ x.loop = y.loop ∧ x.step = y.step := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨hd, hl, hs⟩; exact Alg.ext hd hl hs

instance instZeroAlg (N : ℕ) : Zero (Alg N) := ⟨⟨0, 0, 0⟩⟩
instance instOneAlg (N : ℕ) : One (Alg N) := ⟨⟨fun _ => 1, 0, 0⟩⟩
instance instAddAlg (N : ℕ) : Add (Alg N) :=
  ⟨fun x y => ⟨x.diag + y.diag, x.loop + y.loop, x.step + y.step⟩⟩
instance instNegAlg (N : ℕ) : Neg (Alg N) :=
  ⟨fun x => ⟨-x.diag, -x.loop, -x.step⟩⟩
instance instSubAlg (N : ℕ) : Sub (Alg N) :=
  ⟨fun x y => ⟨x.diag - y.diag, x.loop - y.loop, x.step - y.step⟩⟩
instance instSMulComplexAlg (N : ℕ) : SMul ℂ (Alg N) :=
  ⟨fun c x => ⟨c • x.diag, c • x.loop, c • x.step⟩⟩
instance instMulAlg (N : ℕ) : Mul (Alg N) :=
  ⟨fun x y =>
    ⟨fun i => x.diag i * y.diag i,
     fun i => x.diag i * y.loop i + x.loop i * y.diag i,
     fun j => x.diag j.castSucc * y.step j + x.step j * y.diag j.succ⟩⟩

@[simp] lemma Alg.zero_diag {N : ℕ} : (0 : Alg N).diag = 0 := rfl
@[simp] lemma Alg.zero_loop {N : ℕ} : (0 : Alg N).loop = 0 := rfl
@[simp] lemma Alg.zero_step {N : ℕ} : (0 : Alg N).step = 0 := rfl
@[simp] lemma Alg.one_diag {N : ℕ} (i : Fin (N + 1)) : (1 : Alg N).diag i = 1 := rfl
@[simp] lemma Alg.one_loop {N : ℕ} (i : Fin (N + 1)) : (1 : Alg N).loop i = 0 := rfl
@[simp] lemma Alg.one_step {N : ℕ} (j : Fin N) : (1 : Alg N).step j = 0 := rfl
@[simp] lemma Alg.add_diag {N : ℕ} (x y : Alg N) : (x + y).diag = x.diag + y.diag := rfl
@[simp] lemma Alg.add_loop {N : ℕ} (x y : Alg N) : (x + y).loop = x.loop + y.loop := rfl
@[simp] lemma Alg.add_step {N : ℕ} (x y : Alg N) : (x + y).step = x.step + y.step := rfl
@[simp] lemma Alg.neg_diag {N : ℕ} (x : Alg N) : (-x).diag = -x.diag := rfl
@[simp] lemma Alg.neg_loop {N : ℕ} (x : Alg N) : (-x).loop = -x.loop := rfl
@[simp] lemma Alg.neg_step {N : ℕ} (x : Alg N) : (-x).step = -x.step := rfl
@[simp] lemma Alg.sub_diag {N : ℕ} (x y : Alg N) : (x - y).diag = x.diag - y.diag := rfl
@[simp] lemma Alg.sub_loop {N : ℕ} (x y : Alg N) : (x - y).loop = x.loop - y.loop := rfl
@[simp] lemma Alg.sub_step {N : ℕ} (x y : Alg N) : (x - y).step = x.step - y.step := rfl
@[simp] lemma Alg.smul_diag {N : ℕ} (c : ℂ) (x : Alg N) : (c • x).diag = c • x.diag := rfl
@[simp] lemma Alg.smul_loop {N : ℕ} (c : ℂ) (x : Alg N) : (c • x).loop = c • x.loop := rfl
@[simp] lemma Alg.smul_step {N : ℕ} (c : ℂ) (x : Alg N) : (c • x).step = c • x.step := rfl
@[simp] lemma Alg.mul_diag {N : ℕ} (x y : Alg N) (i : Fin (N + 1)) :
    (x * y).diag i = x.diag i * y.diag i := rfl
@[simp] lemma Alg.mul_loop {N : ℕ} (x y : Alg N) (i : Fin (N + 1)) :
    (x * y).loop i = x.diag i * y.loop i + x.loop i * y.diag i := rfl
@[simp] lemma Alg.mul_step {N : ℕ} (x y : Alg N) (j : Fin N) :
    (x * y).step j = x.diag j.castSucc * y.step j + x.step j * y.diag j.succ := rfl

instance instAddCommGroupAlg (N : ℕ) : AddCommGroup (Alg N) where
  add_assoc x y z := Alg.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add x := Alg.ext (zero_add _) (zero_add _) (zero_add _)
  add_zero x := Alg.ext (add_zero _) (add_zero _) (add_zero _)
  add_comm x y := Alg.ext (add_comm _ _) (add_comm _ _) (add_comm _ _)
  neg_add_cancel x := Alg.ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg x y := Alg.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec

instance instRingAlg (N : ℕ) : Ring (Alg N) where
  mul_assoc x y z := by
    apply Alg.ext <;> funext i <;> simp only [Alg.mul_diag, Alg.mul_loop, Alg.mul_step] <;> ring
  one_mul x := by
    apply Alg.ext <;> funext i <;>
      simp only [Alg.mul_diag, Alg.mul_loop, Alg.mul_step, Alg.one_diag, Alg.one_loop, Alg.one_step] <;> ring
  mul_one x := by
    apply Alg.ext <;> funext i <;>
      simp only [Alg.mul_diag, Alg.mul_loop, Alg.mul_step, Alg.one_diag, Alg.one_loop, Alg.one_step] <;> ring
  left_distrib x y z := by
    apply Alg.ext <;> funext i <;>
      simp only [Alg.mul_diag, Alg.mul_loop, Alg.mul_step, Alg.add_diag, Alg.add_loop, Alg.add_step,
        Pi.add_apply] <;> ring
  right_distrib x y z := by
    apply Alg.ext <;> funext i <;>
      simp only [Alg.mul_diag, Alg.mul_loop, Alg.mul_step, Alg.add_diag, Alg.add_loop, Alg.add_step,
        Pi.add_apply] <;> ring
  zero_mul x := by
    apply Alg.ext <;> funext i <;>
      simp only [Alg.mul_diag, Alg.mul_loop, Alg.mul_step, Alg.zero_diag, Alg.zero_loop, Alg.zero_step,
        Pi.zero_apply] <;> ring
  mul_zero x := by
    apply Alg.ext <;> funext i <;>
      simp only [Alg.mul_diag, Alg.mul_loop, Alg.mul_step, Alg.zero_diag, Alg.zero_loop, Alg.zero_step,
        Pi.zero_apply] <;> ring

instance instModuleComplexAlg (N : ℕ) : Module ℂ (Alg N) where
  one_smul _ := Alg.ext (one_smul _ _) (one_smul _ _) (one_smul _ _)
  mul_smul _ _ _ := Alg.ext (mul_smul _ _ _) (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _ := Alg.ext (smul_zero _) (smul_zero _) (smul_zero _)
  smul_add _ _ _ := Alg.ext (smul_add _ _ _) (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := Alg.ext (add_smul _ _ _) (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := Alg.ext (zero_smul _ _) (zero_smul _ _) (zero_smul _ _)

instance instAlgebraComplexAlg (N : ℕ) : Algebra ℂ (Alg N) :=
  Algebra.ofModule
    (fun c x y => by
      apply Alg.ext <;> funext i <;>
        simp only [Alg.mul_diag, Alg.mul_loop, Alg.mul_step, Alg.smul_diag, Alg.smul_loop,
          Alg.smul_step, Pi.smul_apply, smul_eq_mul] <;> ring)
    (fun c x y => by
      apply Alg.ext <;> funext i <;>
        simp only [Alg.mul_diag, Alg.mul_loop, Alg.mul_step, Alg.smul_diag, Alg.smul_loop,
          Alg.smul_step, Pi.smul_apply, smul_eq_mul] <;> ring)

/-- `ℂ`-linear equivalence exhibiting finite-dimensionality of `Alg N`. -/
def algLinearEquiv (N : ℕ) :
    Alg N ≃ₗ[ℂ] (Fin (N + 1) → ℂ) × (Fin (N + 1) → ℂ) × (Fin N → ℂ) where
  toFun x := (x.diag, x.loop, x.step)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv x := by cases x; rfl
  right_inv p := by rcases p with ⟨d, l, s⟩; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance instFiniteDimensionalAlg (N : ℕ) : FiniteDimensional ℂ (Alg N) :=
  LinearEquiv.finiteDimensional (algLinearEquiv N).symm

/-- Canonical generators of `Alg N`: vertex idempotents `eIdem`, loops `alphaElem`, steps `betaElem`. -/
def eIdem {N : ℕ} (i : Fin (N + 1)) : Alg N := ⟨Pi.single i 1, 0, 0⟩
def alphaElem {N : ℕ} (i : Fin (N + 1)) : Alg N := ⟨0, Pi.single i 1, 0⟩
def betaElem {N : ℕ} (j : Fin N) : Alg N := ⟨0, 0, Pi.single j 1⟩

/-- Additive projection helpers for summing in `Alg N`. -/
def algDiagAddHom {N : ℕ} (k : Fin (N + 1)) : Alg N →+ ℂ where
  toFun x := x.diag k
  map_zero' := rfl
  map_add' _ _ := rfl

def algLoopAddHom {N : ℕ} (k : Fin (N + 1)) : Alg N →+ ℂ where
  toFun x := x.loop k
  map_zero' := rfl
  map_add' _ _ := rfl

def algStepAddHom {N : ℕ} (k : Fin N) : Alg N →+ ℂ where
  toFun x := x.step k
  map_zero' := rfl
  map_add' _ _ := rfl

lemma alg_decomp {N : ℕ} (x : Alg N) :
    x = (∑ i : Fin (N + 1), x.diag i • eIdem i) +
        (∑ i : Fin (N + 1), x.loop i • alphaElem i) +
        (∑ j : Fin N, x.step j • betaElem j) := by
  apply Alg.ext <;> funext k
  · change algDiagAddHom k x = algDiagAddHom k ((∑ i : Fin (N + 1), x.diag i • eIdem i) +
      (∑ i : Fin (N + 1), x.loop i • alphaElem i) + (∑ j : Fin N, x.step j • betaElem j))
    simp [map_add, map_sum, algDiagAddHom, eIdem, alphaElem, betaElem, Pi.single_apply]
  · change algLoopAddHom k x = algLoopAddHom k ((∑ i : Fin (N + 1), x.diag i • eIdem i) +
      (∑ i : Fin (N + 1), x.loop i • alphaElem i) + (∑ j : Fin N, x.step j • betaElem j))
    simp [map_add, map_sum, algLoopAddHom, eIdem, alphaElem, betaElem, Pi.single_apply]
  · change algStepAddHom k x = algStepAddHom k ((∑ i : Fin (N + 1), x.diag i • eIdem i) +
      (∑ i : Fin (N + 1), x.loop i • alphaElem i) + (∑ j : Fin N, x.step j • betaElem j))
    simp [map_add, map_sum, algStepAddHom, eIdem, alphaElem, betaElem, Pi.single_apply]

lemma sum_eIdem {N : ℕ} : (∑ i : Fin (N + 1), eIdem (N := N) i) = 1 := by
  have h := alg_decomp (1 : Alg N)
  simpa using h.symm

lemma eIdem_mul_eIdem {N : ℕ} (i j : Fin (N + 1)) :
    eIdem (N := N) i * eIdem j = if i = j then eIdem i else 0 := by
  split_ifs with hij
  · subst hij
    apply Alg.ext <;> funext k <;> simp [eIdem, Pi.single_apply]
  · apply Alg.ext <;> funext k <;> simp [eIdem, Pi.single_apply]
    intro h1 h2
    exact hij (h2.symm.trans h1)

lemma eIdem_mul_alpha {N : ℕ} (i k : Fin (N + 1)) :
    eIdem (N := N) i * alphaElem k = if i = k then alphaElem k else 0 := by
  split_ifs with h
  · subst h; apply Alg.ext <;> funext t <;> simp [eIdem, alphaElem, Pi.single_apply]
  · apply Alg.ext <;> funext t <;> simp [eIdem, alphaElem, Pi.single_apply]
    intro h1 h2
    exact h (h2.symm.trans h1)

lemma alpha_mul_eIdem {N : ℕ} (i k : Fin (N + 1)) :
    alphaElem (N := N) i * eIdem k = if i = k then alphaElem i else 0 := by
  split_ifs with h
  · subst h; apply Alg.ext <;> funext t <;> simp [eIdem, alphaElem, Pi.single_apply]
  · apply Alg.ext <;> funext t <;> simp [eIdem, alphaElem, Pi.single_apply]
    intro h1 h2
    exact h (h2.symm.trans h1)

lemma eIdem_mul_beta {N : ℕ} (i : Fin (N + 1)) (j : Fin N) :
    eIdem (N := N) i * betaElem j = if i = j.castSucc then betaElem j else 0 := by
  split_ifs with h
  · subst h; apply Alg.ext <;> funext t <;> simp [eIdem, betaElem, Pi.single_apply]
  · apply Alg.ext <;> funext t <;> simp [eIdem, betaElem, Pi.single_apply]
    intro h1 h2
    exact h (h2.symm.trans (congrArg Fin.castSucc h1))

lemma beta_mul_eIdem {N : ℕ} (j : Fin N) (i : Fin (N + 1)) :
    betaElem (N := N) j * eIdem i = if i = j.succ then betaElem j else 0 := by
  split_ifs with h
  · subst h; apply Alg.ext <;> funext t <;> simp [eIdem, betaElem, Pi.single_apply]
  · apply Alg.ext <;> funext t <;> simp [eIdem, betaElem, Pi.single_apply]
    intro h1 h2
    exact h (h1.symm.trans (congrArg Fin.succ h2))

lemma rad_mul_rad {N : ℕ} (x y : Alg N) (hx : x.diag = 0) (hy : y.diag = 0) :
    x * y = 0 := by
  apply Alg.ext <;> funext k <;> simp [hx, hy]

lemma alpha_mul_alpha {N : ℕ} (i k : Fin (N + 1)) :
    alphaElem (N := N) i * alphaElem k = 0 := rad_mul_rad _ _ rfl rfl

lemma alpha_mul_beta {N : ℕ} (i : Fin (N + 1)) (j : Fin N) :
    alphaElem (N := N) i * betaElem j = 0 := rad_mul_rad _ _ rfl rfl

lemma beta_mul_alpha {N : ℕ} (j : Fin N) (i : Fin (N + 1)) :
    betaElem (N := N) j * alphaElem i = 0 := rad_mul_rad _ _ rfl rfl

lemma beta_mul_beta {N : ℕ} (j k : Fin N) :
    betaElem (N := N) j * betaElem k = 0 := rad_mul_rad _ _ rfl rfl

/-! ### The `(2N + 2)`-dimensional indecomposable thin module `ModN N` -/

/-- The `(2N + 2)`-dimensional full thin module over `Alg N`. -/
structure ModN (N : ℕ) where
  top : Fin (N + 1) → ℂ
  bot : Fin (N + 1) → ℂ

lemma ModN.ext {N : ℕ} {x y : ModN N} (ht : x.top = y.top) (hb : x.bot = y.bot) : x = y := by
  cases x; cases y; congr

instance instZeroModN (N : ℕ) : Zero (ModN N) := ⟨⟨0, 0⟩⟩
instance instAddModN (N : ℕ) : Add (ModN N) := ⟨fun x y => ⟨x.top + y.top, x.bot + y.bot⟩⟩
instance instNegModN (N : ℕ) : Neg (ModN N) := ⟨fun x => ⟨-x.top, -x.bot⟩⟩
instance instSubModN (N : ℕ) : Sub (ModN N) := ⟨fun x y => ⟨x.top - y.top, x.bot - y.bot⟩⟩
instance instSMulComplexModN (N : ℕ) : SMul ℂ (ModN N) := ⟨fun c x => ⟨c • x.top, c • x.bot⟩⟩

@[simp] lemma ModN.zero_top {N : ℕ} : (0 : ModN N).top = 0 := rfl
@[simp] lemma ModN.zero_bot {N : ℕ} : (0 : ModN N).bot = 0 := rfl
@[simp] lemma ModN.add_top {N : ℕ} (x y : ModN N) : (x + y).top = x.top + y.top := rfl
@[simp] lemma ModN.add_bot {N : ℕ} (x y : ModN N) : (x + y).bot = x.bot + y.bot := rfl
@[simp] lemma ModN.neg_top {N : ℕ} (x : ModN N) : (-x).top = -x.top := rfl
@[simp] lemma ModN.neg_bot {N : ℕ} (x : ModN N) : (-x).bot = -x.bot := rfl
@[simp] lemma ModN.sub_top {N : ℕ} (x y : ModN N) : (x - y).top = x.top - y.top := rfl
@[simp] lemma ModN.sub_bot {N : ℕ} (x y : ModN N) : (x - y).bot = x.bot - y.bot := rfl
@[simp] lemma ModN.smul_top {N : ℕ} (c : ℂ) (x : ModN N) : (c • x).top = c • x.top := rfl
@[simp] lemma ModN.smul_bot {N : ℕ} (c : ℂ) (x : ModN N) : (c • x).bot = c • x.bot := rfl

instance instAddCommGroupModN (N : ℕ) : AddCommGroup (ModN N) where
  add_assoc x y z := ModN.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add x := ModN.ext (zero_add _) (zero_add _)
  add_zero x := ModN.ext (add_zero _) (add_zero _)
  add_comm x y := ModN.ext (add_comm _ _) (add_comm _ _)
  neg_add_cancel x := ModN.ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg x y := ModN.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec

instance instModuleComplexModN (N : ℕ) : Module ℂ (ModN N) where
  one_smul _ := ModN.ext (one_smul _ _) (one_smul _ _)
  mul_smul _ _ _ := ModN.ext (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _ := ModN.ext (smul_zero _) (smul_zero _)
  smul_add _ _ _ := ModN.ext (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := ModN.ext (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := ModN.ext (zero_smul _ _) (zero_smul _ _)

instance instSMulAlgModN (N : ℕ) : SMul (Alg N) (ModN N) :=
  ⟨fun x m =>
    ⟨fun i => x.diag i * m.top i,
     fun i => x.diag i * m.bot i + x.loop i * m.top i +
       if h : i.val < N then x.step ⟨i.val, h⟩ * m.top ⟨i.val + 1, by omega⟩ else 0⟩⟩

@[simp] lemma ModN.alg_smul_top {N : ℕ} (x : Alg N) (m : ModN N) (i : Fin (N + 1)) :
    (x • m).top i = x.diag i * m.top i := rfl

@[simp] lemma ModN.alg_smul_bot {N : ℕ} (x : Alg N) (m : ModN N) (i : Fin (N + 1)) :
    (x • m).bot i = x.diag i * m.bot i + x.loop i * m.top i +
      if h : i.val < N then x.step ⟨i.val, h⟩ * m.top ⟨i.val + 1, by omega⟩ else 0 := rfl

instance instModuleAlgModN (N : ℕ) : Module (Alg N) (ModN N) where
  one_smul m := by
    apply ModN.ext <;> funext i
    · simp
    · simp
  mul_smul x y m := by
    apply ModN.ext <;> funext i
    · simp only [ModN.alg_smul_top, Alg.mul_diag]; ring
    · simp only [ModN.alg_smul_bot, ModN.alg_smul_top, Alg.mul_diag, Alg.mul_loop, Alg.mul_step]
      by_cases h : i.val < N
      · simp only [dif_pos h]
        have hc : (⟨i.val, h⟩ : Fin N).castSucc = i := Fin.ext rfl
        have hs : (⟨i.val, h⟩ : Fin N).succ = ⟨i.val + 1, by omega⟩ := Fin.ext rfl
        rw [hc, hs]; ring
      · simp only [dif_neg h]; ring
  smul_zero x := by
    apply ModN.ext <;> funext i <;> simp
  smul_add x m₁ m₂ := by
    apply ModN.ext <;> funext i
    · simp only [ModN.alg_smul_top, ModN.add_top, Pi.add_apply]; ring
    · simp only [ModN.alg_smul_bot, ModN.add_bot, ModN.add_top, Pi.add_apply]
      by_cases h : i.val < N
      · simp only [dif_pos h]; ring
      · simp only [dif_neg h]; ring
  add_smul x y m := by
    apply ModN.ext <;> funext i
    · simp only [ModN.alg_smul_top, Alg.add_diag, ModN.add_top, Pi.add_apply]; ring
    · simp only [ModN.alg_smul_bot, Alg.add_diag, Alg.add_loop, Alg.add_step, ModN.add_bot,
        Pi.add_apply]
      by_cases h : i.val < N
      · simp only [dif_pos h]; ring
      · simp only [dif_neg h]; ring
  zero_smul m := by
    apply ModN.ext <;> funext i <;> simp

instance instIsScalarTowerModN (N : ℕ) : IsScalarTower ℂ (Alg N) (ModN N) where
  smul_assoc c x m := by
    apply ModN.ext <;> funext i
    · simp only [ModN.alg_smul_top, Alg.smul_diag, ModN.smul_top, Pi.smul_apply, smul_eq_mul]; ring
    · simp only [ModN.alg_smul_bot, Alg.smul_diag, Alg.smul_loop, Alg.smul_step, ModN.smul_bot,
        Pi.smul_apply, smul_eq_mul]
      by_cases h : i.val < N
      · simp only [dif_pos h]; ring
      · simp only [dif_neg h]; ring

def modNLinearEquiv (N : ℕ) :
    ModN N ≃ₗ[ℂ] (Fin (N + 1) → ℂ) × (Fin (N + 1) → ℂ) where
  toFun m := (m.top, m.bot)
  invFun p := ⟨p.1, p.2⟩
  left_inv m := by cases m; rfl
  right_inv p := by rcases p with ⟨t, b⟩; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance instFiniteDimensionalModN (N : ℕ) : FiniteDimensional ℂ (ModN N) :=
  LinearEquiv.finiteDimensional (modNLinearEquiv N).symm

instance instModuleFiniteAlgModN (N : ℕ) : Module.Finite (Alg N) (ModN N) :=
  Module.Finite.of_restrictScalars_finite ℂ (Alg N) (ModN N)

/-- Basis vectors of `ModN N`. -/
def pVec {N : ℕ} (i : Fin (N + 1)) : ModN N := ⟨Pi.single i 1, 0⟩
def qVec {N : ℕ} (i : Fin (N + 1)) : ModN N := ⟨0, Pi.single i 1⟩

lemma eIdem_smul_pVec {N : ℕ} (i : Fin (N + 1)) : eIdem i • pVec (N := N) i = pVec i := by
  apply ModN.ext <;> funext k
  · simp only [ModN.alg_smul_top, eIdem, pVec, Pi.single_apply]
    split_ifs <;> ring
  · simp [eIdem, pVec]

lemma alpha_smul_pVec {N : ℕ} (i : Fin (N + 1)) : alphaElem i • pVec (N := N) i = qVec i := by
  apply ModN.ext <;> funext k
  · simp [alphaElem, pVec, qVec]
  · simp only [ModN.alg_smul_bot, alphaElem, pVec, qVec, Pi.zero_apply, zero_mul, zero_add,
      Pi.single_apply, dite_eq_ite]
    split_ifs <;> ring

lemma beta_smul_pVec {N : ℕ} (j : Fin N) :
    betaElem j • pVec (N := N) j.succ = qVec j.castSucc := by
  apply ModN.ext <;> funext k
  · simp [betaElem, pVec, qVec]
  · simp only [ModN.alg_smul_bot, betaElem, pVec, qVec, Pi.zero_apply, zero_mul, add_zero, zero_add]
    by_cases h : k.val < N
    · simp only [dif_pos h, Pi.single_apply]
      by_cases hkj : k = j.castSucc
      · subst hkj
        have h2 : (⟨j.val + 1, by omega⟩ : Fin (N + 1)) = j.succ := Fin.ext rfl
        simp [h2]
      · have hne : (⟨k.val, h⟩ : Fin N) ≠ j := fun heq => by
          have hval : k.val = j.val := congrArg Fin.val heq
          exact hkj (Fin.ext hval)
        simp [hkj, hne]
    · simp only [dif_neg h, Pi.single_apply]
      have hkj : k ≠ j.castSucc := fun heq => h (by rw [heq]; exact j.isLt)
      simp [hkj]

def modNTopAddHom {N : ℕ} (k : Fin (N + 1)) : ModN N →+ ℂ where
  toFun m := m.top k
  map_zero' := rfl
  map_add' _ _ := rfl

def modNBotAddHom {N : ℕ} (k : Fin (N + 1)) : ModN N →+ ℂ where
  toFun m := m.bot k
  map_zero' := rfl
  map_add' _ _ := rfl

lemma modN_decomp {N : ℕ} (m : ModN N) :
    m = (∑ i : Fin (N + 1), m.top i • pVec i) + (∑ i : Fin (N + 1), m.bot i • qVec i) := by
  apply ModN.ext <;> funext k
  · change modNTopAddHom k m = modNTopAddHom k ((∑ i : Fin (N + 1), m.top i • pVec i) +
      (∑ i : Fin (N + 1), m.bot i • qVec i))
    simp [map_add, map_sum, modNTopAddHom, pVec, qVec, Pi.single_apply]
  · change modNBotAddHom k m = modNBotAddHom k ((∑ i : Fin (N + 1), m.top i • pVec i) +
      (∑ i : Fin (N + 1), m.bot i • qVec i))
    simp [map_add, map_sum, modNBotAddHom, pVec, qVec, Pi.single_apply]

/-! ### Endomorphism algebra of `ModN N` -/

/-- Explicit endomorphism `endMap N lam c (u, v) = (lam • u, lam • v + c * u)`. -/
def endMap (N : ℕ) (lam : ℂ) (c : Fin (N + 1) → ℂ) : Module.End (Alg N) (ModN N) where
  toFun m := ⟨fun i => lam * m.top i, fun i => lam * m.bot i + c i * m.top i⟩
  map_add' m₁ m₂ := by
    apply ModN.ext <;> funext i <;> simp only [ModN.add_top, ModN.add_bot, Pi.add_apply] <;> ring
  map_smul' x m := by
    simp only [RingHom.id_apply]
    apply ModN.ext <;> funext i
    · simp only [ModN.alg_smul_top]; ring
    · simp only [ModN.alg_smul_bot, ModN.alg_smul_top]
      by_cases h : i.val < N
      · simp only [dif_pos h]; ring
      · simp only [dif_neg h]; ring

@[simp] lemma endMap_top {N : ℕ} (lam : ℂ) (c : Fin (N + 1) → ℂ) (m : ModN N) (i : Fin (N + 1)) :
    (endMap N lam c m).top i = lam * m.top i := rfl

@[simp] lemma endMap_bot {N : ℕ} (lam : ℂ) (c : Fin (N + 1) → ℂ) (m : ModN N) (i : Fin (N + 1)) :
    (endMap N lam c m).bot i = lam * m.bot i + c i * m.top i := rfl

lemma endMap_one (N : ℕ) : endMap N 1 0 = 1 := by
  ext1 m; apply ModN.ext <;> funext i <;> simp

lemma endMap_zero (N : ℕ) : endMap N 0 0 = 0 := by
  ext1 m; apply ModN.ext <;> funext i <;> simp

lemma endMap_add {N : ℕ} (lam₁ lam₂ : ℂ) (c₁ c₂ : Fin (N + 1) → ℂ) :
    endMap N lam₁ c₁ + endMap N lam₂ c₂ = endMap N (lam₁ + lam₂) (c₁ + c₂) := by
  ext1 m; apply ModN.ext <;> funext i <;> simp [Pi.add_apply] <;> ring

lemma endMap_mul {N : ℕ} (lam₁ lam₂ : ℂ) (c₁ c₂ : Fin (N + 1) → ℂ) :
    endMap N lam₁ c₁ * endMap N lam₂ c₂ =
      endMap N (lam₁ * lam₂) (fun i => lam₁ * c₂ i + lam₂ * c₁ i) := by
  ext1 m
  change endMap N lam₁ c₁ (endMap N lam₂ c₂ m) = _
  apply ModN.ext <;> funext i <;> simp <;> ring

lemma end_eq_endMap {N : ℕ} (f : Module.End (Alg N) (ModN N)) :
    ∃ (lam : ℂ) (c : Fin (N + 1) → ℂ), f = endMap N lam c := by
  let lam : Fin (N + 1) → ℂ := fun i => (f (pVec i)).top i
  let c : Fin (N + 1) → ℂ := fun i => (f (pVec i)).bot i
  have hf_p : ∀ i, f (pVec i) = ⟨Pi.single i (lam i), Pi.single i (c i)⟩ := fun i => by
    have h1 : f (pVec i) = eIdem i • f (pVec i) := by
      rw [← f.map_smul, eIdem_smul_pVec]
    apply ModN.ext <;> funext k
    · rw [h1]; simp only [ModN.alg_smul_top, eIdem, Pi.single_apply]
      split_ifs with hk
      · subst hk; simp [lam]
      · simp
    · rw [h1]; simp only [ModN.alg_smul_bot, eIdem, Pi.zero_apply, zero_mul, add_zero,
        Pi.single_apply, dite_eq_ite, ite_self]
      split_ifs with hk
      · subst hk; simp [c]
      · simp
  have hf_q : ∀ i, f (qVec i) = ⟨0, Pi.single i (lam i)⟩ := fun i => by
    have h1 : f (qVec i) = alphaElem i • f (pVec i) := by
      rw [← f.map_smul, alpha_smul_pVec]
    rw [h1, hf_p i]
    apply ModN.ext <;> funext k
    · simp [alphaElem]
    · simp only [ModN.alg_smul_bot, alphaElem, Pi.zero_apply, zero_mul, zero_add,
        Pi.single_apply, dite_eq_ite, ite_self, add_zero]
      split_ifs with hk <;> simp
  have hlam_step : ∀ j : Fin N, lam j.castSucc = lam j.succ := fun j => by
    have h1 : f (qVec j.castSucc) = betaElem j • f (pVec j.succ) := by
      rw [← f.map_smul, beta_smul_pVec]
    have h2 := congrArg (fun m : ModN N => m.bot j.castSucc) h1
    rw [hf_q j.castSucc, hf_p j.succ] at h2
    simp only [ModN.alg_smul_bot, betaElem, Pi.zero_apply, zero_mul, add_zero, zero_add,
      Pi.single_eq_same] at h2
    have hlt : (j.castSucc : Fin (N + 1)).val < N := j.isLt
    simp only [dif_pos hlt] at h2
    have h1j : (⟨(j.castSucc : Fin (N + 1)).val, hlt⟩ : Fin N) = j := Fin.ext rfl
    have h2j : (⟨(j.castSucc : Fin (N + 1)).val + 1, by omega⟩ : Fin (N + 1)) = j.succ :=
      Fin.ext rfl
    rw [h1j, h2j, Pi.single_eq_same, Pi.single_eq_same, one_mul] at h2
    exact h2
  have hlam_const : ∀ k : ℕ, ∀ hk : k < N + 1, lam ⟨k, hk⟩ = lam 0 := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hk' : k < N := by omega
      have hs := hlam_step ⟨k, hk'⟩
      have hlt : k < N + 1 := by omega
      have hprev := ih hlt
      exact hs.symm.trans hprev
  have hlam_all : ∀ i : Fin (N + 1), lam i = lam 0 := fun i => hlam_const i.val i.isLt
  refine ⟨lam 0, c, ?_⟩
  have hC : ∀ (a : ℂ) (m : ModN N), f (a • m) = a • f m := fun a m => by
    have h1 : a • m = algebraMap ℂ (Alg N) a • m := by
      rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]
    have h2 : algebraMap ℂ (Alg N) a • f m = a • f m := by
      rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]
    rw [h1, f.map_smul, h2]
  ext1 m
  conv_lhs => rw [modN_decomp m]
  rw [map_add, map_sum, map_sum]
  have hsum1 : (∑ i : Fin (N + 1), f (m.top i • pVec i)) =
      ⟨fun i => lam 0 * m.top i, fun i => c i * m.top i⟩ := by
    have hterm : ∀ i : Fin (N + 1), f (m.top i • pVec i) =
        ⟨Pi.single i (lam 0 * m.top i), Pi.single i (c i * m.top i)⟩ := fun i => by
      rw [hC, hf_p i, hlam_all i]
      apply ModN.ext <;> funext k <;> simp [Pi.single_apply] <;> split_ifs <;> ring
    simp_rw [hterm]
    apply ModN.ext <;> funext k
    · change modNTopAddHom k _ = _
      simp [map_sum, modNTopAddHom, Pi.single_apply]
    · change modNBotAddHom k _ = _
      simp [map_sum, modNBotAddHom, Pi.single_apply]
  have hsum2 : (∑ i : Fin (N + 1), f (m.bot i • qVec i)) =
      ⟨0, fun i => lam 0 * m.bot i⟩ := by
    have hterm : ∀ i : Fin (N + 1), f (m.bot i • qVec i) =
        ⟨0, Pi.single i (lam 0 * m.bot i)⟩ := fun i => by
      rw [hC, hf_q i, hlam_all i]
      apply ModN.ext <;> funext k
      · simp
      · simp [Pi.single_apply]; split_ifs <;> ring
    simp_rw [hterm]
    apply ModN.ext <;> funext k
    · change modNTopAddHom k _ = _
      simp [map_sum, modNTopAddHom]
    · change modNBotAddHom k _ = _
      simp [map_sum, modNBotAddHom, Pi.single_apply]
  rw [hsum1, hsum2]
  apply ModN.ext <;> funext k
  · simp
  · simp; ring

lemma modN_nontrivial (N : ℕ) : Nontrivial (ModN N) :=
  ⟨⟨pVec 0, 0, fun h => by
    have h0 := congrArg (fun m : ModN N => m.top 0) h
    simp [pVec] at h0⟩⟩

lemma modN_indecomposable (N : ℕ) : IsIndecomposable (Alg N) (ModN N) := by
  refine ⟨modN_nontrivial N, fun N₁ N₂ hcompl => ?_⟩
  let π : Module.End (Alg N) (ModN N) := N₁.subtype.comp (N₁.projectionOnto N₂ hcompl)
  have hπ1 : ∀ x ∈ N₁, π x = x := fun x hx => by
    change ((N₁.projectionOnto N₂ hcompl x : N₁) : ModN N) = x
    have h := Submodule.projectionOnto_apply_left (p := N₁) (q := N₂) hcompl ⟨x, hx⟩
    exact congrArg Subtype.val h
  have hπ2 : ∀ x ∈ N₂, π x = 0 := fun x hx => by
    change ((N₁.projectionOnto N₂ hcompl x : N₁) : ModN N) = 0
    have h := Submodule.projectionOnto_apply_right (p := N₁) (q := N₂) hcompl ⟨x, hx⟩
    exact congrArg Subtype.val h
  have hidem : π * π = π := by
    ext1 x
    change π (π x) = π x
    exact hπ1 (π x) (N₁.projectionOnto N₂ hcompl x).2
  rcases end_eq_endMap π with ⟨lam, c, hπ⟩
  rw [hπ, endMap_mul] at hidem
  have hlam : lam * lam = lam := by
    have h0 := congrArg (fun f : Module.End (Alg N) (ModN N) => (f (pVec 0)).top 0) hidem
    simpa [pVec] using h0
  have hc : ∀ i, lam * c i + lam * c i = c i := fun i => by
    have hi := congrArg (fun f : Module.End (Alg N) (ModN N) => (f (pVec i)).bot i) hidem
    simpa [pVec] using hi
  have hlam01 : lam = 0 ∨ lam = 1 := by
    have hfac : lam * (lam - 1) = 0 := by linear_combination hlam
    rcases mul_eq_zero.mp hfac with h0 | h1
    · left; exact h0
    · right; exact sub_eq_zero.mp h1
  rcases hlam01 with rfl | rfl
  · left
    have hc0 : c = 0 := funext fun i => by simpa using (hc i).symm
    rw [hc0, endMap_zero] at hπ
    rw [eq_bot_iff]
    intro x hx
    have := hπ1 x hx
    rw [hπ] at this
    simpa using this.symm
  · right
    have hc0 : c = 0 := funext fun i => by
      have hi := hc i
      have h2 : c i + c i = c i := by simpa using hi
      change c i = 0
      linear_combination h2
    rw [hc0, endMap_one] at hπ
    rw [eq_bot_iff]
    intro x hx
    have := hπ2 x hx
    rw [hπ] at this
    simpa using this

/-- The unique maximal left ideal of `Module.End (Alg N) (ModN N)`. -/
def endRadIdeal (N : ℕ) : Ideal (Module.End (Alg N) (ModN N)) where
  carrier := { f | ∃ c, f = endMap N 0 c }
  add_mem' := by
    rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
    exact ⟨c₁ + c₂, by rw [endMap_add, add_zero]⟩
  zero_mem' := ⟨0, (endMap_zero N).symm⟩
  smul_mem' := by
    rintro b _ ⟨c, rfl⟩
    rcases end_eq_endMap b with ⟨mu, d, rfl⟩
    refine ⟨fun i => mu * c i, ?_⟩
    change endMap N mu d * endMap N 0 c = _
    rw [endMap_mul]
    congr 1
    · ring
    · funext i; simp

lemma endMap_isUnit_of_ne_zero {N : ℕ} {lam : ℂ} (hlam : lam ≠ 0) (c : Fin (N + 1) → ℂ) :
    IsUnit (endMap N lam c) := by
  let inv := endMap N lam⁻¹ (fun i => -(lam⁻¹ * lam⁻¹ * c i))
  refine ⟨⟨endMap N lam c, inv, ?_, ?_⟩, rfl⟩
  · change endMap N lam c * endMap N lam⁻¹ (fun i => -(lam⁻¹ * lam⁻¹ * c i)) = 1
    rw [endMap_mul, ← endMap_one N]
    congr 1
    · exact mul_inv_cancel₀ hlam
    · funext i; change lam * -(lam⁻¹ * lam⁻¹ * c i) + lam⁻¹ * c i = 0
      field_simp [hlam]; ring
  · change endMap N lam⁻¹ (fun i => -(lam⁻¹ * lam⁻¹ * c i)) * endMap N lam c = 1
    rw [endMap_mul, ← endMap_one N]
    congr 1
    · exact inv_mul_cancel₀ hlam
    · funext i; change lam⁻¹ * c i + lam * -(lam⁻¹ * lam⁻¹ * c i) = 0
      field_simp [hlam]; ring

lemma endRadIdeal_ne_top (N : ℕ) : endRadIdeal N ≠ ⊤ := by
  intro htop
  have h1 : (1 : Module.End (Alg N) (ModN N)) ∈ endRadIdeal N := by rw [htop]; trivial
  rcases h1 with ⟨c, hc⟩
  have h0 := congrArg (fun g : Module.End (Alg N) (ModN N) => (g (pVec 0)).top 0) hc
  simp [pVec] at h0

lemma le_endRadIdeal_of_ne_top {N : ℕ} (I : Ideal (Module.End (Alg N) (ModN N))) (hI : I ≠ ⊤) :
    I ≤ endRadIdeal N := by
  intro f hf
  rcases end_eq_endMap f with ⟨lam, c, rfl⟩
  by_cases hlam : lam = 0
  · exact ⟨c, by rw [hlam]⟩
  · exfalso
    exact hI (Ideal.eq_top_of_isUnit_mem I hf (endMap_isUnit_of_ne_zero hlam c))

lemma endRadIdeal_isMaximal (N : ℕ) : (endRadIdeal N).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h1 => endRadIdeal_ne_top N (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one), ?_⟩
  intro I f hle hnot hf
  by_contra h1
  have hne : I ≠ ⊤ := fun htop => h1 (by rw [htop]; trivial)
  exact hnot (le_endRadIdeal_of_ne_top I hne hf)

lemma mem_jacobson_end_iff {N : ℕ} (f : Module.End (Alg N) (ModN N)) :
    f ∈ Ring.jacobson (Module.End (Alg N) (ModN N)) ↔ ∃ c, f = endMap N 0 c := by
  have heq : Ring.jacobson (Module.End (Alg N) (ModN N)) = endRadIdeal N := by
    rw [Ring.jacobson_eq_sInf_isMaximal]
    apply le_antisymm
    · exact sInf_le (endRadIdeal_isMaximal N)
    · refine le_sInf ?_
      intro I hI
      have hle : I ≤ endRadIdeal N := le_endRadIdeal_of_ne_top I hI.ne_top
      have hge : endRadIdeal N ≤ I := by
        rcases hI.eq_of_le (endRadIdeal_ne_top N) hle with rfl
        exact le_rfl
      exact hge
  rw [heq]
  rfl

lemma not_span_jacobson_fin_N (N : ℕ) :
    ¬ ∃ x : Fin N → Module.End (Alg N) (ModN N),
      Submodule.span (Module.End (Alg N) (ModN N)) (Set.range x) =
        Ring.jacobson (Module.End (Alg N) (ModN N)) := by
  rintro ⟨x, hx⟩
  let B := Module.End (Alg N) (ModN N)
  have hxJ : ∀ k : Fin N, ∃ v : Fin (N + 1) → ℂ, x k = endMap N 0 v := fun k => by
    have hmem : x k ∈ Ring.jacobson B := by
      rw [← hx]
      exact Submodule.subset_span ⟨k, rfl⟩
    exact (mem_jacobson_end_iff (x k)).mp hmem
  choose v hv using hxJ
  have htop : Submodule.span ℂ (Set.range v) = ⊤ := by
    rw [eq_top_iff]
    intro c _
    have hcJ : endMap N 0 c ∈ Submodule.span B (Set.range x) := by
      rw [hx]
      exact (mem_jacobson_end_iff _).mpr ⟨c, rfl⟩
    rcases (Submodule.mem_span_range_iff_exists_fun B).mp hcJ with ⟨b, hb⟩
    have hbm : ∀ k : Fin N, ∃ mu : ℂ, b k • x k = endMap N 0 (mu • v k) := fun k => by
      rcases end_eq_endMap (b k) with ⟨mu, d, hbk⟩
      refine ⟨mu, ?_⟩
      change b k * x k = _
      rw [hbk, hv k, endMap_mul]
      congr 1
      · ring
      · funext i; simp
    choose mu hmu using hbm
    have hsum : ∑ k : Fin N, mu k • v k = c := by
      have h1 : (∑ k : Fin N, b k • x k) = endMap N 0 (∑ k : Fin N, mu k • v k) := by
        simp_rw [hmu]
        have hsum_end : ∀ (s : Finset (Fin N)) (g : Fin N → Fin (N + 1) → ℂ),
            (∑ k ∈ s, endMap N 0 (g k)) = endMap N 0 (∑ k ∈ s, g k) := fun s g => by
          induction s using Finset.cons_induction with
          | empty => simp [endMap_zero]
          | cons a s ha ih =>
            rw [Finset.sum_cons, ih, endMap_add, zero_add, ← Finset.sum_cons]
        exact hsum_end Finset.univ (fun k => mu k • v k)
      rw [h1] at hb
      funext i
      have hi := congrArg (fun g : Module.End (Alg N) (ModN N) => (g (pVec i)).bot i) hb
      simpa [pVec] using hi
    rw [← hsum]
    exact Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ (mu k) (Submodule.subset_span ⟨k, rfl⟩)
  have hle : Module.finrank ℂ (Fin (N + 1) → ℂ) ≤ N := by
    have h1 : Module.finrank ℂ (Submodule.span ℂ (Set.range v)) ≤ N := by
      calc Module.finrank ℂ (Submodule.span ℂ (Set.range v))
          ≤ (Set.range v).toFinset.card := finrank_span_le_card (R := ℂ) (Set.range v)
        _ = (Finset.univ.image v).card := by rw [Set.toFinset_range]
        _ ≤ Finset.univ.card := Finset.card_image_le
        _ = N := by simp
    rw [htop, finrank_top] at h1
    exact h1
  have hdim : Module.finrank ℂ (Fin (N + 1) → ℂ) = N + 1 := by simp
  omega

end MO336977

/-!
# Interval decomposition for linear path quivers `A_{m + 1}`

Every finite-dimensional `ℂ`-representation of a linear path quiver on `Fin (m + 1)` with
arbitrary edge orientation `dir : Fin m → Bool` is isomorphic to a finite direct sum of
interval representations `IntervalSumRep dir lo hi`.
-/

namespace MO336977

/-- A finite-dimensional `ℂ`-representation of the linear quiver on `Fin (m + 1)` with edge
orientations `dir : Fin m → Bool` (`true` = forward `i → i + 1`, `false` = backward `i + 1 → i`). -/
structure PathRep {m : ℕ} (dir : Fin m → Bool) where
  V : Fin (m + 1) → Type
  instAdd : ∀ i, AddCommGroup (V i)
  instMod : ∀ i, Module ℂ (V i)
  instFD : ∀ i, FiniteDimensional ℂ (V i)
  fwd : ∀ i : Fin m, @LinearMap ℂ ℂ _ _ (RingHom.id ℂ) (V i.castSucc) (V i.succ)
    (instAdd i.castSucc).toAddCommMonoid (instAdd i.succ).toAddCommMonoid
    (instMod i.castSucc) (instMod i.succ)
  bwd : ∀ i : Fin m, @LinearMap ℂ ℂ _ _ (RingHom.id ℂ) (V i.succ) (V i.castSucc)
    (instAdd i.succ).toAddCommMonoid (instAdd i.castSucc).toAddCommMonoid
    (instMod i.succ) (instMod i.castSucc)

instance instPathRepAdd {m : ℕ} {dir : Fin m → Bool} (X : PathRep dir) (i : Fin (m + 1)) :
    AddCommGroup (X.V i) := X.instAdd i

instance instPathRepMod {m : ℕ} {dir : Fin m → Bool} (X : PathRep dir) (i : Fin (m + 1)) :
    Module ℂ (X.V i) := X.instMod i

instance instPathRepFD {m : ℕ} {dir : Fin m → Bool} (X : PathRep dir) (i : Fin (m + 1)) :
    FiniteDimensional ℂ (X.V i) := X.instFD i

/-- An isomorphism of representations of the oriented path quiver `dir`. -/
structure PathIso {m : ℕ} {dir : Fin m → Bool} (X Y : PathRep dir) where
  e : ∀ i : Fin (m + 1), X.V i ≃ₗ[ℂ] Y.V i
  comm_fwd : ∀ (i : Fin m), dir i = true → ∀ x, e i.succ (X.fwd i x) = Y.fwd i (e i.castSucc x)
  comm_bwd : ∀ (i : Fin m), dir i = false → ∀ x, e i.castSucc (X.bwd i x) = Y.bwd i (e i.succ x)

def PathIso.refl {m : ℕ} {dir : Fin m → Bool} (X : PathRep dir) : PathIso X X where
  e i := LinearEquiv.refl ℂ (X.V i)
  comm_fwd _ _ _ := rfl
  comm_bwd _ _ _ := rfl

def PathIso.symm {m : ℕ} {dir : Fin m → Bool} {X Y : PathRep dir} (f : PathIso X Y) :
    PathIso Y X where
  e i := (f.e i).symm
  comm_fwd i h y := by
    apply (f.e i.succ).injective
    rw [(f.e i.succ).apply_symm_apply, f.comm_fwd i h, (f.e i.castSucc).apply_symm_apply]
  comm_bwd i h y := by
    apply (f.e i.castSucc).injective
    rw [(f.e i.castSucc).apply_symm_apply, f.comm_bwd i h, (f.e i.succ).apply_symm_apply]

def PathIso.trans {m : ℕ} {dir : Fin m → Bool} {X Y Z : PathRep dir}
    (f : PathIso X Y) (g : PathIso Y Z) : PathIso X Z where
  e i := (f.e i).trans (g.e i)
  comm_fwd i h x := by
    change g.e i.succ (f.e i.succ (X.fwd i x)) = Z.fwd i (g.e i.castSucc (f.e i.castSucc x))
    rw [f.comm_fwd i h, g.comm_fwd i h]
  comm_bwd i h x := by
    change g.e i.castSucc (f.e i.castSucc (X.bwd i x)) = Z.bwd i (g.e i.succ (f.e i.succ x))
    rw [f.comm_bwd i h, g.comm_bwd i h]

/-- Direct sum of interval representations `[lo k, hi k]` (`k : Fin n`) for orientation `dir`. -/
def IntervalSumRep {m : ℕ} (dir : Fin m → Bool) {n : ℕ}
    (lo hi : Fin n → Fin (m + 1)) : PathRep dir where
  V i := { k : Fin n // lo k ≤ i ∧ i ≤ hi k } → ℂ
  instAdd _ := inferInstance
  instMod _ := inferInstance
  instFD _ := inferInstance
  fwd i :=
    { toFun := fun f x => if h : lo x.1 ≤ i.castSucc ∧ i.castSucc ≤ hi x.1 then f ⟨x.1, h⟩ else 0
      map_add' := fun f g => by
        funext x
        change (if h : _ then f ⟨x.1, h⟩ + g ⟨x.1, h⟩ else (0 : ℂ)) =
          (if h : _ then f ⟨x.1, h⟩ else 0) + (if h : _ then g ⟨x.1, h⟩ else 0)
        split_ifs <;> simp
      map_smul' := fun c f => by
        funext x
        change (if h : _ then c * f ⟨x.1, h⟩ else (0 : ℂ)) =
          c * (if h : _ then f ⟨x.1, h⟩ else 0)
        split_ifs <;> simp }
  bwd i :=
    { toFun := fun f x => if h : lo x.1 ≤ i.succ ∧ i.succ ≤ hi x.1 then f ⟨x.1, h⟩ else 0
      map_add' := fun f g => by
        funext x
        change (if h : _ then f ⟨x.1, h⟩ + g ⟨x.1, h⟩ else (0 : ℂ)) =
          (if h : _ then f ⟨x.1, h⟩ else 0) + (if h : _ then g ⟨x.1, h⟩ else 0)
        split_ifs <;> simp
      map_smul' := fun c f => by
        funext x
        change (if h : _ then c * f ⟨x.1, h⟩ else (0 : ℂ)) =
          c * (if h : _ then f ⟨x.1, h⟩ else 0)
        split_ifs <;> simp }

/-! ### Canonical total order `posDir` on interval start points -/

/-- Recursive linear ordering `posDir dir : Fin (m + 1) → ℕ` such that for `a < b`,
`posDir dir a < posDir dir b ↔ dir ⟨b.val - 1, _⟩ = false`. -/
def posDir : {m : ℕ} → (Fin m → Bool) → Fin (m + 1) → ℕ
  | 0, _, _ => 0
  | m + 1, dir, i =>
    let dir' : Fin m → Bool := fun j => dir j.castSucc
    if h : i.val ≤ m then
      if dir (Fin.last m) = false then posDir dir' ⟨i.val, by omega⟩
      else posDir dir' ⟨i.val, by omega⟩ + 1
    else
      if dir (Fin.last m) = false then m + 1 else 0

lemma posDir_lt {m : ℕ} (dir : Fin m → Bool) (i : Fin (m + 1)) : posDir dir i < m + 1 := by
  induction m with
  | zero => simp [posDir]
  | succ m ih =>
    simp only [posDir]
    split_ifs with h1 h2 h3
    · have := ih (fun j => dir j.castSucc) ⟨i.val, by omega⟩; omega
    · have := ih (fun j => dir j.castSucc) ⟨i.val, by omega⟩; omega
    · omega
    · omega

lemma posDir_inj {m : ℕ} (dir : Fin m → Bool) : Function.Injective (posDir dir) := by
  induction m with
  | zero =>
    intro a b _
    exact Fin.ext (by omega)
  | succ m ih =>
    intro a b hab
    have hlt_a : ∀ ha : a.val ≤ m, posDir (fun j => dir j.castSucc) ⟨a.val, by omega⟩ < m + 1 :=
      fun ha => posDir_lt (fun j => dir j.castSucc) ⟨a.val, by omega⟩
    have hlt_b : ∀ hb : b.val ≤ m, posDir (fun j => dir j.castSucc) ⟨b.val, by omega⟩ < m + 1 :=
      fun hb => posDir_lt (fun j => dir j.castSucc) ⟨b.val, by omega⟩
    simp only [posDir] at hab
    by_cases ha : a.val ≤ m <;> by_cases hb : b.val ≤ m
    · simp only [dif_pos ha, dif_pos hb] at hab
      by_cases hd : dir (Fin.last m) = false
      · simp only [if_pos hd] at hab
        have h := ih (fun j => dir j.castSucc) hab
        have hval : (⟨a.val, by omega⟩ : Fin (m + 1)).val = (⟨b.val, by omega⟩ : Fin (m + 1)).val :=
          congrArg Fin.val h
        exact Fin.ext hval
      · simp only [if_neg hd] at hab
        have h := ih (fun j => dir j.castSucc) (Nat.add_right_cancel hab)
        have hval : (⟨a.val, by omega⟩ : Fin (m + 1)).val = (⟨b.val, by omega⟩ : Fin (m + 1)).val :=
          congrArg Fin.val h
        exact Fin.ext hval
    · simp only [dif_pos ha, dif_neg hb] at hab
      by_cases hd : dir (Fin.last m) = false
      · simp only [if_pos hd] at hab
        have := hlt_a ha; omega
      · simp only [if_neg hd] at hab
        omega
    · simp only [dif_neg ha, dif_pos hb] at hab
      by_cases hd : dir (Fin.last m) = false
      · simp only [if_pos hd] at hab
        have := hlt_b hb; omega
      · simp only [if_neg hd] at hab
        omega
    · exact Fin.ext (by omega)

lemma posDir_lt_iff {m : ℕ} (dir : Fin m → Bool) {a b : Fin (m + 1)} (hab : a < b) :
    posDir dir a < posDir dir b ↔ dir ⟨b.val - 1, by omega⟩ = false := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hb : b.val ≤ m
    · have ha : a.val ≤ m := by omega
      have hprev := ih (fun j => dir j.castSucc) (a := ⟨a.val, by omega⟩) (b := ⟨b.val, by omega⟩)
        (Fin.mk_lt_mk.mpr hab)
      have hidx : (⟨b.val - 1, by omega⟩ : Fin m).castSucc = ⟨b.val - 1, by omega⟩ := Fin.ext rfl
      simp only [posDir, dif_pos ha, dif_pos hb]
      by_cases hd : dir (Fin.last m) = false
      · simp only [if_pos hd]
        simpa [hidx] using hprev
      · simp only [if_neg hd, Nat.add_lt_add_iff_right]
        simpa [hidx] using hprev
    · have hb_eq : b.val = m + 1 := by omega
      have ha : a.val ≤ m := by omega
      have hlast : (⟨b.val - 1, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp [hb_eq])
      have hlt : posDir (fun j => dir j.castSucc) ⟨a.val, by omega⟩ < m + 1 :=
        posDir_lt (fun j => dir j.castSucc) ⟨a.val, by omega⟩
      simp only [posDir, dif_pos ha, dif_neg hb, hlast]
      by_cases hd : dir (Fin.last m) = false
      · simp only [if_pos hd]; exact ⟨fun _ => hd, fun _ => hlt⟩
      · simp only [if_neg hd]; exact ⟨fun h => by omega, fun h => absurd h hd⟩

lemma posDir_between_le {m : ℕ} (dir : Fin m → Bool) {a b c i : Fin (m + 1)}
    (hab : posDir dir a ≤ posDir dir b) (hbc : posDir dir b ≤ posDir dir c)
    (hai : a ≤ i) (hci : c ≤ i) : b ≤ i := by
  by_contra hbi
  have hib : i < b := lt_of_not_ge hbi
  have h1 : a < b := lt_of_le_of_lt hai hib
  have h2 : c < b := lt_of_le_of_lt hci hib
  have hne1 : posDir dir a ≠ posDir dir b := fun h => ne_of_lt h1 (posDir_inj dir h)
  have hne2 : posDir dir c ≠ posDir dir b := fun h => ne_of_lt h2 (posDir_inj dir h)
  have hlt1 : posDir dir a < posDir dir b := lt_of_le_of_ne hab hne1
  have hlt2 : posDir dir b < posDir dir c := lt_of_le_of_ne hbc (Ne.symm hne2)
  have hd1 := (posDir_lt_iff dir h1).mp hlt1
  have hd2 := (posDir_lt_iff dir h2).mpr hd1
  omega

/-! ### `q`-triangular endomorphisms and lifting to `IntervalSumRep` -/

/-- A linear map `T` on `α → ℂ` is `q`-triangular if `q k₂ < q k₁ → T (e_{k₁}) k₂ = 0`. -/
def IsTriangular {α : Type} [DecidableEq α] (q : α → ℕ) (T : (α → ℂ) →ₗ[ℂ] (α → ℂ)) : Prop :=
  ∀ k₁ k₂ : α, q k₂ < q k₁ → T (Pi.single k₁ 1) k₂ = 0

lemma linearMap_apply_eq_sum {α : Type} [Fintype α] [DecidableEq α]
    (T : (α → ℂ) →ₗ[ℂ] (α → ℂ)) (f : α → ℂ) (k₂ : α) :
    T f k₂ = ∑ k₁ : α, f k₁ * T (Pi.single k₁ 1) k₂ := by
  have hf : f = ∑ k₁ : α, f k₁ • Pi.single k₁ (1 : ℂ) := by
    funext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hf]
  simp [map_sum, map_smul, Finset.sum_apply]

lemma isTriangular_id {α : Type} [DecidableEq α] (q : α → ℕ) :
    IsTriangular q (LinearMap.id : (α → ℂ) →ₗ[ℂ] (α → ℂ)) := by
  intro k₁ k₂ hlt
  have hne : k₂ ≠ k₁ := fun h => by subst h; omega
  simp [hne]

lemma isTriangular_comp {α : Type} [Fintype α] [DecidableEq α] {q : α → ℕ}
    {T₁ T₂ : (α → ℂ) →ₗ[ℂ] (α → ℂ)} (h₁ : IsTriangular q T₁) (h₂ : IsTriangular q T₂) :
    IsTriangular q (T₁.comp T₂) := by
  intro k₁ k₃ hlt
  change T₁ (T₂ (Pi.single k₁ 1)) k₃ = 0
  rw [linearMap_apply_eq_sum T₁]
  refine Finset.sum_eq_zero fun k₂ _ => ?_
  by_cases h12 : q k₂ < q k₁
  · rw [h₂ k₁ k₂ h12, zero_mul]
  · have h32 : q k₃ < q k₂ := by omega
    rw [h₁ k₂ k₃ h32, mul_zero]

lemma isTriangular_iff_subspace {α : Type} [Fintype α] [DecidableEq α] {q : α → ℕ}
    (T : (α → ℂ) →ₗ[ℂ] (α → ℂ)) :
    IsTriangular q T ↔
      ∀ (t : ℕ) (f : α → ℂ), (∀ k, q k < t → f k = 0) → ∀ k, q k < t → T f k = 0 := by
  constructor
  · intro hT t f hf k₂ hk₂
    rw [linearMap_apply_eq_sum T]
    refine Finset.sum_eq_zero fun k₁ _ => ?_
    by_cases hk₁ : q k₁ < t
    · rw [hf k₁ hk₁, zero_mul]
    · rw [hT k₁ k₂ (by omega), mul_zero]
  · intro h k₁ k₂ hlt
    refine h (q k₁) (Pi.single k₁ 1) ?_ k₂ hlt
    intro k hk
    have hne : k ≠ k₁ := fun heq => by subst heq; omega
    simp [hne]

lemma isTriangular_symm {α : Type} [Fintype α] [DecidableEq α] {q : α → ℕ}
    (e : (α → ℂ) ≃ₗ[ℂ] (α → ℂ)) (he : IsTriangular q e.toLinearMap) :
    IsTriangular q e.symm.toLinearMap := by
  rw [isTriangular_iff_subspace] at he ⊢
  intro t f hf
  let F : Submodule ℂ (α → ℂ) :=
    { carrier := { g | ∀ k, q k < t → g k = 0 }
      add_mem' := fun ha hb k hk => by simp [ha k hk, hb k hk]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun c _ ha k hk => by simp [ha k hk] }
  have hle : F.map e.toLinearMap ≤ F := by
    rintro _ ⟨g, hg, rfl⟩
    exact he t g hg
  have hdim : Module.finrank ℂ (F.map e.toLinearMap) = Module.finrank ℂ F :=
    LinearEquiv.finrank_eq (e.submoduleMap F).symm
  have heq : F.map e.toLinearMap = F := Submodule.eq_of_le_of_finrank_eq hle hdim
  have hmem : f ∈ F.map e.toLinearMap := by rw [heq]; exact hf
  rcases hmem with ⟨g, hg, hge⟩
  have hfg : e.symm f = g := by rw [← hge]; exact e.symm_apply_apply g
  intro k hk
  rw [show e.symm.toLinearMap f = g from hfg]
  exact hg k hk

/-- Lift a `q`-triangular endomorphism on active intervals ending at `Fin.last m` to all vertices
of `IntervalSumRep dir lo hi`. -/
def liftMap {m n : ℕ} (dir : Fin m → Bool) (lo hi : Fin n → Fin (m + 1))
    (T : ({ k : Fin n // hi k = Fin.last m } → ℂ) →ₗ[ℂ] ({ k : Fin n // hi k = Fin.last m } → ℂ))
    (i : Fin (m + 1)) :
    (IntervalSumRep dir lo hi).V i →ₗ[ℂ] (IntervalSumRep dir lo hi).V i where
  toFun f x :=
    if hact : hi x.1 = Fin.last m then
      ∑ k₁ : { k : Fin n // hi k = Fin.last m },
        if h₁ : lo k₁.1 ≤ i ∧ i ≤ hi k₁.1 then
          f ⟨k₁.1, h₁⟩ * T (Pi.single k₁ 1) ⟨x.1, hact⟩
        else 0
    else f x
  map_add' f g := by
    funext x
    change (if hact : hi x.1 = Fin.last m then
      ∑ k₁ : { k : Fin n // hi k = Fin.last m },
        if h₁ : lo k₁.1 ≤ i ∧ i ≤ hi k₁.1 then
          (f ⟨k₁.1, h₁⟩ + g ⟨k₁.1, h₁⟩) * T (Pi.single k₁ 1) ⟨x.1, hact⟩
        else 0
      else f x + g x) =
      (if hact : hi x.1 = Fin.last m then
        ∑ k₁ : { k : Fin n // hi k = Fin.last m },
          if h₁ : lo k₁.1 ≤ i ∧ i ≤ hi k₁.1 then
            f ⟨k₁.1, h₁⟩ * T (Pi.single k₁ 1) ⟨x.1, hact⟩
          else 0
      else f x) +
      (if hact : hi x.1 = Fin.last m then
        ∑ k₁ : { k : Fin n // hi k = Fin.last m },
          if h₁ : lo k₁.1 ≤ i ∧ i ≤ hi k₁.1 then
            g ⟨k₁.1, h₁⟩ * T (Pi.single k₁ 1) ⟨x.1, hact⟩
          else 0
      else g x)
    by_cases hact : hi x.1 = Fin.last m
    · simp only [dif_pos hact]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      split_ifs <;> ring
    · simp only [dif_neg hact]
  map_smul' c f := by
    funext x
    change (if hact : hi x.1 = Fin.last m then
      ∑ k₁ : { k : Fin n // hi k = Fin.last m },
        if h₁ : lo k₁.1 ≤ i ∧ i ≤ hi k₁.1 then
          (c * f ⟨k₁.1, h₁⟩) * T (Pi.single k₁ 1) ⟨x.1, hact⟩
        else 0
      else c * f x) =
      c * (if hact : hi x.1 = Fin.last m then
        ∑ k₁ : { k : Fin n // hi k = Fin.last m },
          if h₁ : lo k₁.1 ≤ i ∧ i ≤ hi k₁.1 then
            f ⟨k₁.1, h₁⟩ * T (Pi.single k₁ 1) ⟨x.1, hact⟩
          else 0
      else f x)
    by_cases hact : hi x.1 = Fin.last m
    · simp only [dif_pos hact]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      split_ifs <;> ring
    · simp only [dif_neg hact]

lemma liftMap_id {m n : ℕ} (dir : Fin m → Bool) (lo hi : Fin n → Fin (m + 1)) (i : Fin (m + 1)) :
    liftMap dir lo hi LinearMap.id i = LinearMap.id := by
  ext1 f; funext ⟨k, hk⟩
  change (if hact : hi k = Fin.last m then _ else f ⟨k, hk⟩) = f ⟨k, hk⟩
  by_cases hact : hi k = Fin.last m
  · simp only [dif_pos hact, LinearMap.id_apply]
    have hterm : ∀ k₁ : { k : Fin n // hi k = Fin.last m },
        (if h₁ : lo k₁.1 ≤ i ∧ i ≤ hi k₁.1 then
          f ⟨k₁.1, h₁⟩ * (Pi.single k₁ (1 : ℂ) : { k : Fin n // hi k = Fin.last m } → ℂ) ⟨k, hact⟩
        else 0) =
        if k₁ = ⟨k, hact⟩ then f ⟨k, hk⟩ else 0 := fun k₁ => by
      by_cases heq : k₁ = ⟨k, hact⟩
      · subst heq; simp [hk]
      · have hne : (⟨k, hact⟩ : { k : Fin n // hi k = Fin.last m }) ≠ k₁ := Ne.symm heq
        simp [heq, hne]
    simp_rw [hterm]
    simp
  · simp only [dif_neg hact]

lemma liftMap_comp {m n : ℕ} (dir : Fin m → Bool) (lo hi : Fin n → Fin (m + 1))
    {T₁ T₂ : ({ k : Fin n // hi k = Fin.last m } → ℂ) →ₗ[ℂ]
      ({ k : Fin n // hi k = Fin.last m } → ℂ)}
    (hT₁ : IsTriangular (fun k => posDir dir (lo k.1)) T₁)
    (hT₂ : IsTriangular (fun k => posDir dir (lo k.1)) T₂) (i : Fin (m + 1)) :
    liftMap dir lo hi (T₁.comp T₂) i =
      (liftMap dir lo hi T₁ i).comp (liftMap dir lo hi T₂ i) := by
  ext1 f; funext ⟨k₃, hk₃⟩
  change (if hact₃ : hi k₃ = Fin.last m then _ else f ⟨k₃, hk₃⟩) =
    (if hact₃ : hi k₃ = Fin.last m then _ else liftMap dir lo hi T₂ i f ⟨k₃, hk₃⟩)
  by_cases hact₃ : hi k₃ = Fin.last m
  · simp only [dif_pos hact₃]
    have hinner : ∀ k₂ : { k : Fin n // hi k = Fin.last m },
        (if h₂ : lo k₂.1 ≤ i ∧ i ≤ hi k₂.1 then
          liftMap dir lo hi T₂ i f ⟨k₂.1, h₂⟩ * T₁ (Pi.single k₂ 1) ⟨k₃, hact₃⟩
        else 0) =
        ∑ k₁ : { k : Fin n // hi k = Fin.last m },
          if h₁ : lo k₁.1 ≤ i ∧ i ≤ hi k₁.1 then
            if lo k₂.1 ≤ i ∧ i ≤ hi k₂.1 then
              f ⟨k₁.1, h₁⟩ * (T₂ (Pi.single k₁ 1) k₂ * T₁ (Pi.single k₂ 1) ⟨k₃, hact₃⟩)
            else 0
          else 0 := fun k₂ => by
      by_cases h₂ : lo k₂.1 ≤ i ∧ i ≤ hi k₂.1
      · simp only [dif_pos h₂, if_pos h₂]
        change (if hact₂ : hi k₂.1 = Fin.last m then _ else _) * _ = _
        simp only [dif_pos k₂.2, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k₁ _ => ?_
        split_ifs <;> ring
      · simp only [dif_neg h₂, if_neg h₂, dite_eq_ite, ite_self, Finset.sum_const_zero]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    by_cases h₁ : lo k₁.1 ≤ i ∧ i ≤ hi k₁.1
    · simp only [dif_pos h₁]
      change f ⟨k₁.1, h₁⟩ * T₁ (T₂ (Pi.single k₁ 1)) ⟨k₃, hact₃⟩ = _
      rw [linearMap_apply_eq_sum T₁, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₂ _ => ?_
      by_cases h₂ : lo k₂.1 ≤ i ∧ i ≤ hi k₂.1
      · simp only [if_pos h₂]
      · simp only [if_neg h₂]
        have hhi₂ : i ≤ hi k₂.1 := by rw [k₂.2]; exact Fin.le_last i
        have hnotlo : ¬ lo k₂.1 ≤ i := fun hlo => h₂ ⟨hlo, hhi₂⟩
        by_cases hq1 : posDir dir (lo k₂.1) < posDir dir (lo k₁.1)
        · rw [hT₂ k₁ k₂ hq1, zero_mul, mul_zero]
        · by_cases hq2 : posDir dir (lo k₃) < posDir dir (lo k₂.1)
          · rw [hT₁ k₂ ⟨k₃, hact₃⟩ hq2, mul_zero, mul_zero]
          · exfalso
            exact hnotlo (posDir_between_le dir (le_of_not_gt hq1) (le_of_not_gt hq2) h₁.1 hk₃.1)
    · simp only [dif_neg h₁, Finset.sum_const_zero]
  · simp only [dif_neg hact₃]
    change f ⟨k₃, hk₃⟩ = if h : hi k₃ = Fin.last m then _ else f ⟨k₃, hk₃⟩
    simp only [dif_neg hact₃]

lemma liftMap_comm_fwd {m n : ℕ} (dir : Fin m → Bool) (lo hi : Fin n → Fin (m + 1))
    {T : ({ k : Fin n // hi k = Fin.last m } → ℂ) →ₗ[ℂ] ({ k : Fin n // hi k = Fin.last m } → ℂ)}
    (hT : IsTriangular (fun k => posDir dir (lo k.1)) T)
    (j : Fin m) (hdir : dir j = true) (f : (IntervalSumRep dir lo hi).V j.castSucc) :
    liftMap dir lo hi T j.succ ((IntervalSumRep dir lo hi).fwd j f) =
      (IntervalSumRep dir lo hi).fwd j (liftMap dir lo hi T j.castSucc f) := by
  funext ⟨k, hk⟩
  change (if hact : hi k = Fin.last m then _ else _) =
    (if hprev : lo k ≤ j.castSucc ∧ j.castSucc ≤ hi k then _ else 0)
  by_cases hact : hi k = Fin.last m
  · simp only [dif_pos hact]
    by_cases hprev : lo k ≤ j.castSucc ∧ j.castSucc ≤ hi k
    · simp only [dif_pos hprev]
      change _ = if hact' : hi k = Fin.last m then _ else _
      simp only [dif_pos hact]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      have hhi₁ : j.castSucc ≤ hi k₁.1 := by rw [k₁.2]; exact Fin.le_last _
      have hhi₁' : j.succ ≤ hi k₁.1 := by rw [k₁.2]; exact Fin.le_last _
      by_cases hlo₁ : lo k₁.1 ≤ j.castSucc
      · have hlo₁' : lo k₁.1 ≤ j.succ := le_trans hlo₁ (Fin.le_of_lt (Fin.castSucc_lt_succ (i := j)))
        simp only [dif_pos (And.intro hlo₁' hhi₁'), dif_pos (And.intro hlo₁ hhi₁)]
        change (if h : lo k₁.1 ≤ j.castSucc ∧ j.castSucc ≤ hi k₁.1 then f ⟨k₁.1, h⟩ else 0) * _ = _
        simp only [dif_pos (And.intro hlo₁ hhi₁)]
      · have hnp : ¬ (lo k₁.1 ≤ j.castSucc ∧ j.castSucc ≤ hi k₁.1) := fun h => hlo₁ h.1
        simp only [dif_neg hnp]
        by_cases hlo₁' : lo k₁.1 ≤ j.succ
        · simp only [dif_pos (And.intro hlo₁' hhi₁')]
          change (if h : lo k₁.1 ≤ j.castSucc ∧ j.castSucc ≤ hi k₁.1 then f ⟨k₁.1, h⟩ else 0) * _ = 0
          simp only [dif_neg hnp, zero_mul]
        · have hnp' : ¬ (lo k₁.1 ≤ j.succ ∧ j.succ ≤ hi k₁.1) := fun h => hlo₁' h.1
          simp only [dif_neg hnp']
    · simp only [dif_neg hprev]
      have hhi_k : j.castSucc ≤ hi k := by rw [hact]; exact Fin.le_last _
      have hlo_eq : lo k = j.succ := by
        have h1 : (lo k).val ≤ j.val + 1 := hk.1
        have h2 : ¬ (lo k).val ≤ j.val := fun h => hprev ⟨h, hhi_k⟩
        exact Fin.ext (by change (lo k).val = j.val + 1; omega)
      refine Finset.sum_eq_zero fun k₁ _ => ?_
      by_cases h₁ : lo k₁.1 ≤ j.succ ∧ j.succ ≤ hi k₁.1
      · simp only [dif_pos h₁]
        change (if h : lo k₁.1 ≤ j.castSucc ∧ j.castSucc ≤ hi k₁.1 then f ⟨k₁.1, h⟩ else 0) * _ = 0
        by_cases h₁p : lo k₁.1 ≤ j.castSucc ∧ j.castSucc ≤ hi k₁.1
        · simp only [dif_pos h₁p]
          have hlt : lo k₁.1 < lo k := by
            rw [hlo_eq]; exact lt_of_le_of_lt h₁p.1 (Fin.castSucc_lt_succ (i := j))
          have hidx : (⟨(lo k).val - 1, by omega⟩ : Fin m) = j := Fin.ext (by simp [hlo_eq])
          have hnotlt : ¬ posDir dir (lo k₁.1) < posDir dir (lo k) := by
            rw [posDir_lt_iff dir hlt, hidx, hdir]; decide
          have hne : posDir dir (lo k) ≠ posDir dir (lo k₁.1) := fun h =>
            ne_of_lt hlt (posDir_inj dir h.symm)
          have hq : posDir dir (lo k) < posDir dir (lo k₁.1) :=
            lt_of_le_of_ne (le_of_not_gt hnotlt) hne
          rw [hT k₁ ⟨k, hact⟩ hq, mul_zero]
        · simp only [dif_neg h₁p, zero_mul]
      · simp only [dif_neg h₁]
  · simp only [dif_neg hact]
    change (if h : lo k ≤ j.castSucc ∧ j.castSucc ≤ hi k then f ⟨k, h⟩ else 0) =
      if hprev : lo k ≤ j.castSucc ∧ j.castSucc ≤ hi k then
        (if hact' : hi k = Fin.last m then _ else f ⟨k, hprev⟩) else 0
    by_cases hprev : lo k ≤ j.castSucc ∧ j.castSucc ≤ hi k
    · simp only [dif_pos hprev, dif_neg hact]
    · simp only [dif_neg hprev]

lemma liftMap_comm_bwd {m n : ℕ} (dir : Fin m → Bool) (lo hi : Fin n → Fin (m + 1))
    {T : ({ k : Fin n // hi k = Fin.last m } → ℂ) →ₗ[ℂ] ({ k : Fin n // hi k = Fin.last m } → ℂ)}
    (hT : IsTriangular (fun k => posDir dir (lo k.1)) T)
    (j : Fin m) (hdir : dir j = false) (f : (IntervalSumRep dir lo hi).V j.succ) :
    liftMap dir lo hi T j.castSucc ((IntervalSumRep dir lo hi).bwd j f) =
      (IntervalSumRep dir lo hi).bwd j (liftMap dir lo hi T j.succ f) := by
  funext ⟨k, hk⟩
  have hnext : lo k ≤ j.succ ∧ j.succ ≤ hi k ∨ hi k = j.castSucc := by
    by_cases h : j.succ ≤ hi k
    · left; exact ⟨le_trans hk.1 (Fin.le_of_lt (Fin.castSucc_lt_succ (i := j))), h⟩
    · right
      have h1 : j.val ≤ (hi k).val := hk.2
      have h2 : ¬ j.val + 1 ≤ (hi k).val := h
      exact Fin.ext (by change (hi k).val = j.val; omega)
  by_cases hact : hi k = Fin.last m
  · have hnext' : lo k ≤ j.succ ∧ j.succ ≤ hi k :=
      ⟨le_trans hk.1 (Fin.le_of_lt (Fin.castSucc_lt_succ (i := j))), by rw [hact]; exact Fin.le_last _⟩
    change (if hact' : hi k = Fin.last m then _ else _) =
      if h : lo k ≤ j.succ ∧ j.succ ≤ hi k then
        (if hact'' : hi k = Fin.last m then _ else _) else 0
    simp only [dif_pos hact, dif_pos hnext']
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    have hhi₁ : j.castSucc ≤ hi k₁.1 := by rw [k₁.2]; exact Fin.le_last _
    have hhi₁' : j.succ ≤ hi k₁.1 := by rw [k₁.2]; exact Fin.le_last _
    by_cases hlo₁ : lo k₁.1 ≤ j.castSucc
    · have hlo₁' : lo k₁.1 ≤ j.succ := le_trans hlo₁ (Fin.le_of_lt (Fin.castSucc_lt_succ (i := j)))
      simp only [dif_pos (And.intro hlo₁ hhi₁), dif_pos (And.intro hlo₁' hhi₁')]
      change (if h : lo k₁.1 ≤ j.succ ∧ j.succ ≤ hi k₁.1 then f ⟨k₁.1, h⟩ else 0) * _ = _
      simp only [dif_pos (And.intro hlo₁' hhi₁')]
    · have hnp : ¬ (lo k₁.1 ≤ j.castSucc ∧ j.castSucc ≤ hi k₁.1) := fun h => hlo₁ h.1
      simp only [dif_neg hnp]
      by_cases hlo₁' : lo k₁.1 ≤ j.succ
      · simp only [dif_pos (And.intro hlo₁' hhi₁')]
        have hlo_eq : lo k₁.1 = j.succ := by
          have h1 : (lo k₁.1).val ≤ j.val + 1 := hlo₁'
          have h2 : ¬ (lo k₁.1).val ≤ j.val := hlo₁
          exact Fin.ext (by change (lo k₁.1).val = j.val + 1; omega)
        have hlt : lo k < lo k₁.1 := by
          rw [hlo_eq]; exact lt_of_le_of_lt hk.1 (Fin.castSucc_lt_succ (i := j))
        have hidx : (⟨(lo k₁.1).val - 1, by omega⟩ : Fin m) = j := Fin.ext (by simp [hlo_eq])
        have hq : posDir dir (lo k) < posDir dir (lo k₁.1) := by
          rw [posDir_lt_iff dir hlt, hidx, hdir]
        rw [hT k₁ ⟨k, hact⟩ hq, mul_zero]
      · have hnp' : ¬ (lo k₁.1 ≤ j.succ ∧ j.succ ≤ hi k₁.1) := fun h => hlo₁' h.1
        simp only [dif_neg hnp']
  · change (if hact' : hi k = Fin.last m then _ else
        if h : lo k ≤ j.succ ∧ j.succ ≤ hi k then f ⟨k, h⟩ else 0) =
      if h : lo k ≤ j.succ ∧ j.succ ≤ hi k then
        (if hact'' : hi k = Fin.last m then _ else f ⟨k, h⟩) else 0
    simp only [dif_neg hact]

/-- Lift a `q`-triangular linear equivalence on active intervals to a `PathIso` on `IntervalSumRep`. -/
def liftIso {m n : ℕ} (dir : Fin m → Bool) (lo hi : Fin n → Fin (m + 1))
    (e : ({ k : Fin n // hi k = Fin.last m } → ℂ) ≃ₗ[ℂ] ({ k : Fin n // hi k = Fin.last m } → ℂ))
    (he : IsTriangular (fun k => posDir dir (lo k.1)) e.toLinearMap) :
    PathIso (IntervalSumRep dir lo hi) (IntervalSumRep dir lo hi) where
  e i :=
    LinearEquiv.ofLinearMap (liftMap dir lo hi e.toLinearMap i)
      (liftMap dir lo hi e.symm.toLinearMap i)
      (by
        rw [← liftMap_comp dir lo hi he (isTriangular_symm e he), LinearEquiv.comp_coe,
          LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap, liftMap_id])
      (by
        rw [← liftMap_comp dir lo hi (isTriangular_symm e he) he, LinearEquiv.comp_coe,
          LinearEquiv.self_trans_symm, LinearEquiv.refl_toLinearMap, liftMap_id])
  comm_fwd j hdir f := liftMap_comm_fwd dir lo hi he j hdir f
  comm_bwd j hdir f := liftMap_comm_bwd dir lo hi he j hdir f

/-! ### Weighted triangular Gaussian elimination -/

/-- Canonical equivalence identifying `(IntervalSumRep dir lo hi).V (Fin.last m)` with active
interval coordinates `active → ℂ`, assuming `∀ k, lo k ≤ hi k`. -/
def lastVertexEquiv {m n : ℕ} (dir : Fin m → Bool) (lo hi : Fin n → Fin (m + 1))
    (hlo : ∀ k, lo k ≤ hi k) :
    (IntervalSumRep dir lo hi).V (Fin.last m) ≃ₗ[ℂ]
      ({ k : Fin n // hi k = Fin.last m } → ℂ) where
  toFun f k := f ⟨k.1, ⟨le_trans (hlo k.1) (le_of_eq k.2), le_of_eq k.2.symm⟩⟩
  invFun g k := g ⟨k.1, le_antisymm (Fin.le_last _) k.2.2⟩
  left_inv f := by funext ⟨k, hk⟩; rfl
  right_inv g := by funext ⟨k, hk⟩; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma liftIso_last {m n : ℕ} (dir : Fin m → Bool) (lo hi : Fin n → Fin (m + 1))
    (hlo : ∀ k, lo k ≤ hi k)
    (e : ({ k : Fin n // hi k = Fin.last m } → ℂ) ≃ₗ[ℂ] ({ k : Fin n // hi k = Fin.last m } → ℂ))
    (he : IsTriangular (fun k => posDir dir (lo k.1)) e.toLinearMap)
    (f : (IntervalSumRep dir lo hi).V (Fin.last m)) :
    lastVertexEquiv dir lo hi hlo ((liftIso dir lo hi e he).e (Fin.last m) f) =
      e (lastVertexEquiv dir lo hi hlo f) := by
  funext ⟨k, hact⟩
  change (if hact' : hi k = Fin.last m then
    ∑ k₁ : { k : Fin n // hi k = Fin.last m },
      if h₁ : lo k₁.1 ≤ Fin.last m ∧ Fin.last m ≤ hi k₁.1 then
        f ⟨k₁.1, h₁⟩ * e.toLinearMap (Pi.single k₁ 1) ⟨k, hact'⟩
      else 0
    else f ⟨k, _⟩) = e.toLinearMap (lastVertexEquiv dir lo hi hlo f) ⟨k, hact⟩
  simp only [dif_pos hact]
  rw [linearMap_apply_eq_sum e.toLinearMap]
  refine Finset.sum_congr rfl fun k₁ _ => ?_
  have h₁ : lo k₁.1 ≤ Fin.last m ∧ Fin.last m ≤ hi k₁.1 :=
    ⟨le_trans (hlo k₁.1) (le_of_eq k₁.2), le_of_eq k₁.2.symm⟩
  simp only [dif_pos h₁]
  rfl

/-- Column elimination by a `q`-triangular linear equivalence: given `φ : (α → ℂ) →ₗ[ℂ] W`,
there exist a pivot subset `P : Finset α` and a `q`-triangular equivalence `T` such that
`φ (T e_k) = 0` for `k ∉ P` and `{φ (T e_k) | k ∈ P}` is linearly independent. -/
lemma exists_triangular_col_elim {α W : Type} [Fintype α] [DecidableEq α]
    [AddCommGroup W] [Module ℂ W]
    (q : α → ℕ) (φ : (α → ℂ) →ₗ[ℂ] W) :
    ∃ (P : Finset α) (T : (α → ℂ) ≃ₗ[ℂ] (α → ℂ)),
      IsTriangular q T.toLinearMap ∧
      (∀ k : α, k ∉ P → φ (T (Pi.single k 1)) = 0) ∧
      LinearIndependent ℂ (fun k : P => φ (T (Pi.single k.1 1))) := by
  classical
  let r := Fintype.card α
  let e0 : Fin r ≃ α := (Fintype.equivFin α).symm
  let v : Fin r → ℕᵒᵈ := fun i => OrderDual.toDual (q (e0 i))
  let σ : Equiv.Perm (Fin r) := Tuple.sort v
  let π : Fin r ≃ α := σ.trans e0
  have hπ_anti : ∀ i j : Fin r, i ≤ j → q (π j) ≤ q (π i) := fun i j hij =>
    Tuple.monotone_sort v hij
  let prev : Fin r → Submodule ℂ W := fun i =>
    Submodule.span ℂ (Set.image (fun s : { s : Fin r // s < i } => φ (Pi.single (π s.1) 1)) Set.univ)
  let Pidx : Finset (Fin r) := Finset.univ.filter fun i => φ (Pi.single (π i) 1) ∉ prev i
  let P : Finset α := Pidx.image π
  have hmemP : ∀ i : Fin r, π i ∈ P ↔ φ (Pi.single (π i) 1) ∉ prev i := fun i => by
    simp [P, Pidx, π.injective.eq_iff]
  have hnonpiv : ∀ i : Fin r, φ (Pi.single (π i) 1) ∈ prev i →
      ∃ c : Fin r → ℂ, (∀ s, ¬ s < i → c s = 0) ∧
        φ (Pi.single (π i) 1) = ∑ s : Fin r, c s • φ (Pi.single (π s) 1) := by
    intro i hi
    have h1 : φ (Pi.single (π i) 1) ∈
        Submodule.span ℂ (Set.range fun s : { s : Fin r // s < i } => φ (Pi.single (π s.1) 1)) := by
      simpa [prev] using hi
    rcases (Submodule.mem_span_range_iff_exists_fun ℂ).mp h1 with ⟨a, ha⟩
    refine ⟨fun s => if hs : s < i then a ⟨s, hs⟩ else 0, fun s hs => dif_neg hs, ?_⟩
    rw [← ha]
    symm
    calc ∑ s : Fin r, (if hs : s < i then a ⟨s, hs⟩ else 0) • φ (Pi.single (π s) 1)
        = ∑ s ∈ Finset.univ.filter (fun s : Fin r => s < i),
            (if hs : s < i then a ⟨s, hs⟩ else 0) • φ (Pi.single (π s) 1) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs => ?_
          have hns : ¬ s < i := by simpa using hs
          simp [hns]
      _ = ∑ s : { s : Fin r // s < i }, a s • φ (Pi.single (π s.1) 1) := by
          refine Finset.sum_bij (fun s hs => ⟨s, (Finset.mem_filter.mp hs).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun s _ => ⟨s.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩, rfl⟩)
            (fun s hs => by simp [(Finset.mem_filter.mp hs).2])
  have hex_u : ∀ i : Fin r, ∃ c : Fin r → ℂ,
      (∀ s, ¬ s < i → c s = 0) ∧
      (π i ∈ P → c = 0) ∧
      (π i ∉ P → φ (Pi.single (π i) 1) = ∑ s : Fin r, c s • φ (Pi.single (π s) 1)) := by
    intro i
    by_cases hp : π i ∈ P
    · exact ⟨0, fun _ _ => rfl, fun _ => rfl, fun h => absurd hp h⟩
    · have hi : φ (Pi.single (π i) 1) ∈ prev i := by
        have := (hmemP i).not.mp hp
        push Not at this
        exact this
      rcases hnonpiv i hi with ⟨c, hc0, hceq⟩
      exact ⟨c, hc0, fun h => absurd h hp, fun _ => hceq⟩
  choose coeff hcoeff0 hcoeffP hcoeffNP using hex_u
  let u : Fin r → (α → ℂ) := fun i =>
    Pi.single (π i) 1 - ∑ s : Fin r, coeff i s • Pi.single (π s) 1
  let Tlin : (α → ℂ) →ₗ[ℂ] (α → ℂ) :=
    { toFun := fun f => ∑ i : Fin r, f (π i) • u i
      map_add' := fun f g => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a f => by
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum] }
  have hTsingle : ∀ i : Fin r, Tlin (Pi.single (π i) 1) = u i := fun i => by
    change ∑ j : Fin r, (Pi.single (π i) (1 : ℂ) : α → ℂ) (π j) • u j = u i
    have hterm : ∀ j : Fin r, (Pi.single (π i) (1 : ℂ) : α → ℂ) (π j) • u j =
        if j = i then u i else 0 := fun j => by
      by_cases hji : j = i
      · subst hji; simp
      · have hne : π j ≠ π i := fun h => hji (π.injective h)
        simp [hji, hne]
    simp_rw [hterm]
    simp
  have hu_coord : ∀ i j : Fin r, u i (π j) =
      (if j = i then 1 else 0) - coeff i j := fun i j => by
    simp only [u, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      π.injective.eq_iff]
    congr 1
    have hterm : ∀ s : Fin r, coeff i s * (if j = s then (1 : ℂ) else 0) =
        if s = j then coeff i j else 0 := fun s => by
      by_cases hsj : s = j
      · subst hsj; simp
      · have hne : j ≠ s := Ne.symm hsj
        simp [hsj, hne]
    simp_rw [hterm]
    simp
  have hT_tri : IsTriangular q Tlin := by
    intro k₁ k₂ hlt
    obtain ⟨i, rfl⟩ := π.surjective k₁
    obtain ⟨j, rfl⟩ := π.surjective k₂
    rw [hTsingle i, hu_coord i j]
    have hij : i < j := by
      by_contra h
      have hle : j ≤ i := le_of_not_gt h
      have := hπ_anti j i hle
      omega
    have hne : j ≠ i := ne_of_gt hij
    have hns : ¬ j < i := not_lt_of_gt hij
    rw [if_neg hne, hcoeff0 i j hns, sub_self]
  have hT_inj : Function.Injective Tlin := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    by_contra hne
    have hex : ∃ i : Fin r, f (π i) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hne
      funext k
      obtain ⟨i, rfl⟩ := π.surjective k
      exact hall i
    let S : Finset (Fin r) := Finset.univ.filter fun i => f (π i) ≠ 0
    have hSne : S.Nonempty := by
      rcases hex with ⟨i, hi⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    let imax := S.max' hSne
    have himax_mem : imax ∈ S := Finset.max'_mem S hSne
    have himax_ne : f (π imax) ≠ 0 := (Finset.mem_filter.mp himax_mem).2
    have hzero : Tlin f (π imax) = 0 := congrFun hf (π imax)
    have hcalc : Tlin f (π imax) = f (π imax) := by
      change (∑ i : Fin r, f (π i) • u i) (π imax) = f (π imax)
      rw [Finset.sum_apply]
      have hterm : ∀ i : Fin r, (f (π i) • u i) (π imax) =
          if i = imax then f (π imax) else 0 := fun i => by
        simp only [Pi.smul_apply, smul_eq_mul, hu_coord i imax]
        by_cases heq : i = imax
        · subst heq
          rw [if_pos rfl, if_pos rfl, hcoeff0 imax imax (lt_irrefl imax), sub_zero, mul_one]
        · rw [if_neg heq]
          by_cases hfi : f (π i) = 0
          · rw [hfi, zero_mul]
          · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfi⟩
            have hle : i ≤ imax := Finset.le_max' S i hiS
            have hlt : i < imax := lt_of_le_of_ne hle heq
            rw [if_neg (Ne.symm heq), hcoeff0 i imax (not_lt_of_gt hlt), sub_self, mul_zero]
      simp_rw [hterm]
      simp
    exact himax_ne (hcalc.symm.trans hzero)
  let T : (α → ℂ) ≃ₗ[ℂ] (α → ℂ) := LinearEquiv.ofInjectiveEndo Tlin hT_inj
  refine ⟨P, T, hT_tri, ?_, ?_⟩
  · intro k hk
    obtain ⟨i, rfl⟩ := π.surjective k
    change φ (Tlin (Pi.single (π i) 1)) = 0
    rw [hTsingle i]
    simp only [u, map_sub, map_sum, map_smul]
    rw [hcoeffNP i hk, sub_self]
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hne
    have hex : ∃ i : Fin r, ∃ hi : π i ∈ P, g ⟨π i, hi⟩ ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hne
      intro ⟨k, hk⟩
      obtain ⟨i, rfl⟩ := π.surjective k
      exact hall i hk
    let S : Finset (Fin r) := Finset.univ.filter fun i =>
      ∃ hi : π i ∈ P, g ⟨π i, hi⟩ ≠ 0
    have hSne : S.Nonempty := by
      rcases hex with ⟨i, hi, hgi⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hgi⟩⟩
    let imax := S.max' hSne
    rcases (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2 with ⟨himaxP, hgnz⟩
    have hTeq : ∀ k : P, T (Pi.single k.1 1) = Pi.single k.1 1 := fun ⟨k, hk⟩ => by
      obtain ⟨i, rfl⟩ := π.surjective k
      change Tlin (Pi.single (π i) 1) = Pi.single (π i) 1
      rw [hTsingle i]
      simp only [u, hcoeffP i hk, Pi.zero_apply, zero_smul, Finset.sum_const_zero, sub_zero]
    simp_rw [hTeq] at hg
    have hinprev : φ (Pi.single (π imax) 1) ∈ prev imax := by
      have hsplit : g ⟨π imax, himaxP⟩ • φ (Pi.single (π imax) 1) +
          ∑ k ∈ Finset.univ.erase ⟨π imax, himaxP⟩, g k • φ (Pi.single k.1 1) = 0 :=
        (Finset.add_sum_erase Finset.univ (fun k : P => g k • φ (Pi.single k.1 1))
          (Finset.mem_univ ⟨π imax, himaxP⟩)).trans hg
      have hsol : φ (Pi.single (π imax) 1) =
          (-(g ⟨π imax, himaxP⟩)⁻¹) •
            ∑ k ∈ Finset.univ.erase ⟨π imax, himaxP⟩, g k • φ (Pi.single k.1 1) := by
        have h1 : g ⟨π imax, himaxP⟩ • φ (Pi.single (π imax) 1) =
            -(∑ k ∈ Finset.univ.erase ⟨π imax, himaxP⟩, g k • φ (Pi.single k.1 1)) :=
          eq_neg_of_add_eq_zero_left hsplit
        rw [neg_smul, ← smul_neg, ← h1, smul_smul, inv_mul_cancel₀ hgnz, one_smul]
      rw [hsol]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k hk => ?_)
      by_cases hgk : g k = 0
      · rw [hgk, zero_smul]; exact Submodule.zero_mem _
      · obtain ⟨j, hj⟩ := π.surjective k.1
        have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj ▸ k.2, by
          convert hgk using 1; exact congrArg g (Subtype.ext hj)⟩
        have hjle : j ≤ imax := Finset.le_max' S j hjS
        have hjne : j ≠ imax := fun heq => by
          have hk_eq : k = ⟨π imax, himaxP⟩ := Subtype.ext (by rw [← hj, heq])
          exact (Finset.mem_erase.mp hk).1 hk_eq
        have hjlt : j < imax := lt_of_le_of_ne hjle hjne
        refine Submodule.smul_mem _ (g k) ?_
        rw [← hj]
        exact Submodule.subset_span ⟨⟨j, hjlt⟩, Set.mem_univ _, rfl⟩
    exact (hmemP imax).mp himaxP hinprev

/-- Extending a linearly independent finite family `u : P → W` in a finite-dimensional `ℂ`-space
to an explicit product equivalence `W ≃ₗ[ℂ] (P → ℂ) × (Fin d → ℂ)`. -/
lemma exists_equiv_of_linearIndependent {P W : Type} [Fintype P] [DecidableEq P]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {u : P → W} (hu : LinearIndependent ℂ u) :
    ∃ (d : ℕ) (S : W ≃ₗ[ℂ] (P → ℂ) × (Fin d → ℂ)),
      ∀ p : P, S (u p) = (Pi.single p 1, 0) := by
  let U : Submodule ℂ W := Submodule.span ℂ (Set.range u)
  rcases Submodule.exists_isCompl U with ⟨C, hUC⟩
  let eUC : (U × C) ≃ₗ[ℂ] W := Submodule.prodEquivOfIsCompl U C hUC
  let bU : Module.Basis P ℂ U := Module.Basis.span hu
  let d : ℕ := Module.finrank ℂ C
  let bC : Module.Basis (Fin d) ℂ C := Module.finBasis ℂ C
  let S : W ≃ₗ[ℂ] (P → ℂ) × (Fin d → ℂ) := eUC.symm.trans (bU.equivFun.prodCongr bC.equivFun)
  refine ⟨d, S, fun p => ?_⟩
  have hup : eUC (bU p, 0) = u p := by
    change ((bU p : U) : W) + (0 : W) = u p
    rw [add_zero, Module.Basis.span_apply]
  have hsymm : eUC.symm (u p) = (bU p, 0) := by
    rw [← hup, eUC.symm_apply_apply]
  change (bU.equivFun (eUC.symm (u p)).1, bC.equivFun (eUC.symm (u p)).2) = (Pi.single p 1, 0)
  rw [hsymm]
  simp only [Prod.mk.injEq, map_zero, and_true]
  funext p'
  simp [Module.Basis.equivFun_self, Pi.single_apply, eq_comm]

/-- Dual row elimination by a `q`-triangular linear equivalence: given `φ : W →ₗ[ℂ] (α → ℂ)`,
there exist a pivot subset `P : Finset α`, a `q`-triangular equivalence `T`, and an equivalence
`S : W ≃ₗ[ℂ] (P → ℂ) × (Fin d → ℂ)` diagonalizing `T ∘ₗ φ`. -/
lemma exists_triangular_row_elim {α W : Type} [Fintype α] [DecidableEq α]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (q : α → ℕ) (φ : W →ₗ[ℂ] (α → ℂ)) :
    ∃ (P : Finset α) (d : ℕ) (T : (α → ℂ) ≃ₗ[ℂ] (α → ℂ))
      (S : W ≃ₗ[ℂ] (P → ℂ) × (Fin d → ℂ)),
      IsTriangular q T.toLinearMap ∧
      ∀ (w : W) (k : α),
        T (φ w) k = if h : k ∈ P then (S w).1 ⟨k, h⟩ else 0 := by
  classical
  let M : ℕ := Finset.univ.sup q
  let q' : α → ℕ := fun k => M - q k
  let ψ : (α → ℂ) →ₗ[ℂ] Module.Dual ℂ W :=
    { toFun := fun c =>
        { toFun := fun w => ∑ k : α, c k * φ w k
          map_add' := fun w₁ w₂ => by
            simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun a w => by
            simp only [RingHom.id_apply, map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring }
      map_add' := fun c₁ c₂ => by
        ext1 w; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply,
          add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        ext1 w; simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring }
  rcases exists_triangular_col_elim q' ψ with ⟨P, T', hT'_tri, hT'_zero, hT'_li⟩
  let transMap : ((α → ℂ) →ₗ[ℂ] (α → ℂ)) → ((α → ℂ) →ₗ[ℂ] (α → ℂ)) := fun L =>
    { toFun := fun f k => ∑ j : α, f j * L (Pi.single k 1) j
      map_add' := fun f g => by
        funext k; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun a f => by
        funext k; simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring }
  have htrans_comp : ∀ (L₁ L₂ : (α → ℂ) →ₗ[ℂ] (α → ℂ)),
      transMap (L₂.comp L₁) = (transMap L₁).comp (transMap L₂) := fun L₁ L₂ => by
    apply LinearMap.ext; intro f; funext k
    change ∑ j : α, f j * L₂ (L₁ (Pi.single k 1)) j =
      ∑ i : α, (∑ j : α, f j * L₂ (Pi.single i 1) j) * L₁ (Pi.single k 1) i
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [linearMap_apply_eq_sum L₂, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have htrans_id : transMap LinearMap.id = LinearMap.id := by
    apply LinearMap.ext; intro f; funext k
    change ∑ j : α, f j * (Pi.single k (1 : ℂ) : α → ℂ) j = f k
    have hterm : ∀ j : α, f j * (Pi.single k (1 : ℂ) : α → ℂ) j = if j = k then f k else 0 := fun j => by
      by_cases hjk : j = k
      · subst hjk; simp
      · simp [hjk]
    simp_rw [hterm]; simp
  let T : (α → ℂ) ≃ₗ[ℂ] (α → ℂ) :=
    LinearEquiv.ofLinearMap (transMap T'.toLinearMap) (transMap T'.symm.toLinearMap)
      (by
        rw [← htrans_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
          LinearEquiv.refl_toLinearMap, htrans_id])
      (by
        rw [← htrans_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
          LinearEquiv.refl_toLinearMap, htrans_id])
  have hT_tri : IsTriangular q T.toLinearMap := by
    intro k₁ k₂ hlt
    change ∑ j : α, (Pi.single k₁ (1 : ℂ) : α → ℂ) j * T' (Pi.single k₂ 1) j = 0
    have hterm : ∀ j : α, (Pi.single k₁ (1 : ℂ) : α → ℂ) j * T' (Pi.single k₂ 1) j =
        if j = k₁ then T' (Pi.single k₂ 1) k₁ else 0 := fun j => by
      by_cases hjk : j = k₁
      · subst hjk; simp
      · simp [hjk]
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hle1 : q k₁ ≤ M := Finset.le_sup (f := q) (Finset.mem_univ k₁)
    have hle2 : q k₂ ≤ M := Finset.le_sup (f := q) (Finset.mem_univ k₂)
    exact hT'_tri k₂ k₁ (by simp only [q']; omega)
  have hTphi : ∀ (w : W) (k : α), T (φ w) k = ψ (T' (Pi.single k 1)) w := fun w k => by
    change ∑ j : α, φ w j * T' (Pi.single k 1) j = ∑ j : α, T' (Pi.single k 1) j * φ w j
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  let πP : W →ₗ[ℂ] (P → ℂ) :=
    { toFun := fun w k => T (φ w) k.1
      map_add' := fun w₁ w₂ => by funext k; simp
      map_smul' := fun a w => by funext k; simp }
  have hπP_surj : Function.Surjective πP := by
    rw [← LinearMap.range_eq_top]
    by_contra hne
    rcases Submodule.exists_isCompl (LinearMap.range πP) with ⟨C, hC⟩
    have hCne : C ≠ ⊥ := fun hbot => by
      have htop : LinearMap.range πP = ⊤ := by
        have := hC.sup_eq_top
        rw [hbot, sup_bot_eq] at this
        exact this
      exact hne htop
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hCne with ⟨c₀, hc₀C, hc₀ne⟩
    let projC : (P → ℂ) →ₗ[ℂ] C := C.projectionOnto (LinearMap.range πP) hC.symm
    let bC : Module.Basis (Fin (Module.finrank ℂ C)) ℂ C := Module.finBasis ℂ C
    have hcoord_nz : ∃ i, bC.repr ⟨c₀, hc₀C⟩ i ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : (⟨c₀, hc₀C⟩ : C) = 0 := bC.repr.injective (by ext i; simp [hall i])
      exact hc₀ne (congrArg Subtype.val h0)
    rcases hcoord_nz with ⟨i₀, hi₀⟩
    let η : Module.Dual ℂ (P → ℂ) := (bC.coord i₀).comp projC
    have hη_vanish : ∀ w : W, η (πP w) = 0 := fun w => by
      change bC.coord i₀ (projC (πP w)) = 0
      have h0 : projC (πP w) = 0 :=
        Submodule.projectionOnto_apply_right (p := C) (q := LinearMap.range πP) hC.symm ⟨πP w, ⟨w, rfl⟩⟩
      rw [h0, map_zero]
    have hη_ne : ∃ k : P, η (Pi.single k 1) ≠ 0 := by
      by_contra hall
      push Not at hall
      have hη0 : η c₀ = 0 := by
        have hc : c₀ = ∑ k : P, c₀ k • Pi.single k (1 : ℂ) := by
          funext k; simp [Finset.sum_apply, Pi.single_apply]
        rw [hc, map_sum]
        refine Finset.sum_eq_zero fun k _ => by rw [map_smul, hall k, smul_zero]
      have hηc : η c₀ = bC.repr ⟨c₀, hc₀C⟩ i₀ := by
        change bC.coord i₀ (projC c₀) = bC.repr ⟨c₀, hc₀C⟩ i₀
        have hp : projC c₀ = ⟨c₀, hc₀C⟩ :=
          Submodule.projectionOnto_apply_left (p := C) (q := LinearMap.range πP) hC.symm ⟨c₀, hc₀C⟩
        rw [hp]; rfl
      exact hi₀ (hηc.symm.trans hη0)
    have hsum0 : ∑ k : P, η (Pi.single k 1) • ψ (T' (Pi.single k.1 1)) = 0 := by
      ext1 w
      rw [LinearMap.zero_apply, LinearMap.sum_apply]
      have h1 : η (πP w) = ∑ k : P, η (Pi.single k 1) * T (φ w) k.1 := by
        have hdecomp : πP w = ∑ k : P, T (φ w) k.1 • Pi.single k (1 : ℂ) := by
          funext k; simp [πP, Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hdecomp]
        simp only [map_sum, map_smul, smul_eq_mul]
        refine Finset.sum_congr rfl fun k _ => mul_comm _ _
      have h2 := hη_vanish w
      rw [h1] at h2
      simpa only [LinearMap.smul_apply, smul_eq_mul, hTphi] using h2
    have hall0 := (Fintype.linearIndependent_iff.mp hT'_li) (fun k : P => η (Pi.single k 1)) hsum0
    rcases hη_ne with ⟨k, hk⟩
    exact hk (hall0 k)
  rcases Submodule.exists_isCompl (LinearMap.ker πP) with ⟨R, hKR⟩
  let eKR : (LinearMap.ker πP × R) ≃ₗ[ℂ] W := Submodule.prodEquivOfIsCompl _ _ hKR
  let πR : R →ₗ[ℂ] (P → ℂ) := πP.comp R.subtype
  have hπR_bij : Function.Bijective πR := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro r hr
      have hmem : (r : W) ∈ LinearMap.ker πP ⊓ R := ⟨hr, r.2⟩
      rw [hKR.inf_eq_bot] at hmem
      exact Subtype.ext hmem
    · intro y
      rcases hπP_surj y with ⟨w, hw⟩
      let p := eKR.symm w
      refine ⟨p.2, ?_⟩
      have hw_eq : (p.1 : W) + (p.2 : W) = w := eKR.apply_symm_apply w
      have hker : πP (p.1 : W) = 0 := p.1.2
      change πP (p.2 : W) = y
      rw [← hw, ← hw_eq, map_add, hker, zero_add]
  let eRP : R ≃ₗ[ℂ] (P → ℂ) := LinearEquiv.ofBijective πR hπR_bij
  let d : ℕ := Module.finrank ℂ (LinearMap.ker πP)
  let bK : Module.Basis (Fin d) ℂ (LinearMap.ker πP) := Module.finBasis ℂ (LinearMap.ker πP)
  let S : W ≃ₗ[ℂ] (P → ℂ) × (Fin d → ℂ) :=
    eKR.symm.trans ((LinearEquiv.prodComm ℂ _ _).trans (eRP.prodCongr bK.equivFun))
  refine ⟨P, d, T, S, hT_tri, fun w k => ?_⟩
  by_cases hk : k ∈ P
  · simp only [dif_pos hk]
    let p := eKR.symm w
    have hw_eq : (p.1 : W) + (p.2 : W) = w := eKR.apply_symm_apply w
    have hker : πP (p.1 : W) = 0 := p.1.2
    have hSw : (S w).1 = πP (p.2 : W) := rfl
    rw [hSw]
    have h1 : πP w = πP (p.2 : W) := by
      conv_lhs => rw [← hw_eq]
      rw [map_add, hker, zero_add]
    exact congrFun h1 ⟨k, hk⟩
  · simp only [dif_neg hk, hTphi]
    rw [hT'_zero k hk]
    rfl

/-! ### Main induction: every finite-dimensional `PathRep dir` is isomorphic to an `IntervalSumRep` -/

/-- Canonical equivalence on `Fin (n + d)` splitting into `Fin n` and `Fin d`. -/
def finAddEquiv (n d : ℕ) : Fin n ⊕ Fin d ≃ Fin (n + d) := finSumFinEquiv

/-- Main structure theorem: every finite-dimensional `ℂ`-representation of any oriented path
quiver `A_{m + 1}` decomposes into a finite direct sum of interval representations. -/
theorem exists_iso_intervalSum :
    ∀ {m : ℕ} (dir : Fin m → Bool) (X : PathRep dir),
      ∃ (n : ℕ) (lo hi : Fin n → Fin (m + 1)),
        (∀ k, lo k ≤ hi k) ∧ Nonempty (PathIso X (IntervalSumRep dir lo hi))
  | 0, dir, X => by
    let n : ℕ := Module.finrank ℂ (X.V 0)
    let b : Module.Basis (Fin n) ℂ (X.V 0) := Module.finBasis ℂ (X.V 0)
    let lo : Fin n → Fin 1 := fun _ => 0
    let hi : Fin n → Fin 1 := fun _ => 0
    let e0 : X.V 0 ≃ₗ[ℂ] (IntervalSumRep dir lo hi).V 0 :=
      b.equivFun.trans
        { toFun := fun f k => f k.1
          invFun := fun g k => g ⟨k, ⟨le_rfl, le_rfl⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
    refine ⟨n, lo, hi, fun _ => le_rfl, ⟨⟨fun i => ?_, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩⟩
    have hi0 : i = 0 := Fin.ext (by omega)
    exact hi0.symm ▸ e0
  | m + 1, dir, X => by
    classical
    let dir' : Fin m → Bool := fun j => dir j.castSucc
    let X' : PathRep dir' :=
      { V := fun i => X.V i.castSucc
        instAdd := fun i => X.instAdd i.castSucc
        instMod := fun i => X.instMod i.castSucc
        instFD := fun i => X.instFD i.castSucc
        fwd := fun j => X.fwd j.castSucc
        bwd := fun j => X.bwd j.castSucc }
    rcases exists_iso_intervalSum dir' X' with ⟨n, lo, hi, hlo, ⟨e⟩⟩
    let active := { k : Fin n // hi k = Fin.last m }
    let eLast : (IntervalSumRep dir' lo hi).V (Fin.last m) ≃ₗ[ℂ] (active → ℂ) :=
      lastVertexEquiv dir' lo hi hlo
    let q : active → ℕ := fun k => posDir dir' (lo k.1)
    -- Helper to package the extended interval system from `(P, d, T_aut, S_last)`
    have buildExt :
        ∀ (P : Finset active) (d : ℕ)
          (ePrev : PathIso X' (IntervalSumRep dir' lo hi))
          (S : X.V (Fin.last (m + 1)) ≃ₗ[ℂ] (P → ℂ) × (Fin d → ℂ)),
          (dir (Fin.last m) = true →
            ∀ x : X.V (Fin.last m).castSucc,
              (∀ p : P, (S (X.fwd (Fin.last m) x)).1 p =
                eLast (ePrev.e (Fin.last m) x) p.1) ∧
              (S (X.fwd (Fin.last m) x)).2 = 0) →
          (dir (Fin.last m) = false →
            ∀ w : X.V (Fin.last (m + 1)),
              ∀ k : active,
                eLast (ePrev.e (Fin.last m) (X.bwd (Fin.last m) w)) k =
                  if hk : k ∈ P then (S w).1 ⟨k, hk⟩ else 0) →
          ∃ (n' : ℕ) (lo' hi' : Fin n' → Fin (m + 2)),
            (∀ k, lo' k ≤ hi' k) ∧ Nonempty (PathIso X (IntervalSumRep dir lo' hi')) := by
      intro P d ePrev S hfwd_ok hbwd_ok
      let lo' : Fin (n + d) → Fin (m + 2) := fun idx =>
        if h : idx.val < n then (lo ⟨idx.val, h⟩).castSucc else Fin.last (m + 1)
      let hi' : Fin (n + d) → Fin (m + 2) := fun idx =>
        if h : idx.val < n then
          if hact : hi ⟨idx.val, h⟩ = Fin.last m then
            if ⟨⟨idx.val, h⟩, hact⟩ ∈ P then Fin.last (m + 1) else (hi ⟨idx.val, h⟩).castSucc
          else (hi ⟨idx.val, h⟩).castSucc
        else Fin.last (m + 1)
      have hlo' : ∀ idx, lo' idx ≤ hi' idx := fun idx => by
        simp only [lo', hi']
        by_cases h : idx.val < n
        · simp only [dif_pos h]
          split_ifs
          · exact Fin.le_last _
          · exact Fin.castSucc_le_castSucc_iff.mpr (hlo ⟨idx.val, h⟩)
          · exact Fin.castSucc_le_castSucc_iff.mpr (hlo ⟨idx.val, h⟩)
        · simp only [dif_neg h]; exact le_rfl
      have hidx_lt : ∀ (i : Fin (m + 1)) (idx : Fin (n + d)),
          lo' idx ≤ i.castSucc → idx.val < n := fun i idx hle => by
        by_contra h
        simp only [lo', dif_neg h] at hle
        exact not_le_of_gt (Fin.castSucc_lt_last i) hle
      -- Equivalence on vertices `i.castSucc` (`i : Fin (m + 1)`)
      let eCast : ∀ i : Fin (m + 1),
          (IntervalSumRep dir' lo hi).V i ≃ₗ[ℂ] (IntervalSumRep dir lo' hi').V i.castSucc := fun i =>
        { toFun := fun f x =>
            have hlt : x.1.val < n := hidx_lt i x.1 x.2.1
            have hlo_k : lo ⟨x.1.val, hlt⟩ ≤ i := by
              have h1 := x.2.1
              simp only [lo', dif_pos hlt] at h1
              exact Fin.castSucc_le_castSucc_iff.mp h1
            have hhi_k : i ≤ hi ⟨x.1.val, hlt⟩ := by
              have h2 := x.2.2
              simp only [hi', dif_pos hlt] at h2
              by_cases hact : hi ⟨x.1.val, hlt⟩ = Fin.last m
              · rw [hact]; exact Fin.le_last i
              · simp only [dif_neg hact] at h2
                exact Fin.castSucc_le_castSucc_iff.mp h2
            f ⟨⟨x.1.val, hlt⟩, hlo_k, hhi_k⟩
          invFun := fun g x =>
            g ⟨⟨x.1.val, by omega⟩, by
              have hlt : (⟨x.1.val, by omega⟩ : Fin (n + d)).val < n := x.1.2
              simp only [lo', hi', dif_pos hlt]
              refine ⟨Fin.castSucc_le_castSucc_iff.mpr x.2.1, ?_⟩
              split_ifs
              · exact Fin.le_last _
              · exact Fin.castSucc_le_castSucc_iff.mpr x.2.2
              · exact Fin.castSucc_le_castSucc_iff.mpr x.2.2⟩
          left_inv := fun f => by funext x; rfl
          right_inv := fun g => by funext x; rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      -- Equivalence on last vertex `Fin.last (m + 1)`
      have htop_P : ∀ (idx : Fin (n + d)) (h : idx.val < n),
          Fin.last (m + 1) ≤ hi' idx →
          ∃ hact : hi ⟨idx.val, h⟩ = Fin.last m, ⟨⟨idx.val, h⟩, hact⟩ ∈ P := fun idx h h2 => by
        simp only [hi', dif_pos h] at h2
        by_cases hact : hi ⟨idx.val, h⟩ = Fin.last m
        · simp only [dif_pos hact] at h2
          by_cases hm : ⟨⟨idx.val, h⟩, hact⟩ ∈ P
          · exact ⟨hact, hm⟩
          · simp only [if_neg hm] at h2
            exact False.elim (not_le_of_gt (Fin.castSucc_lt_last _) h2)
        · simp only [dif_neg hact] at h2
          exact False.elim (not_le_of_gt (Fin.castSucc_lt_last _) h2)
      let eTop : ((P → ℂ) × (Fin d → ℂ)) ≃ₗ[ℂ]
          (IntervalSumRep dir lo' hi').V (Fin.last (m + 1)) :=
        { toFun := fun pr x =>
            if h : x.1.val < n then
              let hP := htop_P x.1 h x.2.2
              pr.1 ⟨⟨⟨x.1.val, h⟩, hP.1⟩, hP.2⟩
            else pr.2 ⟨x.1.val - n, by omega⟩
          invFun := fun g =>
            (fun p => g ⟨⟨p.1.1.val, by omega⟩, by
                have hlt : (⟨p.1.1.val, by omega⟩ : Fin (n + d)).val < n := p.1.1.2
                simp only [lo', hi', dif_pos hlt, dif_pos p.1.2]
                exact ⟨Fin.le_last _, by rw [if_pos p.2]⟩⟩,
             fun r => g ⟨⟨n + r.val, by omega⟩, by
                have hge : ¬ (⟨n + r.val, by omega⟩ : Fin (n + d)).val < n := by dsimp; omega
                simp only [lo', hi', dif_neg hge]
                exact ⟨le_rfl, le_rfl⟩⟩)
          left_inv := fun pr => by
            ext1
            · funext p
              change (if h : p.1.1.val < n then _ else _) = pr.1 p
              rw [dif_pos p.1.1.2]
            · funext r
              change (if h : n + r.val < n then _ else _) = pr.2 r
              rw [dif_neg (by omega)]
              exact congrArg pr.2 (Fin.ext (by change n + r.val - n = r.val; omega))
          right_inv := fun g => by
            funext ⟨idx, hidx⟩
            change (if h : idx.val < n then _ else _) = g ⟨idx, hidx⟩
            by_cases h : idx.val < n
            · rw [dif_pos h]
            · rw [dif_neg h]
              exact congrArg g (Subtype.ext (Fin.ext (by change n + (idx.val - n) = idx.val; omega)))
          map_add' := fun pr₁ pr₂ => by
            funext x
            change (if h : x.1.val < n then (pr₁ + pr₂).1 _ else (pr₁ + pr₂).2 _) =
              (if h : x.1.val < n then pr₁.1 _ else pr₁.2 _) +
              (if h : x.1.val < n then pr₂.1 _ else pr₂.2 _)
            by_cases h : x.1.val < n
            · simp only [dif_pos h]; rfl
            · simp only [dif_neg h]; rfl
          map_smul' := fun c pr => by
            funext x
            change (if h : x.1.val < n then (c • pr).1 _ else (c • pr).2 _) =
              c * (if h : x.1.val < n then pr.1 _ else pr.2 _)
            by_cases h : x.1.val < n
            · simp only [dif_pos h]; rfl
            · simp only [dif_neg h]; rfl }
      let eAll : ∀ i : Fin (m + 2), X.V i ≃ₗ[ℂ] (IntervalSumRep dir lo' hi').V i := fun i =>
        Fin.lastCases (S.trans eTop) (fun j => (ePrev.e j).trans (eCast j)) i
      have heCast_val : ∀ (j : Fin (m + 1)), eAll j.castSucc = (ePrev.e j).trans (eCast j) :=
        fun j => Fin.lastCases_castSucc j
      have heLast_val : eAll (Fin.last (m + 1)) = S.trans eTop := Fin.lastCases_last
      refine ⟨n + d, lo', hi', hlo', ⟨⟨eAll, ?_, ?_⟩⟩⟩
      · intro j hj x
        refine Fin.lastCases ?_ ?_ j hj x
        · intro hlast x
          change eAll (Fin.last (m + 1)) (X.fwd (Fin.last m) x) =
            (IntervalSumRep dir lo' hi').fwd (Fin.last m) (eAll (Fin.last m).castSucc x)
          rw [heLast_val, heCast_val (Fin.last m)]
          funext ⟨idx, hidx⟩
          change (if h : idx.val < n then _ else _) =
            if hprev : lo' idx ≤ (Fin.last m).castSucc ∧ (Fin.last m).castSucc ≤ hi' idx then
              eCast (Fin.last m) (ePrev.e (Fin.last m) x) ⟨idx, hprev⟩ else 0
          by_cases h : idx.val < n
          · have hP := htop_P idx h hidx.2
            have hprev : lo' idx ≤ (Fin.last m).castSucc ∧ (Fin.last m).castSucc ≤ hi' idx := by
              simp only [lo', hi', dif_pos h, dif_pos hP.1, if_pos hP.2]
              exact ⟨Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last _), Fin.le_last _⟩
            rw [dif_pos h, dif_pos hprev]
            exact (hfwd_ok hlast x).1 ⟨⟨⟨idx.val, h⟩, hP.1⟩, hP.2⟩
          · have hnp : ¬ (lo' idx ≤ (Fin.last m).castSucc ∧ (Fin.last m).castSucc ≤ hi' idx) :=
              fun hp => h (hidx_lt (Fin.last m) idx hp.1)
            rw [dif_neg h, dif_neg hnp]
            exact congrFun (hfwd_ok hlast x).2 ⟨idx.val - n, by omega⟩
        · intro j hj x
          change eAll j.succ.castSucc (X.fwd j.castSucc x) =
            (IntervalSumRep dir lo' hi').fwd j.castSucc (eAll j.castSucc.castSucc x)
          rw [heCast_val j.succ, heCast_val j.castSucc]
          change eCast j.succ (ePrev.e j.succ (X'.fwd j x)) = _
          rw [ePrev.comm_fwd j hj x]
          funext ⟨idx, hidx⟩
          have hlt : idx.val < n := hidx_lt j.succ idx hidx.1
          change (if h : lo ⟨idx.val, hlt⟩ ≤ j.castSucc ∧ j.castSucc ≤ hi ⟨idx.val, hlt⟩ then
              ePrev.e j.castSucc x ⟨⟨idx.val, hlt⟩, h⟩ else 0) =
            if hprev : lo' idx ≤ j.castSucc.castSucc ∧ j.castSucc.castSucc ≤ hi' idx then
              eCast j.castSucc (ePrev.e j.castSucc x) ⟨idx, hprev⟩ else 0
          have hiff : (lo' idx ≤ j.castSucc.castSucc ∧ j.castSucc.castSucc ≤ hi' idx) ↔
              (lo ⟨idx.val, hlt⟩ ≤ j.castSucc ∧ j.castSucc ≤ hi ⟨idx.val, hlt⟩) := by
            simp only [lo', hi', dif_pos hlt, Fin.castSucc_le_castSucc_iff]
            constructor
            · rintro ⟨h1, h2⟩
              refine ⟨h1, ?_⟩
              by_cases hact : hi ⟨idx.val, hlt⟩ = Fin.last m
              · rw [hact]; exact Fin.le_last _
              · simp only [dif_neg hact, Fin.castSucc_le_castSucc_iff] at h2; exact h2
            · rintro ⟨h1, h2⟩
              refine ⟨h1, ?_⟩
              split_ifs
              · exact Fin.le_last _
              · exact Fin.castSucc_le_castSucc_iff.mpr h2
              · exact Fin.castSucc_le_castSucc_iff.mpr h2
          by_cases h : lo ⟨idx.val, hlt⟩ ≤ j.castSucc ∧ j.castSucc ≤ hi ⟨idx.val, hlt⟩
          · rw [dif_pos h, dif_pos (hiff.mpr h)]; rfl
          · rw [dif_neg h, dif_neg (fun hp => h (hiff.mp hp))]
      · intro j hj w
        refine Fin.lastCases ?_ ?_ j hj w
        · intro hlast w
          change eAll (Fin.last m).castSucc (X.bwd (Fin.last m) w) =
            (IntervalSumRep dir lo' hi').bwd (Fin.last m) (eAll (Fin.last (m + 1)) w)
          rw [heCast_val (Fin.last m), heLast_val]
          funext ⟨idx, hidx⟩
          have hlt : idx.val < n := hidx_lt (Fin.last m) idx hidx.1
          have hact : hi ⟨idx.val, hlt⟩ = Fin.last m := by
            have h2 := hidx.2
            simp only [hi', dif_pos hlt] at h2
            by_cases ha : hi ⟨idx.val, hlt⟩ = Fin.last m
            · exact ha
            · simp only [dif_neg ha, Fin.castSucc_le_castSucc_iff] at h2
              exact le_antisymm (Fin.le_last _) h2
          change eLast (ePrev.e (Fin.last m) (X.bwd (Fin.last m) w)) ⟨⟨idx.val, hlt⟩, hact⟩ =
            if hnext : lo' idx ≤ Fin.last (m + 1) ∧ Fin.last (m + 1) ≤ hi' idx then
              eTop (S w) ⟨idx, hnext⟩ else 0
          rw [hbwd_ok hlast w ⟨⟨idx.val, hlt⟩, hact⟩]
          by_cases hm : ⟨⟨idx.val, hlt⟩, hact⟩ ∈ P
          · have hnext : lo' idx ≤ Fin.last (m + 1) ∧ Fin.last (m + 1) ≤ hi' idx := by
              simp only [lo', hi', dif_pos hlt, dif_pos hact, if_pos hm]
              exact ⟨Fin.le_last _, le_rfl⟩
            rw [dif_pos hm, dif_pos hnext]
            change (S w).1 ⟨⟨⟨idx.val, hlt⟩, hact⟩, hm⟩ = if h : idx.val < n then _ else _
            rw [dif_pos hlt]
          · have hnext : ¬ (lo' idx ≤ Fin.last (m + 1) ∧ Fin.last (m + 1) ≤ hi' idx) := by
              intro hn
              have h2 := hn.2
              simp only [hi', dif_pos hlt, dif_pos hact, if_neg hm] at h2
              exact not_le_of_gt (Fin.castSucc_lt_last _) h2
            rw [dif_neg hm, dif_neg hnext]
        · intro j hj w
          change eAll j.castSucc.castSucc (X.bwd j.castSucc w) =
            (IntervalSumRep dir lo' hi').bwd j.castSucc (eAll j.succ.castSucc w)
          rw [heCast_val j.castSucc, heCast_val j.succ]
          change eCast j.castSucc (ePrev.e j.castSucc (X'.bwd j w)) = _
          rw [ePrev.comm_bwd j hj w]
          funext ⟨idx, hidx⟩
          have hlt : idx.val < n := hidx_lt j.castSucc idx hidx.1
          change (if h : lo ⟨idx.val, hlt⟩ ≤ j.succ ∧ j.succ ≤ hi ⟨idx.val, hlt⟩ then
              ePrev.e j.succ w ⟨⟨idx.val, hlt⟩, h⟩ else 0) =
            if hnext : lo' idx ≤ j.succ.castSucc ∧ j.succ.castSucc ≤ hi' idx then
              eCast j.succ (ePrev.e j.succ w) ⟨idx, hnext⟩ else 0
          have hiff : (lo' idx ≤ j.succ.castSucc ∧ j.succ.castSucc ≤ hi' idx) ↔
              (lo ⟨idx.val, hlt⟩ ≤ j.succ ∧ j.succ ≤ hi ⟨idx.val, hlt⟩) := by
            simp only [lo', hi', dif_pos hlt, Fin.castSucc_le_castSucc_iff]
            constructor
            · rintro ⟨h1, h2⟩
              refine ⟨h1, ?_⟩
              by_cases hact : hi ⟨idx.val, hlt⟩ = Fin.last m
              · rw [hact]; exact Fin.le_last _
              · simp only [dif_neg hact, Fin.castSucc_le_castSucc_iff] at h2; exact h2
            · rintro ⟨h1, h2⟩
              refine ⟨h1, ?_⟩
              split_ifs
              · exact Fin.le_last _
              · exact Fin.castSucc_le_castSucc_iff.mpr h2
              · exact Fin.castSucc_le_castSucc_iff.mpr h2
          by_cases h : lo ⟨idx.val, hlt⟩ ≤ j.succ ∧ j.succ ≤ hi ⟨idx.val, hlt⟩
          · rw [dif_pos h, dif_pos (hiff.mpr h)]; rfl
          · rw [dif_neg h, dif_neg (fun hn => h (hiff.mp hn))]
    -- Split on the direction of the final edge `dir (Fin.last m)`
    cases hlast : dir (Fin.last m)
    · -- Case `false` (backward arrow `m + 1 → m`)
      let φ : X.V (Fin.last (m + 1)) →ₗ[ℂ] (active → ℂ) :=
        eLast.toLinearMap.comp ((e.e (Fin.last m)).toLinearMap.comp (X.bwd (Fin.last m)))
      rcases exists_triangular_row_elim q φ with ⟨P, d, T, S, hT_tri, hT_diag⟩
      let ePrev : PathIso X' (IntervalSumRep dir' lo hi) := e.trans (liftIso dir' lo hi T hT_tri)
      refine buildExt P d ePrev S (fun ht => by rw [hlast] at ht; cases ht) ?_
      intro _ w k
      have h1 : eLast (ePrev.e (Fin.last m) (X.bwd (Fin.last m) w)) = T (φ w) := by
        change eLast ((liftIso dir' lo hi T hT_tri).e (Fin.last m)
          (e.e (Fin.last m) (X.bwd (Fin.last m) w))) = T (φ w)
        exact liftIso_last dir' lo hi hlo T hT_tri _
      rw [h1]
      exact hT_diag w k
    · -- Case `true` (forward arrow `m → m + 1`)
      let φ : (active → ℂ) →ₗ[ℂ] X.V (Fin.last (m + 1)) :=
        (X.fwd (Fin.last m)).comp ((e.e (Fin.last m)).symm.toLinearMap.comp eLast.symm.toLinearMap)
      rcases exists_triangular_col_elim q φ with ⟨P, T, hT_tri, hT_zero, hT_li⟩
      rcases exists_equiv_of_linearIndependent hT_li with ⟨d, S, hS⟩
      let ePrev : PathIso X' (IntervalSumRep dir' lo hi) :=
        e.trans (liftIso dir' lo hi T.symm (isTriangular_symm T hT_tri))
      refine buildExt P d ePrev S ?_ (fun hf => by rw [hlast] at hf; cases hf)
      intro _ x
      let y : active → ℂ := eLast (ePrev.e (Fin.last m) x)
      have hy : y = T.symm (eLast (e.e (Fin.last m) x)) := by
        change eLast ((liftIso dir' lo hi T.symm (isTriangular_symm T hT_tri)).e (Fin.last m)
          (e.e (Fin.last m) x)) = _
        exact liftIso_last dir' lo hi hlo T.symm (isTriangular_symm T hT_tri) _
      have hfwd_eq : X.fwd (Fin.last m) x = φ (T y) := by
        rw [hy, T.apply_symm_apply]
        change X.fwd (Fin.last m) x =
          X.fwd (Fin.last m) ((e.e (Fin.last m)).symm (eLast.symm (eLast (e.e (Fin.last m) x))))
        rw [eLast.symm_apply_apply, (e.e (Fin.last m)).symm_apply_apply]
      have hy_decomp : y = ∑ k : active, y k • Pi.single k (1 : ℂ) := by
        funext k
        rw [Finset.sum_apply, Finset.sum_eq_single k]
        · simp
        · intro k' _ hk'
          simp [Pi.single_eq_of_ne (Ne.symm hk')]
        · intro hk; exact False.elim (hk (Finset.mem_univ k))
      have hS_calc : S (X.fwd (Fin.last m) x) =
          (fun p : P => y p.1, (0 : Fin d → ℂ)) := by
        rw [hfwd_eq]
        conv_lhs => rw [hy_decomp]
        simp only [map_sum, map_smul]
        have hterm : ∀ k : active, y k • S (φ (T (Pi.single k 1))) =
            if hk : k ∈ P then (y k • Pi.single (⟨k, hk⟩ : P) 1, 0) else 0 := fun k => by
          by_cases hk : k ∈ P
          · simp only [dif_pos hk]
            rw [hS ⟨k, hk⟩]; simp
          · simp only [dif_neg hk, hT_zero k hk, map_zero, smul_zero]
        simp_rw [hterm]
        ext1
        · funext p
          change (∑ k : active, (if hk : k ∈ P then (y k • Pi.single (⟨k, hk⟩ : P) 1, (0 : Fin d → ℂ)) else 0)).1 p = y p.1
          rw [Prod.fst_sum, Finset.sum_apply]
          have ht2 : ∀ k : active,
              (if hk : k ∈ P then (y k • Pi.single (⟨k, hk⟩ : P) (1 : ℂ), (0 : Fin d → ℂ)) else 0).1 p =
              if k = p.1 then y p.1 else 0 := fun k => by
            by_cases heq : k = p.1
            · subst heq; simp [p.2]
            · by_cases hk : k ∈ P
              · have hne : p ≠ ⟨k, hk⟩ := fun h => heq (congrArg Subtype.val h).symm
                simp [hk, heq, hne]
              · simp [hk, heq]
          simp_rw [ht2]
          rw [Finset.sum_eq_single p.1]
          · simp
          · intro k _ hk; simp [hk]
          · intro hp; exact False.elim (hp (Finset.mem_univ p.1))
        · funext r
          change (∑ k : active, (if hk : k ∈ P then (y k • Pi.single (⟨k, hk⟩ : P) 1, (0 : Fin d → ℂ)) else 0)).2 r = 0
          rw [Prod.snd_sum, Finset.sum_apply]
          refine Finset.sum_eq_zero fun k _ => by split_ifs <;> simp
      refine ⟨fun p => ?_, ?_⟩
      · exact congrFun (congrArg Prod.fst hS_calc) p
      · exact congrArg Prod.snd hS_calc

end MO336977

/-!
# Representation-finiteness of `Alg N` and disproof of `mo-336977`

Via the separated quiver equivalence `ofAlgMod` / `ToAlgMod` to the alternating Dynkin path
`A_{2N + 2}` and `exists_iso_intervalSum`, every finitely generated indecomposable `Alg N`-module
is isomorphic to one of at most `(2N + 2)^2` interval modules, establishing `RepFinite (Alg N)`.
Combining this with `modN_indecomposable` and `not_span_jacobson_fin_N` refutes the uniform bound.
-/

namespace MO336977

open OMA.S_mo_336977

/-! ### Alternating path `altDir N` and functor `ToAlgMod` -/

/-- Alternating orientation on the path quiver `A_{2N + 2}`: even edges go forward (`i⁺ → i⁻`),
odd edges go backward (`(i + 1)⁺ → i⁻`). -/
def altDir (N : ℕ) : Fin (2 * N + 1) → Bool := fun j => decide (j.val % 2 = 0)

def vTop {N : ℕ} (i : Fin (N + 1)) : Fin (2 * N + 2) := ⟨2 * i.val, by omega⟩
def vBot {N : ℕ} (i : Fin (N + 1)) : Fin (2 * N + 2) := ⟨2 * i.val + 1, by omega⟩
def eLoop {N : ℕ} (i : Fin (N + 1)) : Fin (2 * N + 1) := ⟨2 * i.val, by omega⟩
def eStep {N : ℕ} (j : Fin N) : Fin (2 * N + 1) := ⟨2 * j.val + 1, by omega⟩

lemma altDir_eLoop {N : ℕ} (i : Fin (N + 1)) : altDir N (eLoop i) = true := by
  simp [altDir, eLoop]

lemma altDir_eStep {N : ℕ} (j : Fin N) : altDir N (eStep j) = false := by
  simp [altDir, eStep]

def pathFwd {N : ℕ} (X : PathRep (altDir N)) (i : Fin (N + 1)) :
    X.V (vTop i) →ₗ[ℂ] X.V (vBot i) :=
  X.fwd (eLoop i)

def pathBwdAt {N : ℕ} (X : PathRep (altDir N)) (i : Fin (N + 1)) (h : i.val < N) :
    X.V (vTop ⟨i.val + 1, Nat.succ_lt_succ h⟩) →ₗ[ℂ] X.V (vBot i) :=
  X.bwd (eStep ⟨i.val, h⟩)

lemma eLoop_castSucc {N : ℕ} (i : Fin (N + 1)) : (eLoop i).castSucc = vTop i := rfl
lemma eLoop_succ {N : ℕ} (i : Fin (N + 1)) : (eLoop i).succ = vBot i := rfl
lemma eStep_castSucc {N : ℕ} (j : Fin N) : (eStep j).castSucc = vBot j.castSucc := rfl
lemma eStep_succ {N : ℕ} (j : Fin N) : (eStep j).succ = vTop j.succ := rfl

/-- The `Alg N`-module associated to a representation `X` of the separated quiver `altDir N`. -/
structure ToAlgMod {N : ℕ} (X : PathRep (altDir N)) where
  top : ∀ i : Fin (N + 1), X.V (vTop i)
  bot : ∀ i : Fin (N + 1), X.V (vBot i)

lemma ToAlgMod.ext {N : ℕ} {X : PathRep (altDir N)} {x y : ToAlgMod X}
    (ht : x.top = y.top) (hb : x.bot = y.bot) : x = y := by
  cases x; cases y; congr

instance instZeroToAlgMod {N : ℕ} (X : PathRep (altDir N)) : Zero (ToAlgMod X) :=
  ⟨⟨fun _ => 0, fun _ => 0⟩⟩

instance instAddToAlgMod {N : ℕ} (X : PathRep (altDir N)) : Add (ToAlgMod X) :=
  ⟨fun x y => ⟨fun i => x.top i + y.top i, fun i => x.bot i + y.bot i⟩⟩

instance instNegToAlgMod {N : ℕ} (X : PathRep (altDir N)) : Neg (ToAlgMod X) :=
  ⟨fun x => ⟨fun i => -x.top i, fun i => -x.bot i⟩⟩

instance instSubToAlgMod {N : ℕ} (X : PathRep (altDir N)) : Sub (ToAlgMod X) :=
  ⟨fun x y => ⟨fun i => x.top i - y.top i, fun i => x.bot i - y.bot i⟩⟩

instance instAddCommGroupToAlgMod {N : ℕ} (X : PathRep (altDir N)) :
    AddCommGroup (ToAlgMod X) where
  add_assoc _ _ _ := ToAlgMod.ext (funext fun _ => add_assoc _ _ _) (funext fun _ => add_assoc _ _ _)
  zero_add _ := ToAlgMod.ext (funext fun _ => zero_add _) (funext fun _ => zero_add _)
  add_zero _ := ToAlgMod.ext (funext fun _ => add_zero _) (funext fun _ => add_zero _)
  add_comm _ _ := ToAlgMod.ext (funext fun _ => add_comm _ _) (funext fun _ => add_comm _ _)
  neg_add_cancel _ := ToAlgMod.ext (funext fun _ => neg_add_cancel _) (funext fun _ => neg_add_cancel _)
  sub_eq_add_neg _ _ := ToAlgMod.ext (funext fun _ => sub_eq_add_neg _ _) (funext fun _ => sub_eq_add_neg _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec

instance instSMulAlgToAlgMod {N : ℕ} (X : PathRep (altDir N)) :
    SMul (Alg N) (ToAlgMod X) where
  smul a m :=
    ⟨fun i => a.diag i • m.top i,
     fun i => a.diag i • m.bot i + a.loop i • pathFwd X i (m.top i) +
       if h : i.val < N then
         a.step ⟨i.val, h⟩ • pathBwdAt X i h (m.top ⟨i.val + 1, Nat.succ_lt_succ h⟩)
       else 0⟩

instance instModuleAlgToAlgMod {N : ℕ} (X : PathRep (altDir N)) :
    Module (Alg N) (ToAlgMod X) where
  one_smul m := by
    apply ToAlgMod.ext <;> funext i
    · change (1 : ℂ) • m.top i = m.top i; simp
    · change (1 : ℂ) • m.bot i + (0 : ℂ) • pathFwd X i (m.top i) +
        (if h : i.val < N then (0 : ℂ) • pathBwdAt X i h (m.top ⟨i.val + 1, Nat.succ_lt_succ h⟩) else 0) =
        m.bot i
      split_ifs <;> simp
  mul_smul a b m := by
    apply ToAlgMod.ext <;> funext i
    · change (a.diag i * b.diag i) • m.top i = a.diag i • (b.diag i • m.top i)
      exact mul_smul _ _ _
    · change (a.diag i * b.diag i) • m.bot i +
          (a.diag i * b.loop i + a.loop i * b.diag i) • pathFwd X i (m.top i) +
          (if h : i.val < N then
            (a.diag i * b.step ⟨i.val, h⟩ + a.step ⟨i.val, h⟩ * b.diag ⟨i.val + 1, Nat.succ_lt_succ h⟩) •
              pathBwdAt X i h (m.top ⟨i.val + 1, Nat.succ_lt_succ h⟩)
          else 0) =
        a.diag i • (b.diag i • m.bot i + b.loop i • pathFwd X i (m.top i) +
          (if h : i.val < N then
            b.step ⟨i.val, h⟩ • pathBwdAt X i h (m.top ⟨i.val + 1, Nat.succ_lt_succ h⟩)
          else 0)) +
        a.loop i • pathFwd X i (b.diag i • m.top i) +
        (if h : i.val < N then
          a.step ⟨i.val, h⟩ • pathBwdAt X i h (b.diag ⟨i.val + 1, Nat.succ_lt_succ h⟩ • m.top ⟨i.val + 1, Nat.succ_lt_succ h⟩)
        else 0)
      by_cases h : i.val < N
      · simp only [dif_pos h, map_smul, smul_add, add_smul, mul_smul]
        abel
      · simp only [dif_neg h, map_smul, smul_add, add_smul, mul_smul, add_zero]
        abel
  smul_zero a := by
    apply ToAlgMod.ext <;> funext i
    · change a.diag i • (0 : X.V (vTop i)) = 0; simp
    · change a.diag i • (0 : X.V (vBot i)) + a.loop i • pathFwd X i 0 +
        (if h : i.val < N then a.step ⟨i.val, h⟩ • pathBwdAt X i h 0 else 0) = 0
      split_ifs <;> simp
  smul_add a m₁ m₂ := by
    apply ToAlgMod.ext <;> funext i
    · change a.diag i • (m₁.top i + m₂.top i) = a.diag i • m₁.top i + a.diag i • m₂.top i
      exact smul_add _ _ _
    · change a.diag i • (m₁.bot i + m₂.bot i) + a.loop i • pathFwd X i (m₁.top i + m₂.top i) +
        (if h : i.val < N then
          a.step ⟨i.val, h⟩ • pathBwdAt X i h (m₁.top ⟨i.val + 1, Nat.succ_lt_succ h⟩ + m₂.top ⟨i.val + 1, Nat.succ_lt_succ h⟩)
        else 0) =
        (a.diag i • m₁.bot i + a.loop i • pathFwd X i (m₁.top i) +
          if h : i.val < N then a.step ⟨i.val, h⟩ • pathBwdAt X i h (m₁.top ⟨i.val + 1, Nat.succ_lt_succ h⟩) else 0) +
        (a.diag i • m₂.bot i + a.loop i • pathFwd X i (m₂.top i) +
          if h : i.val < N then a.step ⟨i.val, h⟩ • pathBwdAt X i h (m₂.top ⟨i.val + 1, Nat.succ_lt_succ h⟩) else 0)
      by_cases h : i.val < N
      · simp only [dif_pos h, map_add, smul_add]; abel
      · simp only [dif_neg h, map_add, smul_add, add_zero]; abel
  add_smul a b m := by
    apply ToAlgMod.ext <;> funext i
    · change (a.diag i + b.diag i) • m.top i = a.diag i • m.top i + b.diag i • m.top i
      exact add_smul _ _ _
    · change (a.diag i + b.diag i) • m.bot i + (a.loop i + b.loop i) • pathFwd X i (m.top i) +
        (if h : i.val < N then
          (a.step ⟨i.val, h⟩ + b.step ⟨i.val, h⟩) • pathBwdAt X i h (m.top ⟨i.val + 1, Nat.succ_lt_succ h⟩)
        else 0) =
        (a.diag i • m.bot i + a.loop i • pathFwd X i (m.top i) +
          if h : i.val < N then a.step ⟨i.val, h⟩ • pathBwdAt X i h (m.top ⟨i.val + 1, Nat.succ_lt_succ h⟩) else 0) +
        (b.diag i • m.bot i + b.loop i • pathFwd X i (m.top i) +
          if h : i.val < N then b.step ⟨i.val, h⟩ • pathBwdAt X i h (m.top ⟨i.val + 1, Nat.succ_lt_succ h⟩) else 0)
      by_cases h : i.val < N
      · simp only [dif_pos h, add_smul]; abel
      · simp only [dif_neg h, add_smul, add_zero]; abel
  zero_smul m := by
    apply ToAlgMod.ext <;> funext i
    · change (0 : ℂ) • m.top i = 0; simp
    · change (0 : ℂ) • m.bot i + (0 : ℂ) • pathFwd X i (m.top i) +
        (if h : i.val < N then (0 : ℂ) • pathBwdAt X i h (m.top ⟨i.val + 1, Nat.succ_lt_succ h⟩) else 0) = 0
      split_ifs <;> simp

/-- Functoriality of `ToAlgMod`: a `PathIso` induces an `Alg N`-linear equivalence. -/
def toAlgModEquiv {N : ℕ} {X Y : PathRep (altDir N)} (iso : PathIso X Y) :
    ToAlgMod X ≃ₗ[Alg N] ToAlgMod Y where
  toFun m := ⟨fun i => iso.e (vTop i) (m.top i), fun i => iso.e (vBot i) (m.bot i)⟩
  invFun m := ⟨fun i => (iso.e (vTop i)).symm (m.top i), fun i => (iso.e (vBot i)).symm (m.bot i)⟩
  left_inv m := ToAlgMod.ext (funext fun i => (iso.e (vTop i)).symm_apply_apply _)
    (funext fun i => (iso.e (vBot i)).symm_apply_apply _)
  right_inv m := ToAlgMod.ext (funext fun i => (iso.e (vTop i)).apply_symm_apply _)
    (funext fun i => (iso.e (vBot i)).apply_symm_apply _)
  map_add' m₁ m₂ := ToAlgMod.ext (funext fun i => map_add _ _ _) (funext fun i => map_add _ _ _)
  map_smul' a m := by
    apply ToAlgMod.ext <;> funext i
    · change iso.e (vTop i) (a.diag i • m.top i) = a.diag i • iso.e (vTop i) (m.top i)
      exact map_smul _ _ _
    · change iso.e (vBot i) (a.diag i • m.bot i + a.loop i • pathFwd X i (m.top i) +
        if h : i.val < N then
          a.step ⟨i.val, h⟩ • pathBwdAt X i h (m.top ⟨i.val + 1, Nat.succ_lt_succ h⟩)
        else 0) =
        a.diag i • iso.e (vBot i) (m.bot i) + a.loop i • pathFwd Y i (iso.e (vTop i) (m.top i)) +
        if h : i.val < N then
          a.step ⟨i.val, h⟩ • pathBwdAt Y i h (iso.e (vTop ⟨i.val + 1, Nat.succ_lt_succ h⟩) (m.top ⟨i.val + 1, Nat.succ_lt_succ h⟩))
        else 0
      rw [map_add, map_add, map_smul, map_smul]
      have hfwd : iso.e (vBot i) (pathFwd X i (m.top i)) = pathFwd Y i (iso.e (vTop i) (m.top i)) :=
        iso.comm_fwd (eLoop i) (altDir_eLoop i) (m.top i)
      rw [hfwd]
      congr 1
      by_cases h : i.val < N
      · simp only [dif_pos h, map_smul]
        congr 1
        exact iso.comm_bwd (eStep ⟨i.val, h⟩) (altDir_eStep ⟨i.val, h⟩) (m.top ⟨i.val + 1, Nat.succ_lt_succ h⟩)
      · simp only [dif_neg h, map_zero]

/-! ### Separated quiver splitting of any finitely generated `Alg N`-module -/

lemma exists_toAlgMod_equiv {N : ℕ} (M : Type) [AddCommGroup M] [Module (Alg N) M]
    [Module.Finite (Alg N) M] :
    ∃ (X : PathRep (altDir N)), Nonempty (M ≃ₗ[Alg N] ToAlgMod X) := by
  let modC : Module ℂ M := Module.compHom M (algebraMap ℂ (Alg N))
  have tower : IsScalarTower ℂ (Alg N) M :=
    { smul_assoc := fun c a m => by
        change (c • a) • m = (algebraMap ℂ (Alg N) c) • (a • m)
        rw [Algebra.smul_def, mul_smul] }
  have fdM : FiniteDimensional ℂ M := Module.Finite.trans (Alg N) M
  let mulLinear (a : Alg N) : M →ₗ[ℂ] M :=
    { toFun := fun m => a • m
      map_add' := fun _ _ => smul_add a _ _
      map_smul' := fun c m => by
        change a • ((algebraMap ℂ (Alg N) c) • m) = (algebraMap ℂ (Alg N) c) • (a • m)
        rw [← mul_smul, ← mul_smul, Algebra.commutes] }
  -- Vertex eigenspaces `V i = {m | eIdem i • m = m}`
  let V (i : Fin (N + 1)) : Submodule ℂ M :=
    { carrier := { m | eIdem i • m = m }
      add_mem' := fun ha hb => by change eIdem i • (_ + _) = _; rw [smul_add, ha, hb]
      zero_mem' := smul_zero _
      smul_mem' := fun c m hm => by
        change eIdem i • ((algebraMap ℂ (Alg N) c) • m) = (algebraMap ℂ (Alg N) c) • m
        rw [← mul_smul, ← Algebra.commutes, mul_smul, hm] }
  -- Radical image subspaces `W i = im(α_i) ⊔ im(β_i) ≤ V i`
  let W (i : Fin (N + 1)) : Submodule ℂ M :=
    LinearMap.range (mulLinear (alphaElem i)) ⊔
      if h : i.val < N then LinearMap.range (mulLinear (betaElem ⟨i.val, h⟩)) else ⊥
  have hW_le_V : ∀ i, W i ≤ V i := fun i => by
    refine sup_le ?_ ?_
    · rintro _ ⟨m, rfl⟩
      change eIdem i • (alphaElem i • m) = alphaElem i • m
      rw [← mul_smul, eIdem_mul_alpha, if_pos rfl]
    · by_cases h : i.val < N
      · simp only [dif_pos h]
        rintro _ ⟨m, rfl⟩
        change eIdem i • (betaElem ⟨i.val, h⟩ • m) = betaElem ⟨i.val, h⟩ • m
        have hi : i = (⟨i.val, h⟩ : Fin N).castSucc := Fin.ext rfl
        rw [← mul_smul, eIdem_mul_beta, if_pos hi]
      · simp only [dif_neg h]; exact bot_le
  have hW_ann_alpha : ∀ (i k : Fin (N + 1)) (w : M), w ∈ W i → alphaElem k • w = 0 := fun i k w hw => by
    rcases Submodule.mem_sup.mp hw with ⟨w₁, ⟨m₁, rfl⟩, w₂, hw₂, rfl⟩
    rw [smul_add]
    have h1 : alphaElem k • mulLinear (alphaElem i) m₁ = 0 := by
      change alphaElem k • (alphaElem i • m₁) = 0
      rw [← mul_smul, alpha_mul_alpha, zero_smul]
    have h2 : alphaElem k • w₂ = 0 := by
      by_cases h : i.val < N
      · simp only [dif_pos h] at hw₂
        rcases hw₂ with ⟨m₂, rfl⟩
        change alphaElem k • (betaElem ⟨i.val, h⟩ • m₂) = 0
        rw [← mul_smul, alpha_mul_beta, zero_smul]
      · simp only [dif_neg h, Submodule.mem_bot] at hw₂
        rw [hw₂, smul_zero]
    rw [h1, h2, add_zero]
  have hW_ann_beta : ∀ (i : Fin (N + 1)) (j : Fin N) (w : M), w ∈ W i → betaElem j • w = 0 := fun i j w hw => by
    rcases Submodule.mem_sup.mp hw with ⟨w₁, ⟨m₁, rfl⟩, w₂, hw₂, rfl⟩
    rw [smul_add]
    have h1 : betaElem j • mulLinear (alphaElem i) m₁ = 0 := by
      change betaElem j • (alphaElem i • m₁) = 0
      rw [← mul_smul, beta_mul_alpha, zero_smul]
    have h2 : betaElem j • w₂ = 0 := by
      by_cases h : i.val < N
      · simp only [dif_pos h] at hw₂
        rcases hw₂ with ⟨m₂, rfl⟩
        change betaElem j • (betaElem ⟨i.val, h⟩ • m₂) = 0
        rw [← mul_smul, beta_mul_beta, zero_smul]
      · simp only [dif_neg h, Submodule.mem_bot] at hw₂
        rw [hw₂, smul_zero]
    rw [h1, h2, add_zero]
  -- Choose `ℂ`-complements `U i` of `W i` inside `V i`
  have hexU : ∀ i : Fin (N + 1), ∃ U : Submodule ℂ M, U ≤ V i ∧ U ⊓ W i = ⊥ ∧ U ⊔ W i = V i := by
    intro i
    let WinV : Submodule ℂ (V i) := (W i).comap (V i).subtype
    rcases Submodule.exists_isCompl WinV with ⟨UinV, hcompl⟩
    refine ⟨UinV.map (V i).subtype, ?_, ?_, ?_⟩
    · rintro _ ⟨v, _, rfl⟩; exact v.2
    · rw [eq_bot_iff]
      rintro m ⟨⟨v, hvU, rfl⟩, hvW⟩
      have hv : v ∈ UinV ⊓ WinV := ⟨hvU, hvW⟩
      rw [hcompl.symm.inf_eq_bot, Submodule.mem_bot] at hv
      exact congrArg Subtype.val hv
    · apply le_antisymm
      · refine sup_le ?_ (hW_le_V i)
        rintro _ ⟨v, _, rfl⟩; exact v.2
      · intro m hm
        have htop : (⟨m, hm⟩ : V i) ∈ UinV ⊔ WinV := by rw [hcompl.symm.sup_eq_top]; trivial
        rcases Submodule.mem_sup.mp htop with ⟨u, hu, w, hw, heq⟩
        have hm_eq : (u : M) + (w : M) = m := congrArg Subtype.val heq
        rw [← hm_eq]
        exact Submodule.add_mem_sup ⟨u, hu, rfl⟩ hw
  choose U hU_le hUW_inf hUW_sup using hexU
  -- Build the `PathRep (altDir N)` using submodules `ofAlgModV k ≤ M`
  let subV (k : Fin (2 * N + 2)) : Submodule ℂ M :=
    if k.val % 2 = 0 then U ⟨k.val / 2, by omega⟩ else W ⟨k.val / 2, by omega⟩
  have hsubV_top : ∀ i : Fin (N + 1), subV (vTop i) = U i := fun i => by
    simp only [subV, vTop, Nat.mul_mod_right, ↓reduceIte]
    exact congrArg U (Fin.ext (by change (2 * i.val) / 2 = i.val; omega))
  have hsubV_bot : ∀ i : Fin (N + 1), subV (vBot i) = W i := fun i => by
    simp only [subV, vBot]
    have hmod : (2 * i.val + 1) % 2 ≠ 0 := by omega
    rw [if_neg hmod]
    exact congrArg W (Fin.ext (by change (2 * i.val + 1) / 2 = i.val; omega))
  let X : PathRep (altDir N) :=
    { V := fun k => ↥(subV k)
      instAdd := fun _ => inferInstance
      instMod := fun _ => inferInstance
      instFD := fun _ => inferInstance
      fwd := fun j =>
        { toFun := fun x =>
            if h : j.val % 2 = 0 then
              ⟨alphaElem (N := N) ⟨j.val / 2, by omega⟩ • x.1, by
                have hbot : subV j.succ = W ⟨j.val / 2, by omega⟩ := by
                  have h1 : j.succ = vBot ⟨j.val / 2, by omega⟩ := Fin.ext (by change j.val + 1 = 2 * (j.val / 2) + 1; omega)
                  rw [h1]; exact hsubV_bot _
                rw [hbot]
                exact Submodule.mem_sup_left ⟨x.1, rfl⟩⟩
            else 0
          map_add' := fun x y => by
            by_cases h : j.val % 2 = 0
            · simp only [dif_pos h]; exact Subtype.ext (smul_add _ _ _)
            · simp only [dif_neg h, add_zero]
          map_smul' := fun c x => by
            by_cases h : j.val % 2 = 0
            · simp only [dif_pos h, RingHom.id_apply]
              apply Subtype.ext
              change alphaElem (N := N) _ • ((algebraMap ℂ (Alg N) c) • x.1) =
                (algebraMap ℂ (Alg N) c) • (alphaElem (N := N) _ • x.1)
              rw [← mul_smul, ← mul_smul, Algebra.commutes]
            · simp only [dif_neg h, RingHom.id_apply, smul_zero] }
      bwd := fun j =>
        { toFun := fun x =>
            if h : j.val % 2 = 1 then
              ⟨betaElem (N := N) ⟨j.val / 2, by omega⟩ • x.1, by
                have hbot : subV j.castSucc = W ⟨j.val / 2, by omega⟩ := by
                  have h1 : j.castSucc = vBot ⟨j.val / 2, by omega⟩ := Fin.ext (by change j.val = 2 * (j.val / 2) + 1; omega)
                  rw [h1]; exact hsubV_bot _
                rw [hbot]
                refine Submodule.mem_sup_right ?_
                have hlt : (⟨j.val / 2, by omega⟩ : Fin (N + 1)).val < N := by dsimp; omega
                rw [dif_pos hlt]
                exact ⟨x.1, rfl⟩⟩
            else 0
          map_add' := fun x y => by
            by_cases h : j.val % 2 = 1
            · simp only [dif_pos h]; exact Subtype.ext (smul_add _ _ _)
            · simp only [dif_neg h, add_zero]
          map_smul' := fun c x => by
            by_cases h : j.val % 2 = 1
            · simp only [dif_pos h, RingHom.id_apply]
              apply Subtype.ext
              change betaElem (N := N) _ • ((algebraMap ℂ (Alg N) c) • x.1) =
                (algebraMap ℂ (Alg N) c) • (betaElem (N := N) _ • x.1)
              rw [← mul_smul, ← mul_smul, Algebra.commutes]
            · simp only [dif_neg h, RingHom.id_apply, smul_zero] } }
  have hX_fwd_val : ∀ (i : Fin (N + 1)) (x : X.V (vTop i)),
      ((pathFwd X i x : subV (vBot i)) : M) = alphaElem i • (x : M) := fun i x => by
    change (if h : (2 * i.val) % 2 = 0 then
      (⟨alphaElem (N := N) ⟨(2 * i.val) / 2, by omega⟩ • x.1, _⟩ : subV (vBot i)) else 0).1 = _
    have h0 : (2 * i.val) % 2 = 0 := by omega
    simp only [dif_pos h0]
    exact congrArg (fun k => alphaElem (N := N) k • (x : M)) (Fin.ext (by change (2 * i.val) / 2 = i.val; omega))
  have hX_bwd_val : ∀ (i : Fin (N + 1)) (h : i.val < N) (x : X.V (vTop ⟨i.val + 1, Nat.succ_lt_succ h⟩)),
      ((pathBwdAt X i h x : subV (vBot i)) : M) = betaElem ⟨i.val, h⟩ • (x : M) := fun i h x => by
    change (if h1 : (2 * i.val + 1) % 2 = 1 then
      (⟨betaElem (N := N) ⟨(2 * i.val + 1) / 2, by omega⟩ • x.1, _⟩ : subV (vBot i)) else 0).1 = _
    have h1 : (2 * i.val + 1) % 2 = 1 := by omega
    simp only [dif_pos h1]
    exact congrArg (fun k => betaElem (N := N) k • (x : M)) (Fin.ext (by change (2 * i.val + 1) / 2 = i.val; omega))
  -- Construct `Φ : ToAlgMod X →ₗ[Alg N] M` and prove it is bijective
  let Φfun : ToAlgMod X → M := fun x => ∑ i : Fin (N + 1), ((x.top i : M) + (x.bot i : M))
  have htop_memU : ∀ (x : ToAlgMod X) (i : Fin (N + 1)), (x.top i : M) ∈ U i := fun x i => by
    rw [← hsubV_top i]; exact (x.top i).2
  have hbot_memW : ∀ (x : ToAlgMod X) (i : Fin (N + 1)), (x.bot i : M) ∈ W i := fun x i => by
    rw [← hsubV_bot i]; exact (x.bot i).2
  have htop_eIdem : ∀ (x : ToAlgMod X) (i k : Fin (N + 1)),
      eIdem i • (x.top k : M) = if i = k then (x.top k : M) else 0 := fun x i k => by
    have hk : eIdem k • (x.top k : M) = (x.top k : M) := hU_le k (htop_memU x k)
    conv_lhs => rw [← hk]
    rw [← mul_smul, eIdem_mul_eIdem]
    split_ifs with h
    · subst h; exact hk
    · exact zero_smul _ _
  have hbot_eIdem : ∀ (x : ToAlgMod X) (i k : Fin (N + 1)),
      eIdem i • (x.bot k : M) = if i = k then (x.bot k : M) else 0 := fun x i k => by
    have hk : eIdem k • (x.bot k : M) = (x.bot k : M) := hW_le_V k (hbot_memW x k)
    conv_lhs => rw [← hk]
    rw [← mul_smul, eIdem_mul_eIdem]
    split_ifs with h
    · subst h; exact hk
    · exact zero_smul _ _
  have htop_alpha : ∀ (x : ToAlgMod X) (i k : Fin (N + 1)),
      alphaElem i • (x.top k : M) = if i = k then alphaElem i • (x.top i : M) else 0 := fun x i k => by
    have hk : eIdem k • (x.top k : M) = (x.top k : M) := hU_le k (htop_memU x k)
    conv_lhs => rw [← hk]
    rw [← mul_smul, alpha_mul_eIdem]
    split_ifs with h
    · subst h; rfl
    · exact zero_smul _ _
  have htop_beta : ∀ (x : ToAlgMod X) (j : Fin N) (k : Fin (N + 1)),
      betaElem j • (x.top k : M) = if k = j.succ then betaElem j • (x.top j.succ : M) else 0 := fun x j k => by
    have hk : eIdem k • (x.top k : M) = (x.top k : M) := hU_le k (htop_memU x k)
    conv_lhs => rw [← hk]
    rw [← mul_smul, beta_mul_eIdem]
    split_ifs with h
    · subst h; rfl
    · exact zero_smul _ _
  have hΦ_eIdem : ∀ (x : ToAlgMod X) (i : Fin (N + 1)),
      eIdem i • Φfun x = (x.top i : M) + (x.bot i : M) := fun x i => by
    simp only [Φfun, Finset.smul_sum, smul_add, htop_eIdem, hbot_eIdem]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
    simp
  have hΦ_alpha : ∀ (x : ToAlgMod X) (i : Fin (N + 1)),
      alphaElem i • Φfun x = alphaElem i • (x.top i : M) := fun x i => by
    simp only [Φfun, Finset.smul_sum, smul_add]
    have hterm : ∀ k : Fin (N + 1),
        alphaElem i • (x.top k : M) + alphaElem i • (x.bot k : M) =
        if i = k then alphaElem i • (x.top i : M) else 0 := fun k => by
      rw [htop_alpha, hW_ann_alpha k i _ (hbot_memW x k), add_zero]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq]; simp
  have hΦ_beta : ∀ (x : ToAlgMod X) (j : Fin N),
      betaElem j • Φfun x = betaElem j • (x.top j.succ : M) := fun x j => by
    simp only [Φfun, Finset.smul_sum, smul_add]
    have hterm : ∀ k : Fin (N + 1),
        betaElem j • (x.top k : M) + betaElem j • (x.bot k : M) =
        if k = j.succ then betaElem j • (x.top j.succ : M) else 0 := fun k => by
      rw [htop_beta, hW_ann_beta k j _ (hbot_memW x k), add_zero]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq']; simp
  let Φ : ToAlgMod X →ₗ[Alg N] M :=
    { toFun := Φfun
      map_add' := fun x y => by
        simp only [Φfun, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        change ((x.top i : M) + (y.top i : M)) + ((x.bot i : M) + (y.bot i : M)) =
          ((x.top i : M) + (x.bot i : M)) + ((y.top i : M) + (y.bot i : M))
        abel
      map_smul' := fun a x => by
        simp only [RingHom.id_apply]
        have hR : a • Φfun x =
            (∑ i : Fin (N + 1), a.diag i • ((x.top i : M) + (x.bot i : M))) +
            (∑ i : Fin (N + 1), a.loop i • (alphaElem i • (x.top i : M))) +
            (∑ j : Fin N, a.step j • (betaElem j • (x.top j.succ : M))) := by
          conv_lhs => rw [alg_decomp a]
          simp only [add_smul, Finset.sum_smul, smul_assoc, hΦ_eIdem, hΦ_alpha, hΦ_beta]
        have hstep_sum :
            (∑ i : Fin (N + 1),
              if h : i.val < N then
                a.step ⟨i.val, h⟩ • (betaElem ⟨i.val, h⟩ • (x.top ⟨i.val + 1, by omega⟩ : M))
              else 0) =
            ∑ j : Fin N, a.step j • (betaElem j • (x.top j.succ : M)) := by
          rw [Fin.sum_univ_castSucc]
          have hlast : ¬ (Fin.last N).val < N := by simp
          rw [dif_neg hlast, add_zero]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hj : j.castSucc.val < N := j.2
          rw [dif_pos hj]
          rfl
        rw [hR]
        simp only [Φfun]
        have hL : ∀ i : Fin (N + 1),
            (((a • x).top i : M) + ((a • x).bot i : M)) =
            a.diag i • ((x.top i : M) + (x.bot i : M)) +
            a.loop i • (alphaElem i • (x.top i : M)) +
            if h : i.val < N then
              a.step ⟨i.val, h⟩ • (betaElem ⟨i.val, h⟩ • (x.top ⟨i.val + 1, Nat.succ_lt_succ h⟩ : M))
            else 0 := fun i => by
          have htop_v : ((a • x).top i : M) = a.diag i • (x.top i : M) := rfl
          have hbot_v : ((a • x).bot i : M) =
              a.diag i • (x.bot i : M) +
              a.loop i • ((pathFwd X i (x.top i) : subV (vBot i)) : M) +
              if h : i.val < N then
                a.step ⟨i.val, h⟩ • ((pathBwdAt X i h (x.top ⟨i.val + 1, Nat.succ_lt_succ h⟩) : subV (vBot i)) : M)
              else 0 := by
            by_cases h : i.val < N
            · change ((a.diag i • x.bot i + a.loop i • pathFwd X i (x.top i) +
                if h' : i.val < N then a.step ⟨i.val, h'⟩ • pathBwdAt X i h' (x.top ⟨i.val + 1, Nat.succ_lt_succ h'⟩) else 0 : subV (vBot i)) : M) = _
              simp only [dif_pos h]; rfl
            · change ((a.diag i • x.bot i + a.loop i • pathFwd X i (x.top i) +
                if h' : i.val < N then a.step ⟨i.val, h'⟩ • pathBwdAt X i h' (x.top ⟨i.val + 1, Nat.succ_lt_succ h'⟩) else 0 : subV (vBot i)) : M) = _
              simp only [dif_neg h]; rfl
          rw [htop_v, hbot_v, hX_fwd_val i (x.top i)]
          by_cases h : i.val < N
          · simp only [dif_pos h, hX_bwd_val i h, smul_add]
            abel
          · simp only [dif_neg h, smul_add, add_zero]
            abel
        simp_rw [hL, Finset.sum_add_distrib, hstep_sum] }
  have hΦ_bij : Function.Bijective Φ := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      have hx' : Φfun x = 0 := hx
      apply ToAlgMod.ext <;> funext i
      · have h0 : (x.top i : M) + (x.bot i : M) = 0 := by
          rw [← hΦ_eIdem x i, hx', smul_zero]
        have heq : (x.top i : M) = -(x.bot i : M) := eq_neg_of_add_eq_zero_left h0
        have hmem : (x.top i : M) ∈ U i ⊓ W i :=
          ⟨htop_memU x i, by rw [heq]; exact Submodule.neg_mem _ (hbot_memW x i)⟩
        rw [hUW_inf i, Submodule.mem_bot] at hmem
        exact Subtype.ext hmem
      · have h0 : (x.top i : M) + (x.bot i : M) = 0 := by
          rw [← hΦ_eIdem x i, hx', smul_zero]
        have heq : (x.bot i : M) = -(x.top i : M) := eq_neg_of_add_eq_zero_right h0
        have hmem : (x.bot i : M) ∈ U i ⊓ W i :=
          ⟨by rw [heq]; exact Submodule.neg_mem _ (htop_memU x i), hbot_memW x i⟩
        rw [hUW_inf i, Submodule.mem_bot] at hmem
        exact Subtype.ext hmem
    · intro m
      have hdecomp : ∀ i : Fin (N + 1), ∃ u w : M, u ∈ U i ∧ w ∈ W i ∧ u + w = eIdem i • m := fun i => by
        have hmemV : eIdem i • m ∈ V i := by
          change eIdem i • (eIdem i • m) = eIdem i • m
          rw [← mul_smul, eIdem_mul_eIdem, if_pos rfl]
        rw [← hUW_sup i] at hmemV
        rcases Submodule.mem_sup.mp hmemV with ⟨u, hu, w, hw, huw⟩
        exact ⟨u, w, hu, hw, huw⟩
      choose u w hu hw huw using hdecomp
      refine ⟨⟨fun i => ⟨u i, by rw [hsubV_top i]; exact hu i⟩,
               fun i => ⟨w i, by rw [hsubV_bot i]; exact hw i⟩⟩, ?_⟩
      change ∑ i : Fin (N + 1), (u i + w i) = m
      simp_rw [huw]
      rw [← Finset.sum_smul, sum_eIdem, one_smul]
  exact ⟨X, ⟨(LinearEquiv.ofBijective Φ hΦ_bij).symm⟩⟩

/-! ### Indecomposable interval sum has `n = 1` and `RepFinite (Alg N)` -/

lemma isIndecomposable_of_linearEquiv {A M₁ M₂ : Type} [Ring A] [AddCommGroup M₁] [Module A M₁]
    [AddCommGroup M₂] [Module A M₂] (e : M₁ ≃ₗ[A] M₂) (h : IsIndecomposable A M₁) :
    IsIndecomposable A M₂ := by
  have hnt : Nontrivial M₂ := by
    rcases h.1 with ⟨x, y, hxy⟩
    exact ⟨⟨e x, e y, fun h0 => hxy (e.injective h0)⟩⟩
  refine ⟨hnt, fun N₁ N₂ hcompl => ?_⟩
  let P₁ : Submodule A M₁ := N₁.comap e.toLinearMap
  let P₂ : Submodule A M₁ := N₂.comap e.toLinearMap
  have hPcompl : IsCompl P₁ P₂ := by
    constructor
    · rw [disjoint_iff, eq_bot_iff]
      intro x ⟨hx1, hx2⟩
      have hx : e x ∈ N₁ ⊓ N₂ := ⟨hx1, hx2⟩
      rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hx
      exact e.injective (hx.trans (map_zero e).symm)
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      have hex : e x ∈ N₁ ⊔ N₂ := by rw [hcompl.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hex with ⟨y₁, hy₁, y₂, hy₂, hy⟩
      have hx_eq : e.symm y₁ + e.symm y₂ = x := by
        apply e.injective
        rw [map_add, e.apply_symm_apply, e.apply_symm_apply, hy]
      rw [← hx_eq]
      exact Submodule.add_mem_sup
        (show e (e.symm y₁) ∈ N₁ by rw [e.apply_symm_apply]; exact hy₁)
        (show e (e.symm y₂) ∈ N₂ by rw [e.apply_symm_apply]; exact hy₂)
  rcases h.2 P₁ P₂ hPcompl with h1 | h2
  · left
    rw [eq_bot_iff]
    intro y hy
    have hmem : e.symm y ∈ P₁ := show e (e.symm y) ∈ N₁ by rw [e.apply_symm_apply]; exact hy
    rw [h1, Submodule.mem_bot] at hmem
    have hy0 : e (e.symm y) = e 0 := congrArg e hmem
    rw [e.apply_symm_apply, map_zero] at hy0
    exact hy0
  · right
    rw [eq_bot_iff]
    intro y hy
    have hmem : e.symm y ∈ P₂ := show e (e.symm y) ∈ N₂ by rw [e.apply_symm_apply]; exact hy
    rw [h2, Submodule.mem_bot] at hmem
    have hy0 : e (e.symm y) = e 0 := congrArg e hmem
    rw [e.apply_symm_apply, map_zero] at hy0
    exact hy0

lemma intervalSum_indecomposable_eq_one {N n : ℕ} (lo hi : Fin n → Fin (2 * N + 2))
    (hlo : ∀ k, lo k ≤ hi k)
    (hInd : IsIndecomposable (Alg N) (ToAlgMod (IntervalSumRep (altDir N) lo hi))) :
    n = 1 := by
  by_cases hn0 : n = 0
  · subst hn0
    exfalso
    rcases hInd.1 with ⟨x, y, hxy⟩
    apply hxy
    apply ToAlgMod.ext <;> funext i <;> funext ⟨k, _⟩
    · exact Fin.elim0 k
    · exact Fin.elim0 k
  · by_cases hn1 : n = 1
    · exact hn1
    · exfalso
      have hn2 : 2 ≤ n := by omega
      let k0 : Fin n := ⟨0, by omega⟩
      let k1 : Fin n := ⟨1, by omega⟩
      have hk01 : k1 ≠ k0 := fun h => by have := congrArg Fin.val h; simp [k0, k1] at this
      let M := ToAlgMod (IntervalSumRep (altDir N) lo hi)
      let N₁ : Submodule (Alg N) M :=
        { carrier := { m | (∀ i x, x.1 ≠ k0 → m.top i x = 0) ∧ (∀ i x, x.1 ≠ k0 → m.bot i x = 0) }
          add_mem' := fun {m₁ m₂} ⟨ht1, hb1⟩ ⟨ht2, hb2⟩ =>
            ⟨fun i x hx => by change m₁.top i x + m₂.top i x = 0; rw [ht1 i x hx, ht2 i x hx, add_zero],
             fun i x hx => by change m₁.bot i x + m₂.bot i x = 0; rw [hb1 i x hx, hb2 i x hx, add_zero]⟩
          zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
          smul_mem' := fun a m ⟨ht, hb⟩ => by
            constructor
            · intro i x hx
              change a.diag i * m.top i x = 0
              rw [ht i x hx, mul_zero]
            · intro i x hx
              have hbot_eq : (a • m).bot i x =
                  a.diag i * m.bot i x +
                  a.loop i * (if h : lo x.1 ≤ vTop i ∧ vTop i ≤ hi x.1 then m.top i ⟨x.1, h⟩ else 0) +
                  if hlt : i.val < N then
                    a.step ⟨i.val, hlt⟩ *
                      (if h' : lo x.1 ≤ vTop ⟨i.val + 1, Nat.succ_lt_succ hlt⟩ ∧
                          vTop ⟨i.val + 1, Nat.succ_lt_succ hlt⟩ ≤ hi x.1 then
                        m.top ⟨i.val + 1, Nat.succ_lt_succ hlt⟩ ⟨x.1, h'⟩ else 0)
                  else 0 := by
                by_cases hlt : i.val < N
                · change a.diag i * m.bot i x +
                    a.loop i * (if h : lo x.1 ≤ vTop i ∧ vTop i ≤ hi x.1 then m.top i ⟨x.1, h⟩ else 0) +
                    (if hlt' : i.val < N then
                      a.step ⟨i.val, hlt'⟩ • pathBwdAt (IntervalSumRep (altDir N) lo hi) i hlt' (m.top ⟨i.val + 1, Nat.succ_lt_succ hlt'⟩)
                    else 0) x = _
                  simp only [dif_pos hlt]; rfl
                · change a.diag i * m.bot i x +
                    a.loop i * (if h : lo x.1 ≤ vTop i ∧ vTop i ≤ hi x.1 then m.top i ⟨x.1, h⟩ else 0) +
                    (if hlt' : i.val < N then
                      a.step ⟨i.val, hlt'⟩ • pathBwdAt (IntervalSumRep (altDir N) lo hi) i hlt' (m.top ⟨i.val + 1, Nat.succ_lt_succ hlt'⟩)
                    else 0) x = _
                  simp only [dif_neg hlt]; rfl
              rw [hbot_eq, hb i x hx, mul_zero, zero_add]
              have h1 : (if h : lo x.1 ≤ vTop i ∧ vTop i ≤ hi x.1 then
                  m.top i ⟨x.1, h⟩ else 0) = 0 := by
                split_ifs with h
                · exact ht i ⟨x.1, h⟩ hx
                · rfl
              rw [h1, mul_zero, zero_add]
              split_ifs with hlt h'
              · rw [ht ⟨i.val + 1, Nat.succ_lt_succ hlt⟩ ⟨x.1, h'⟩ hx, mul_zero]
              · simp
              · rfl }
      let N₂ : Submodule (Alg N) M :=
        { carrier := { m | (∀ i x, x.1 = k0 → m.top i x = 0) ∧ (∀ i x, x.1 = k0 → m.bot i x = 0) }
          add_mem' := fun {m₁ m₂} ⟨ht1, hb1⟩ ⟨ht2, hb2⟩ =>
            ⟨fun i x hx => by change m₁.top i x + m₂.top i x = 0; rw [ht1 i x hx, ht2 i x hx, add_zero],
             fun i x hx => by change m₁.bot i x + m₂.bot i x = 0; rw [hb1 i x hx, hb2 i x hx, add_zero]⟩
          zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
          smul_mem' := fun a m ⟨ht, hb⟩ => by
            constructor
            · intro i x hx
              change a.diag i * m.top i x = 0
              rw [ht i x hx, mul_zero]
            · intro i x hx
              have hbot_eq : (a • m).bot i x =
                  a.diag i * m.bot i x +
                  a.loop i * (if h : lo x.1 ≤ vTop i ∧ vTop i ≤ hi x.1 then m.top i ⟨x.1, h⟩ else 0) +
                  if hlt : i.val < N then
                    a.step ⟨i.val, hlt⟩ *
                      (if h' : lo x.1 ≤ vTop ⟨i.val + 1, Nat.succ_lt_succ hlt⟩ ∧
                          vTop ⟨i.val + 1, Nat.succ_lt_succ hlt⟩ ≤ hi x.1 then
                        m.top ⟨i.val + 1, Nat.succ_lt_succ hlt⟩ ⟨x.1, h'⟩ else 0)
                  else 0 := by
                by_cases hlt : i.val < N
                · change a.diag i * m.bot i x +
                    a.loop i * (if h : lo x.1 ≤ vTop i ∧ vTop i ≤ hi x.1 then m.top i ⟨x.1, h⟩ else 0) +
                    (if hlt' : i.val < N then
                      a.step ⟨i.val, hlt'⟩ • pathBwdAt (IntervalSumRep (altDir N) lo hi) i hlt' (m.top ⟨i.val + 1, Nat.succ_lt_succ hlt'⟩)
                    else 0) x = _
                  simp only [dif_pos hlt]; rfl
                · change a.diag i * m.bot i x +
                    a.loop i * (if h : lo x.1 ≤ vTop i ∧ vTop i ≤ hi x.1 then m.top i ⟨x.1, h⟩ else 0) +
                    (if hlt' : i.val < N then
                      a.step ⟨i.val, hlt'⟩ • pathBwdAt (IntervalSumRep (altDir N) lo hi) i hlt' (m.top ⟨i.val + 1, Nat.succ_lt_succ hlt'⟩)
                    else 0) x = _
                  simp only [dif_neg hlt]; rfl
              rw [hbot_eq, hb i x hx, mul_zero, zero_add]
              have h1 : (if h : lo x.1 ≤ vTop i ∧ vTop i ≤ hi x.1 then
                  m.top i ⟨x.1, h⟩ else 0) = 0 := by
                split_ifs with h
                · exact ht i ⟨x.1, h⟩ hx
                · rfl
              rw [h1, mul_zero, zero_add]
              split_ifs with hlt h'
              · rw [ht ⟨i.val + 1, Nat.succ_lt_succ hlt⟩ ⟨x.1, h'⟩ hx, mul_zero]
              · simp
              · rfl }
      have hcompl : IsCompl N₁ N₂ := by
        constructor
        · rw [disjoint_iff, eq_bot_iff]
          intro m ⟨⟨ht1, hb1⟩, ⟨ht2, hb2⟩⟩
          apply ToAlgMod.ext <;> funext i <;> funext x
          · by_cases hx : x.1 = k0
            · exact ht2 i x hx
            · exact ht1 i x hx
          · by_cases hx : x.1 = k0
            · exact hb2 i x hx
            · exact hb1 i x hx
        · rw [codisjoint_iff, eq_top_iff]
          intro m _
          let m₁ : M :=
            ⟨fun i x => if x.1 = k0 then m.top i x else 0,
             fun i x => if x.1 = k0 then m.bot i x else 0⟩
          let m₂ : M :=
            ⟨fun i x => if x.1 = k0 then 0 else m.top i x,
             fun i x => if x.1 = k0 then 0 else m.bot i x⟩
          have hm1 : m₁ ∈ N₁ :=
            ⟨fun i x hx => if_neg hx, fun i x hx => if_neg hx⟩
          have hm2 : m₂ ∈ N₂ :=
            ⟨fun i x hx => if_pos hx, fun i x hx => if_pos hx⟩
          have hadd : m₁ + m₂ = m := by
            apply ToAlgMod.ext <;> funext i <;> funext x
            · change (if x.1 = k0 then m.top i x else 0) + (if x.1 = k0 then 0 else m.top i x) = m.top i x
              split_ifs <;> simp
            · change (if x.1 = k0 then m.bot i x else 0) + (if x.1 = k0 then 0 else m.bot i x) = m.bot i x
              split_ifs <;> simp
          rw [← hadd]
          exact Submodule.add_mem_sup hm1 hm2
      -- Helper producing a nonzero element supported at coordinate `k`
      have hex_elem : ∀ k : Fin n, ∃ m : M, m ≠ 0 ∧
          (∀ i x, x.1 ≠ k → m.top i x = 0) ∧ (∀ i x, x.1 ≠ k → m.bot i x = 0) := fun k => by
        let i0 : Fin (N + 1) := ⟨(lo k).val / 2, by omega⟩
        by_cases heven : (lo k).val % 2 = 0
        · have hv : vTop i0 = lo k := Fin.ext (by change 2 * ((lo k).val / 2) = (lo k).val; omega)
          let m : M :=
            ⟨fun i x => if x.1 = k then 1 else 0,
             fun _ _ => 0⟩
          refine ⟨m, fun h0 => ?_, fun _ _ hx => if_neg hx, fun _ _ _ => rfl⟩
          have hmem : lo k ≤ vTop i0 ∧ vTop i0 ≤ hi k := by rw [hv]; exact ⟨le_rfl, hlo k⟩
          have h1 := congrFun (congrFun (congrArg ToAlgMod.top h0) i0) ⟨k, hmem⟩
          change (if k = k then (1 : ℂ) else 0) = 0 at h1
          simp at h1
        · have hv : vBot i0 = lo k := Fin.ext (by change 2 * ((lo k).val / 2) + 1 = (lo k).val; omega)
          let m : M :=
            ⟨fun _ _ => 0,
             fun i x => if x.1 = k then 1 else 0⟩
          refine ⟨m, fun h0 => ?_, fun _ _ _ => rfl, fun _ _ hx => if_neg hx⟩
          have hmem : lo k ≤ vBot i0 ∧ vBot i0 ≤ hi k := by rw [hv]; exact ⟨le_rfl, hlo k⟩
          have h1 := congrFun (congrFun (congrArg ToAlgMod.bot h0) i0) ⟨k, hmem⟩
          change (if k = k then (1 : ℂ) else 0) = 0 at h1
          simp at h1
      rcases hInd.2 N₁ N₂ hcompl with hbot1 | hbot2
      · rcases hex_elem k0 with ⟨m, hm0, hmt, hmb⟩
        have hmem : m ∈ N₁ := ⟨hmt, hmb⟩
        rw [hbot1, Submodule.mem_bot] at hmem
        exact hm0 hmem
      · rcases hex_elem k1 with ⟨m, hm0, hmt, hmb⟩
        have hmem : m ∈ N₂ :=
          ⟨fun i x hx => hmt i x (by rw [hx]; exact hk01.symm),
           fun i x hx => hmb i x (by rw [hx]; exact hk01.symm)⟩
        rw [hbot2, Submodule.mem_bot] at hmem
        exact hm0 hmem

/-- `Alg N` is representation-finite: every finitely generated indecomposable `Alg N`-module is
isomorphic to one of the `(2N + 2)^2` interval modules on `A_{2N + 2}`. -/
theorem repFinite_alg (N : ℕ) : RepFinite (Alg N) := by
  let X : Fin ((2 * N + 2) * (2 * N + 2)) → ModuleCat.{0} (Alg N) := fun idx =>
    let p := finProdFinEquiv.symm idx
    ModuleCat.of (Alg N)
      (ToAlgMod (IntervalSumRep (altDir N) (fun _ : Fin 1 => p.1) (fun _ : Fin 1 => p.2)))
  refine ⟨(2 * N + 2) * (2 * N + 2), X, fun M hfin hInd => ?_⟩
  have : Module.Finite (Alg N) M := hfin
  rcases exists_toAlgMod_equiv (N := N) M with ⟨P, ⟨e1⟩⟩
  rcases exists_iso_intervalSum (altDir N) P with ⟨n, lo, hi, hlo, ⟨iso⟩⟩
  let e2 : ToAlgMod P ≃ₗ[Alg N] ToAlgMod (IntervalSumRep (altDir N) lo hi) := toAlgModEquiv iso
  let e12 : M ≃ₗ[Alg N] ToAlgMod (IntervalSumRep (altDir N) lo hi) := e1.trans e2
  have hInd2 : IsIndecomposable (Alg N) (ToAlgMod (IntervalSumRep (altDir N) lo hi)) :=
    isIndecomposable_of_linearEquiv e12 hInd
  have hn : n = 1 := intervalSum_indecomposable_eq_one lo hi hlo hInd2
  subst hn
  have hlo_eq : lo = fun _ : Fin 1 => lo 0 := funext fun k => by
    have hk : k = 0 := Fin.ext (by omega)
    rw [hk]
  have hhi_eq : hi = fun _ : Fin 1 => hi 0 := funext fun k => by
    have hk : k = 0 := Fin.ext (by omega)
    rw [hk]
  let idx : Fin ((2 * N + 2) * (2 * N + 2)) := finProdFinEquiv (lo 0, hi 0)
  have hpair : finProdFinEquiv.symm idx = (lo 0, hi 0) := Equiv.symm_apply_apply _ _
  refine ⟨idx, ?_⟩
  have hXeq : X idx =
      ModuleCat.of (Alg N) (ToAlgMod (IntervalSumRep (altDir N) lo hi)) := by
    dsimp only [X]
    rw [hpair]
    dsimp only
    rw [← hlo_eq, ← hhi_eq]
  exact ⟨hXeq.symm ▸ e12⟩

end MO336977

/-- For every `N`, `Alg N` is a representation-finite finite-dimensional `ℂ`-algebra possessing an
indecomposable module `ModN N` whose endomorphism Jacobson radical cannot be generated as a left
ideal by `N` elements. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_336977.main) := by
  rintro ⟨N, hN⟩
  have hfin : Module.Finite (MO336977.Alg N) (MO336977.ModN N) := inferInstance
  have h := hN ℂ (MO336977.Alg N) (MO336977.repFinite_alg N)
    (ModuleCat.of (MO336977.Alg N) (MO336977.ModN N)) hfin (MO336977.modN_indecomposable N)
  exact MO336977.not_span_jacobson_fin_N N h
