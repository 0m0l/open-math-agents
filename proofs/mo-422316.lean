import OMAStatements.S_mo_422316

namespace OMA.S_mo_422316_Proof

open OMA.S_mo_422316

/-! ### Basic bimultiplicative & alternating-form lemmas -/

private lemma bimult_zero_left {V : Type} [AddCommGroup V] {U : Type} [CommGroup U]
    {B : V → V → U} (hB : IsBimult B) (w : V) : B 0 w = 1 := by
  have h : B (0 + 0) w = B 0 w * B 0 w := hB.1 0 0 w
  rw [zero_add] at h
  exact mul_left_cancel (by rw [mul_one]; exact h.symm)

private lemma bimult_zero_right {V : Type} [AddCommGroup V] {U : Type} [CommGroup U]
    {B : V → V → U} (hB : IsBimult B) (v : V) : B v 0 = 1 := by
  have h : B v (0 + 0) = B v 0 * B v 0 := hB.2 v 0 0
  rw [zero_add] at h
  exact mul_left_cancel (by rw [mul_one]; exact h.symm)

private lemma bimult_neg_left {V : Type} [AddCommGroup V] {U : Type} [CommGroup U]
    {B : V → V → U} (hB : IsBimult B) (v w : V) : B (-v) w = (B v w)⁻¹ := by
  have h : B (-v) w * B v w = 1 := by
    rw [← hB.1, neg_add_cancel, bimult_zero_left hB]
  exact eq_inv_of_mul_eq_one_left h

private lemma bimult_neg_right {V : Type} [AddCommGroup V] {U : Type} [CommGroup U]
    {B : V → V → U} (hB : IsBimult B) (v w : V) : B v (-w) = (B v w)⁻¹ := by
  have h : B v (-w) * B v w = 1 := by
    rw [← hB.2, neg_add_cancel, bimult_zero_right hB]
  exact eq_inv_of_mul_eq_one_left h

private lemma bimult_neg_neg {V : Type} [AddCommGroup V] {U : Type} [CommGroup U]
    {B : V → V → U} (hB : IsBimult B) (v w : V) : B (-v) (-w) = B v w := by
  rw [bimult_neg_left hB, bimult_neg_right hB, inv_inv]

private lemma altForm_eq_one_iff {V : Type} {U : Type} [CommGroup U]
    (B : V → V → U) (v w : V) : altForm B v w = 1 ↔ B v w = B w v := by
  unfold altForm
  exact mul_inv_eq_one

private lemma altForm_self {V : Type} {U : Type} [CommGroup U]
    (B : V → V → U) (x : V) : altForm B x x = 1 := by
  unfold altForm
  exact mul_inv_cancel (B x x)

private lemma altForm_swap {V : Type} {U : Type} [CommGroup U]
    (B : V → V → U) (x y : V) : altForm B y x = (altForm B x y)⁻¹ := by
  unfold altForm
  rw [mul_inv, inv_inv, mul_comm]

private lemma altForm_add_left {V : Type} [AddCommGroup V] {U : Type} [CommGroup U]
    {B : V → V → U} (hB : IsBimult B) (x₁ x₂ y : V) :
    altForm B (x₁ + x₂) y = altForm B x₁ y * altForm B x₂ y := by
  unfold altForm
  rw [hB.1 x₁ x₂ y, hB.2 y x₁ x₂, mul_inv]
  ac_rfl

private lemma altForm_add_right {V : Type} [AddCommGroup V] {U : Type} [CommGroup U]
    {B : V → V → U} (hB : IsBimult B) (x y₁ y₂ : V) :
    altForm B x (y₁ + y₂) = altForm B x y₁ * altForm B x y₂ := by
  unfold altForm
  rw [hB.2 x y₁ y₂, hB.1 y₁ y₂ x, mul_inv]
  ac_rfl

private lemma altForm_zero_left {V : Type} [AddCommGroup V] {U : Type} [CommGroup U]
    {B : V → V → U} (hB : IsBimult B) (y : V) : altForm B 0 y = 1 := by
  unfold altForm
  rw [bimult_zero_left hB, bimult_zero_right hB, inv_one, mul_one]

private lemma altForm_neg_left {V : Type} [AddCommGroup V] {U : Type} [CommGroup U]
    {B : V → V → U} (hB : IsBimult B) (x y : V) : altForm B (-x) y = (altForm B x y)⁻¹ := by
  unfold altForm
  rw [bimult_neg_left hB, bimult_neg_right hB, mul_inv, inv_inv]

private lemma riemann_integrality {V : Type} [AddCommGroup V] {U : Type} [CommGroup U]
    {Λ : V → Prop} {B : V → V → U} {q : V → U}
    (hq : ∀ l₁ l₂, Λ l₁ → Λ l₂ → q (l₁ + l₂) = q l₁ * q l₂ * B l₂ l₁)
    {l₁ l₂ : V} (hl₁ : Λ l₁) (hl₂ : Λ l₂) : altForm B l₁ l₂ = 1 := by
  have h1 := hq l₁ l₂ hl₁ hl₂
  have h2 := hq l₂ l₁ hl₂ hl₁
  rw [add_comm l₂ l₁] at h2
  have heq : q l₁ * q l₂ * B l₂ l₁ = q l₁ * q l₂ * B l₁ l₂ := by
    calc q l₁ * q l₂ * B l₂ l₁ = q (l₁ + l₂) := h1.symm
      _ = q l₂ * q l₁ * B l₁ l₂ := h2
      _ = q l₁ * q l₂ * B l₁ l₂ := by rw [mul_comm (q l₂) (q l₁)]
  exact (altForm_eq_one_iff B l₁ l₂).mpr (mul_left_cancel heq).symm

/-! ### Part 1: Appell–Humbert cocycle, Riemann integrality, and K(L) -/

private lemma part1 (V : Type) [AddCommGroup V] (U : Type) [CommGroup U]
    (Λ : V → Prop) (B : V → V → U) (q : V → U)
    (hB : IsBimult B)
    (hq : ∀ l₁ l₂, Λ l₁ → Λ l₂ → q (l₁ + l₂) = q l₁ * q l₂ * B l₂ l₁) :
    IsFactorOfAutomorphy Λ (ahFactor B q) ∧
    (∀ l₁ l₂, Λ l₁ → Λ l₂ → altForm B l₁ l₂ = 1) ∧
    IsLattice (inKernelLattice Λ B) ∧
    (∀ x : V,
      IsBundleIso Λ (ahFactor B q) (translateFactor x (ahFactor B q)) (fun v => B v x) ↔
        inKernelLattice Λ B x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro l₁ l₂ v hl₁ hl₂
    unfold ahFactor
    rw [hq l₁ l₂ hl₁ hl₂, hB.2 v l₁ l₂, hB.1 v l₂ l₁]
    ac_rfl
  · intro l₁ l₂ hl₁ hl₂
    exact riemann_integrality hq hl₁ hl₂
  · refine ⟨?_, ?_, ?_⟩
    · intro l _
      exact altForm_zero_left hB l
    · intro x y hx hy l hl
      rw [altForm_add_left hB, hx l hl, hy l hl, mul_one]
    · intro x hx l hl
      rw [altForm_neg_left hB, hx l hl, inv_one]
  · intro x
    constructor
    · intro hiso l hl
      have h := hiso l 0 hl
      unfold ahFactor translateFactor at h
      dsimp only at h
      rw [zero_add, zero_add, bimult_zero_left hB, bimult_zero_left hB, mul_one, mul_one] at h
      have h2 : q l * B l x = q l * B x l := by
        rw [mul_comm (q l) (B l x)]
        exact h
      exact (altForm_eq_one_iff B x l).mpr (mul_left_cancel h2).symm
    · intro hx l v hl
      have hxl : B x l = B l x := (altForm_eq_one_iff B x l).mp (hx l hl)
      unfold ahFactor translateFactor
      dsimp only
      rw [hB.1 v l x, hB.1 v x l, hxl]
      ac_rfl

/-! ### Part 2: Theta group G(L) central extension and commutator pairing e_L -/

private lemma thetaComm_eq {V : Type} [AddCommGroup V] {U : Type} [CommGroup U]
    {B : V → V → U} (hB : IsBimult B) (c₁ c₂ : U) (x y : V) :
    thetaComm B (c₁, x) (c₂, y) = (altForm B x y, 0) := by
  unfold thetaComm thetaMul thetaInv altForm
  apply Prod.ext
  · dsimp only
    rw [bimult_neg_neg hB, show (-x + -y : V) = -(x + y) by rw [neg_add],
      bimult_neg_right hB, hB.1 x y (x + y), hB.2 x x y, hB.2 y x y,
      mul_inv, mul_inv, mul_inv]
    have hrearr :
        c₁ * c₂ * B x y * (c₁⁻¹ * B x x * (c₂⁻¹ * B y y) * B x y) *
          (((B x x)⁻¹ * (B x y)⁻¹) * ((B y x)⁻¹ * (B y y)⁻¹)) =
        (c₁ * c₁⁻¹) * (c₂ * c₂⁻¹) * (B x x * (B x x)⁻¹) * (B y y * (B y y)⁻¹) *
          (B x y * (B x y)⁻¹) * (B x y * (B y x)⁻¹) := by
      ac_rfl
    rw [hrearr, mul_inv_cancel, mul_inv_cancel, mul_inv_cancel, mul_inv_cancel, mul_inv_cancel,
      one_mul, one_mul, one_mul, one_mul, one_mul]
  · dsimp only
    rw [show (-x + -y : V) = -(x + y) by rw [neg_add], add_neg_cancel]

private lemma part2 (V : Type) [AddCommGroup V] (U : Type) [CommGroup U]
    (Λ : V → Prop) (B : V → V → U) (q : V → U)
    (hB : IsBimult B)
    (hq : ∀ l₁ l₂, Λ l₁ → Λ l₂ → q (l₁ + l₂) = q l₁ * q l₂ * B l₂ l₁) :
    (∀ c₁ c₂ x₁ x₂ v,
      (c₂ * B (v + x₁) x₂) * (c₁ * B v x₁) =
        (thetaMul B (c₁, x₁) (c₂, x₂)).1 * B v (thetaMul B (c₁, x₁) (c₂, x₂)).2) ∧
    (∀ g₁ g₂ g₃, thetaMul B (thetaMul B g₁ g₂) g₃ = thetaMul B g₁ (thetaMul B g₂ g₃)) ∧
    (∀ g, thetaMul B (1, 0) g = g ∧ thetaMul B g (1, 0) = g) ∧
    (∀ g, thetaMul B g (thetaInv B g) = (1, 0) ∧ thetaMul B (thetaInv B g) g = (1, 0)) ∧
    (∀ l₁ l₂, Λ l₁ → Λ l₂ →
      thetaMul B (q l₁, l₁) (q l₂, l₂) = (q (l₁ + l₂), l₁ + l₂)) ∧
    (∀ l c x, Λ l → inKernelLattice Λ B x →
      thetaMul B (q l, l) (c, x) = thetaMul B (c, x) (q l, l)) ∧
    (∀ c₁ c₂ x y, thetaComm B (c₁, x) (c₂, y) = (altForm B x y, 0)) ∧
    (∀ x y l₁ l₂, inKernelLattice Λ B x → inKernelLattice Λ B y → Λ l₁ → Λ l₂ →
      altForm B (x + l₁) (y + l₂) = altForm B x y) ∧
    (∀ x y, altForm B x x = 1 ∧ altForm B y x = (altForm B x y)⁻¹) ∧
    (∀ x₁ x₂ y, altForm B (x₁ + x₂) y = altForm B x₁ y * altForm B x₂ y) ∧
    (∀ x y₁ y₂, altForm B x (y₁ + y₂) = altForm B x y₁ * altForm B x y₂) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c₁ c₂ x₁ x₂ v
    unfold thetaMul
    dsimp only
    rw [hB.1 v x₁ x₂, hB.2 v x₁ x₂]
    ac_rfl
  · intro g₁ g₂ g₃
    unfold thetaMul
    apply Prod.ext
    · dsimp only
      rw [hB.1 g₁.2 g₂.2 g₃.2, hB.2 g₁.2 g₂.2 g₃.2]
      ac_rfl
    · dsimp only
      exact add_assoc g₁.2 g₂.2 g₃.2
  · intro g
    constructor
    · unfold thetaMul
      apply Prod.ext
      · dsimp only; rw [one_mul, bimult_zero_left hB, mul_one]
      · dsimp only; exact zero_add g.2
    · unfold thetaMul
      apply Prod.ext
      · dsimp only; rw [mul_one, bimult_zero_right hB, mul_one]
      · dsimp only; exact add_zero g.2
  · intro g
    constructor
    · unfold thetaMul thetaInv
      apply Prod.ext
      · dsimp only
        rw [bimult_neg_right hB, ← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel]
      · dsimp only; exact add_neg_cancel g.2
    · unfold thetaMul thetaInv
      apply Prod.ext
      · dsimp only
        rw [bimult_neg_left hB, mul_assoc g.1⁻¹, mul_comm (B g.2 g.2), ← mul_assoc g.1⁻¹,
          inv_mul_cancel, one_mul, mul_inv_cancel]
      · dsimp only; exact neg_add_cancel g.2
  · intro l₁ l₂ hl₁ hl₂
    unfold thetaMul
    apply Prod.ext
    · dsimp only
      have heq : B l₁ l₂ = B l₂ l₁ := (altForm_eq_one_iff B l₁ l₂).mp (riemann_integrality hq hl₁ hl₂)
      rw [heq, ← hq l₁ l₂ hl₁ hl₂]
    · rfl
  · intro l c x hl hx
    unfold thetaMul
    apply Prod.ext
    · dsimp only
      have heq : B x l = B l x := (altForm_eq_one_iff B x l).mp (hx l hl)
      rw [heq, mul_comm (q l) c]
    · dsimp only; exact add_comm l x
  · intro c₁ c₂ x y
    exact thetaComm_eq hB c₁ c₂ x y
  · intro x y l₁ l₂ hx hy hl₁ hl₂
    rw [altForm_add_left hB, altForm_add_right hB, altForm_add_right hB]
    have h1 : altForm B x l₂ = 1 := hx l₂ hl₂
    have h2 : altForm B l₁ y = 1 := by rw [altForm_swap, hy l₁ hl₁, inv_one]
    have h3 : altForm B l₁ l₂ = 1 := riemann_integrality hq hl₁ hl₂
    rw [h1, h2, h3, mul_one, mul_one, mul_one]
  · intro x y
    exact ⟨altForm_self B x, altForm_swap B x y⟩
  · intro x₁ x₂ y
    exact altForm_add_left hB x₁ x₂ y
  · intro x y₁ y₂
    exact altForm_add_right hB x y₁ y₂

/-! ### Part 3: Coincidence of Cartier duality e_{λ_L} with commutator pairing e_L -/

private lemma cartierDescent_eq_altForm {V : Type} [AddCommGroup V] {U : Type} [CommGroup U]
    {B : V → V → U} (hB : IsBimult B) (c : U) (x y v : V) :
    cartierDescent B (fun w => c * B w y) x y v = altForm B x y := by
  unfold cartierDescent altForm
  dsimp only
  rw [hB.1 v x y, mul_inv, mul_inv]
  have h1 : c * (B v y * B x y) * ((B y x)⁻¹ * (c⁻¹ * (B v y)⁻¹)) =
      (c * c⁻¹) * (B v y * (B v y)⁻¹) * (B x y * (B y x)⁻¹) := by
    ac_rfl
  rw [h1, mul_inv_cancel, mul_inv_cancel, one_mul, one_mul]

private lemma part3 (V : Type) [AddCommGroup V] (U : Type) [CommGroup U]
    (Λ : V → Prop) (B : V → V → U) (hB : IsBimult B) :
    (∀ y, inKernelLattice Λ B y →
      IsBundleIso Λ (fun _ _ => 1) (fun l _ => B y l) (fun v => B v y) ∧
      ∀ c x v,
        cartierDescent B (fun w => c * B w y) x y v = (thetaComm B (1, x) (1, y)).1 ∧
        cartierDescent B (fun w => c * B w y) x y v = altForm B x y) ∧
    (∀ x₁ x₂,
      (∀ y, inKernelLattice Λ B y →
        cartierDescent B (fun v => B v y) x₁ y 0 = cartierDescent B (fun v => B v y) x₂ y 0) ↔
      (∀ y, inKernelLattice Λ B y →
        (thetaComm B (1, x₁) (1, y)).1 = (thetaComm B (1, x₂) (1, y)).1)) ∧
    (∀ x,
      (∀ y, inKernelLattice Λ B y → cartierDescent B (fun v => B v y) x y 0 = 1) ↔
      (∀ g₂ : U × V, inKernelLattice Λ B g₂.2 → thetaComm B (1, x) g₂ = (1, 0))) ∧
    (∀ (n : ℕ),
      IsBimult (fun v w => (B v w) ^ n) ∧
      ∀ x y, altForm (fun v w => (B v w) ^ n) x y = (altForm B x y) ^ n) := by
  have hcd1 : ∀ x y, cartierDescent B (fun v => B v y) x y 0 = altForm B x y := by
    intro x y
    have h := cartierDescent_eq_altForm hB 1 x y 0
    simpa only [one_mul] using h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y hy
    refine ⟨?_, ?_⟩
    · intro l v hl
      have hyl : B y l = B l y := (altForm_eq_one_iff B y l).mp (hy l hl)
      dsimp only
      rw [hB.1 v l y, mul_one, hyl, mul_comm (B l y) (B v y)]
    · intro c x v
      rw [cartierDescent_eq_altForm hB c x y v, thetaComm_eq hB 1 1 x y]
      exact ⟨rfl, rfl⟩
  · intro x₁ x₂
    constructor
    · intro h y hy
      rw [thetaComm_eq hB, thetaComm_eq hB]
      have hy' := h y hy
      rw [hcd1 x₁ y, hcd1 x₂ y] at hy'
      exact hy'
    · intro h y hy
      rw [hcd1 x₁ y, hcd1 x₂ y]
      have hy' := h y hy
      rw [thetaComm_eq hB, thetaComm_eq hB] at hy'
      exact hy'
  · intro x
    constructor
    · intro h g₂ hg₂
      rw [show g₂ = (g₂.1, g₂.2) from rfl, thetaComm_eq hB]
      have hy := h g₂.2 hg₂
      rw [hcd1 x g₂.2] at hy
      rw [hy]
    · intro h y hy
      rw [hcd1 x y]
      have h' := h (1, y) hy
      rw [thetaComm_eq hB] at h'
      exact congrArg Prod.fst h'
  · intro n
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro v₁ v₂ w; dsimp only; rw [hB.1 v₁ v₂ w, mul_pow]
    · intro v w₁ w₂; dsimp only; rw [hB.2 v w₁ w₂, mul_pow]
    · intro x y; unfold altForm; rw [mul_pow, inv_pow]

/-! ### Part 4: Explicit non-degenerate polarization of type d on ℤ × ℤ -/

private lemma natCast_zmod_self (n : ℕ) : ((n + 1 : ℕ) : ZMod (n + 1)) = 0 := by
  apply Fin.ext
  exact Nat.mod_self (n + 1)

private lemma intCast_zmod_eq_zero_iff_dvd (d : ℕ) (k : ℤ) :
    ((k : ZMod d) = 0) ↔ (d : ℤ) ∣ k := by
  cases d with
  | zero =>
    change k = 0 ↔ (0 : ℤ) ∣ k
    exact zero_dvd_iff.symm
  | succ n =>
    have hpos : (0 : ℤ) < ((n + 1 : ℕ) : ℤ) := by omega
    constructor
    · intro h
      have hnn : 0 ≤ k % ((n + 1 : ℕ) : ℤ) := Int.emod_nonneg k (ne_of_gt hpos)
      have hlt_z : k % ((n + 1 : ℕ) : ℤ) < ((n + 1 : ℕ) : ℤ) := Int.emod_lt_of_pos k hpos
      let r : ℕ := (k % ((n + 1 : ℕ) : ℤ)).toNat
      have hr_eq : (r : ℤ) = k % ((n + 1 : ℕ) : ℤ) := Int.toNat_of_nonneg hnn
      have hr_lt : r < n + 1 := by omega
      have hdecomp : k = ((n + 1 : ℕ) : ℤ) * (k / ((n + 1 : ℕ) : ℤ)) + (r : ℤ) := by
        rw [hr_eq]
        exact (Int.mul_ediv_add_emod k ((n + 1 : ℕ) : ℤ)).symm
      have hr0 : ((r : ℕ) : ZMod (n + 1)) = 0 := by
        have hk : (k : ZMod (n + 1)) = ((r : ℕ) : ZMod (n + 1)) := by
          conv_lhs => rw [hdecomp]
          rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
            natCast_zmod_self n, zero_mul, zero_add]
        rw [← hk, h]
      have hval : r % (n + 1) = 0 := by
        have := congrArg Fin.val hr0
        exact this
      rw [Nat.mod_eq_of_lt hr_lt] at hval
      have hmod0 : k % ((n + 1 : ℕ) : ℤ) = 0 := by rw [← hr_eq, hval]; rfl
      exact Int.dvd_of_emod_eq_zero hmod0
    · intro ⟨m, hm⟩
      rw [hm, Int.cast_mul, Int.cast_natCast, natCast_zmod_self n, zero_mul]

private def liftZMod : (d : ℕ) → ZMod d → ℤ
  | 0, z => z
  | _ + 1, z => (z.val : ℤ)

private lemma intCast_liftZMod (d : ℕ) (z : ZMod d) :
    ((liftZMod d z : ℤ) : ZMod d) = z := by
  cases d with
  | zero => rfl
  | succ n =>
    unfold liftZMod
    rw [Int.cast_natCast]
    apply Fin.ext
    exact Nat.mod_eq_of_lt z.isLt

private lemma add_hom_int_mul {A : Type} [AddCommGroup A]
    (f : ℤ × ℤ → A) (hf : ∀ v w, f (v + w) = f v + f w) :
    (∀ n : ℤ, f (n, 0) = n • f (1, 0)) ∧ (∀ m : ℤ, f (0, m) = m • f (0, 1)) := by
  have hf0 : f (0, 0) = 0 := by
    have h := hf (0, 0) (0, 0)
    have h0 : ((0, 0) : ℤ × ℤ) + (0, 0) = (0, 0) := rfl
    rw [h0] at h
    exact add_left_cancel (by rw [add_zero]; exact h.symm)
  have hfneg : ∀ v, f (-v) = -f v := by
    intro v
    have h := hf (-v) v
    rw [neg_add_cancel] at h
    have h0 : (0 : ℤ × ℤ) = (0, 0) := rfl
    rw [h0, hf0] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  constructor
  · intro n
    refine Int.induction_on n ?_ ?_ ?_
    · rw [zero_zsmul]; exact hf0
    · intro k ih
      have hsplit : (((k : ℤ) + 1, (0 : ℤ)) : ℤ × ℤ) = ((k : ℤ), 0) + (1, 0) := by
        apply Prod.ext <;> simp
      rw [hsplit, hf, ih, add_zsmul, one_zsmul]
    · intro k ih
      have hsplit : (-(k : ℤ) - 1, (0 : ℤ)) = (-(k : ℤ), 0) + -((1, 0) : ℤ × ℤ) := by
        apply Prod.ext <;> (dsimp; try omega)
      rw [hsplit, hf, ih, hfneg, show -(k : ℤ) - 1 = -(k : ℤ) + (-1) by omega,
        add_zsmul, neg_one_zsmul]
  · intro m
    refine Int.induction_on m ?_ ?_ ?_
    · rw [zero_zsmul]; exact hf0
    · intro k ih
      have hsplit : (((0 : ℤ), (k : ℤ) + 1) : ℤ × ℤ) = (0, (k : ℤ)) + (0, 1) := by
        apply Prod.ext <;> simp
      rw [hsplit, hf, ih, add_zsmul, one_zsmul]
    · intro k ih
      have hsplit : ((0 : ℤ), -(k : ℤ) - 1) = (0, -(k : ℤ)) + -((0, 1) : ℤ × ℤ) := by
        apply Prod.ext <;> (dsimp; try omega)
      rw [hsplit, hf, ih, hfneg, show -(k : ℤ) - 1 = -(k : ℤ) + (-1) by omega,
        add_zsmul, neg_one_zsmul]

private lemma zsmul_eq_mul_zmod (d : ℕ) (k : ℤ) (z : ZMod d) :
    k • z = (k : ZMod d) * z := by
  refine Int.induction_on k ?_ ?_ ?_
  · rw [zero_zsmul, Int.cast_zero, zero_mul]
  · intro n ih
    rw [add_zsmul, one_zsmul, ih, Int.cast_add, Int.cast_one, add_mul, one_mul]
  · intro n ih
    rw [show -(n : ℤ) - 1 = -(n : ℤ) + (-1) by omega, add_zsmul, neg_one_zsmul, ih,
      Int.cast_add, Int.cast_neg, Int.cast_neg, Int.cast_one, add_mul, neg_one_mul]

private lemma part4 (d : ℕ) :
    let Λd : ℤ × ℤ → Prop := fun v => (d : ℤ) ∣ v.1 ∧ (d : ℤ) ∣ v.2
    IsLattice Λd ∧
    IsBimult (stdB d) ∧
    (∀ l₁ l₂, Λd l₁ → Λd l₂ →
      (1 : Multiplicative (ZMod d)) = 1 * 1 * stdB d l₂ l₁) ∧
    (∀ x, inKernelLattice Λd (stdB d) x) ∧
    (∀ x, (∀ y, cartierDescent (stdB d) (fun v => stdB d v y) x y (0, 0) = 1) ↔ Λd x) ∧
    (∀ x, (∀ y, (thetaComm (stdB d) (1, x) (1, y)).1 = 1) ↔ Λd x) ∧
    (∀ χ : ℤ × ℤ → Multiplicative (ZMod d),
      (∀ v w, χ (v + w) = χ v * χ w) →
      ∃ x : ℤ × ℤ, ∀ y : ℤ × ℤ,
        cartierDescent (stdB d) (fun v => stdB d v y) x y (0, 0) = χ y ∧
        (thetaComm (stdB d) (1, x) (1, y)).1 = χ y) := by
  intro Λd
  have hB : IsBimult (stdB d) := by
    constructor
    · intro v₁ v₂ w
      unfold stdB
      rw [← ofAdd_add]
      congr 1
      change (((v₁.1 + v₂.1) * w.2 : ℤ) : ZMod d) = ((v₁.1 * w.2 : ℤ) : ZMod d) + ((v₂.1 * w.2 : ℤ) : ZMod d)
      rw [add_mul, Int.cast_add]
    · intro v w₁ w₂
      unfold stdB
      rw [← ofAdd_add]
      congr 1
      change ((v.1 * (w₁.2 + w₂.2) : ℤ) : ZMod d) = ((v.1 * w₁.2 : ℤ) : ZMod d) + ((v.1 * w₂.2 : ℤ) : ZMod d)
      rw [mul_add, Int.cast_add]
  have halt : ∀ x y : ℤ × ℤ,
      altForm (stdB d) x y = Multiplicative.ofAdd (((x.1 * y.2 - y.1 * x.2 : ℤ) : ZMod d)) := by
    intro x y
    unfold altForm stdB
    rw [← ofAdd_neg, ← ofAdd_add, ← sub_eq_add_neg, Int.cast_sub]
  have hcd : ∀ x y : ℤ × ℤ,
      cartierDescent (stdB d) (fun v => stdB d v y) x y (0, 0) = altForm (stdB d) x y := by
    intro x y
    have h := cartierDescent_eq_altForm hB 1 x y (0, 0)
    simpa only [one_mul] using h
  have htc : ∀ x y : ℤ × ℤ,
      (thetaComm (stdB d) (1, x) (1, y)).1 = altForm (stdB d) x y := by
    intro x y
    rw [thetaComm_eq hB]
  have hnd : ∀ x : ℤ × ℤ, (∀ y : ℤ × ℤ, altForm (stdB d) x y = 1) ↔ Λd x := by
    intro x
    constructor
    · intro h
      have h1 := h (0, 1)
      have h2 := h (1, 0)
      rw [halt] at h1 h2
      have hz1 : ((x.1 : ℤ) : ZMod d) = 0 := by
        have := congrArg Multiplicative.toAdd h1
        simpa using this
      have hz2 : ((-x.2 : ℤ) : ZMod d) = 0 := by
        have := congrArg Multiplicative.toAdd h2
        simpa using this
      have hd1 : (d : ℤ) ∣ x.1 := (intCast_zmod_eq_zero_iff_dvd d x.1).mp hz1
      have hd2 : (d : ℤ) ∣ x.2 := by
        have hneg : (d : ℤ) ∣ -x.2 := (intCast_zmod_eq_zero_iff_dvd d (-x.2)).mp hz2
        exact Int.dvd_neg.mp hneg
      exact ⟨hd1, hd2⟩
    · intro ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩ y
      rw [halt]
      have hz : ((x.1 * y.2 - y.1 * x.2 : ℤ) : ZMod d) = 0 := by
        apply (intCast_zmod_eq_zero_iff_dvd d _).mpr
        refine ⟨k₁ * y.2 - y.1 * k₂, ?_⟩
        rw [hk₁, hk₂, mul_sub, mul_assoc, mul_left_comm (d : ℤ) y.1 k₂]
      rw [hz]; rfl
  refine ⟨?_, hB, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨dvd_zero _, dvd_zero _⟩, ?_, ?_⟩
    · intro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
      exact ⟨Int.dvd_add hx1 hy1, Int.dvd_add hx2 hy2⟩
    · intro x ⟨hx1, hx2⟩
      exact ⟨Int.dvd_neg.mpr hx1, Int.dvd_neg.mpr hx2⟩
  · intro l₁ l₂ ⟨_, ⟨k₂, hk₂⟩⟩ ⟨⟨k₁, hk₁⟩, _⟩
    unfold stdB
    rw [one_mul, one_mul]
    have hz : ((l₂.1 * l₁.2 : ℤ) : ZMod d) = 0 := by
      apply (intCast_zmod_eq_zero_iff_dvd d _).mpr
      refine ⟨k₁ * ((d : ℤ) * k₂), ?_⟩
      rw [hk₁, hk₂, mul_assoc]
    rw [hz]; rfl
  · intro x l ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
    rw [halt]
    have hz : ((x.1 * l.2 - l.1 * x.2 : ℤ) : ZMod d) = 0 := by
      apply (intCast_zmod_eq_zero_iff_dvd d _).mpr
      refine ⟨x.1 * k₂ - k₁ * x.2, ?_⟩
      rw [hk₁, hk₂, mul_sub, mul_left_comm (d : ℤ) x.1 k₂, mul_assoc]
    rw [hz]; rfl
  · intro x
    simp_rw [hcd]
    exact hnd x
  · intro x
    simp_rw [htc]
    exact hnd x
  · intro χ hχ
    let f : ℤ × ℤ → ZMod d := fun v => Multiplicative.toAdd (χ v)
    have hf : ∀ v w, f (v + w) = f v + f w := by
      intro v w
      change Multiplicative.toAdd (χ (v + w)) = Multiplicative.toAdd (χ v) + Multiplicative.toAdd (χ w)
      rw [hχ v w, toAdd_mul]
    have ⟨hf1, hf2⟩ := add_hom_int_mul f hf
    let a : ℤ := liftZMod d (f (1, 0))
    let b : ℤ := liftZMod d (f (0, 1))
    refine ⟨(b, -a), fun y => ?_⟩
    have heq : altForm (stdB d) (b, -a) y = χ y := by
      rw [halt]
      have hdecomp : y = (y.1, 0) + (0, y.2) := by
        apply Prod.ext <;> simp
      have hfy : f y = ((b * y.2 - y.1 * (-a) : ℤ) : ZMod d) := by
        conv_lhs => rw [hdecomp]
        rw [hf, hf1 y.1, hf2 y.2]
        have ha : ((a : ℤ) : ZMod d) = f (1, 0) := intCast_liftZMod d (f (1, 0))
        have hb : ((b : ℤ) : ZMod d) = f (0, 1) := intCast_liftZMod d (f (0, 1))
        rw [Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_neg, ha, hb,
          mul_neg, sub_neg_eq_add, zsmul_eq_mul_zmod d, zsmul_eq_mul_zmod d, mul_comm (f (0, 1)),
          add_comm]
      rw [← hfy]
      rfl
    rw [hcd, htc]
    exact ⟨heq, heq⟩

end OMA.S_mo_422316_Proof

theorem OMA.solution : type_of% @OMA.S_mo_422316.main :=
  ⟨OMA.S_mo_422316_Proof.part1,
   OMA.S_mo_422316_Proof.part2,
   OMA.S_mo_422316_Proof.part3,
   OMA.S_mo_422316_Proof.part4⟩
