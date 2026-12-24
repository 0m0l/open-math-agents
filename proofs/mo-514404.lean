import OMAStatements.S_mo_514404
import Mathlib

/-!
# Disproof of mo-514404: corners of amenable Banach algebras need not be amenable

Source: https://mathoverflow.net/questions/514404
Credit: @Andyi955

We construct an amenable complex Banach algebra `A` and an idempotent `p ∈ A` such that the corner
subalgebra `pAp` is not amenable.
-/

namespace OMA.Disproof_mo_514404

open OMA.S_mo_514404

noncomputable section

/-! ### Section 1: The finite groups `Γ n = (ℤ / 2^(n+1) ℤ) ⋊ (ℤ / 2^(n+1) ℤ)ˣ` -/

abbrev modPow (n : ℕ) : ℕ := 2 ^ (n + 1)

instance instNeZeroModPow (n : ℕ) : NeZero (modPow n) :=
  ⟨pow_ne_zero (n + 1) (by decide)⟩

lemma modPow_succ (n : ℕ) : modPow (n + 1) = 2 * modPow n := by
  simp [modPow, pow_succ, mul_comm]

lemma modPow_dvd_succ (n : ℕ) : modPow n ∣ modPow (n + 1) := by
  rw [modPow_succ]; exact dvd_mul_left _ _

lemma two_dvd_modPow (n : ℕ) : 2 ∣ modPow n :=
  dvd_pow_self 2 (Nat.succ_ne_zero n)

/-- The finite semidirect product `(ℤ / 2^(n+1) ℤ) ⋊ (ℤ / 2^(n+1) ℤ)ˣ`. -/
structure Γ (n : ℕ) where
  x : ZMod (modPow n)
  u : (ZMod (modPow n))ˣ
  deriving DecidableEq

lemma Γ.ext {n : ℕ} {g h : Γ n} (hx : g.x = h.x) (hu : g.u = h.u) : g = h := by
  cases g; cases h; cases hx; cases hu; rfl

def Γ.equivProd (n : ℕ) : Γ n ≃ ZMod (modPow n) × (ZMod (modPow n))ˣ where
  toFun g := (g.x, g.u)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (n : ℕ) : Fintype (Γ n) :=
  Fintype.ofEquiv _ (Γ.equivProd n).symm

instance (n : ℕ) : Group (Γ n) where
  one := ⟨0, 1⟩
  mul g h := ⟨g.x + (g.u : ZMod (modPow n)) * h.x, g.u * h.u⟩
  inv g := ⟨-((g.u⁻¹ : (ZMod (modPow n))ˣ) : ZMod (modPow n)) * g.x, g.u⁻¹⟩
  mul_assoc a b c := by
    apply Γ.ext
    · change a.x + (a.u : ZMod (modPow n)) * b.x + ((a.u * b.u : (ZMod (modPow n))ˣ) : ZMod (modPow n)) * c.x =
          a.x + (a.u : ZMod (modPow n)) * (b.x + (b.u : ZMod (modPow n)) * c.x)
      push_cast; ring
    · exact mul_assoc a.u b.u c.u
  one_mul a := by
    apply Γ.ext
    · change (0 : ZMod (modPow n)) + ((1 : (ZMod (modPow n))ˣ) : ZMod (modPow n)) * a.x = a.x
      simp
    · exact one_mul a.u
  mul_one a := by
    apply Γ.ext
    · change a.x + (a.u : ZMod (modPow n)) * 0 = a.x
      simp
    · exact mul_one a.u
  inv_mul_cancel a := by
    apply Γ.ext
    · change -((a.u⁻¹ : (ZMod (modPow n))ˣ) : ZMod (modPow n)) * a.x +
          ((a.u⁻¹ : (ZMod (modPow n))ˣ) : ZMod (modPow n)) * a.x = 0
      ring
    · exact inv_mul_cancel a.u

@[simp] lemma Γ.one_x (n : ℕ) : (1 : Γ n).x = 0 := rfl
@[simp] lemma Γ.one_u (n : ℕ) : (1 : Γ n).u = 1 := rfl
@[simp] lemma Γ.mul_x {n : ℕ} (g h : Γ n) : (g * h).x = g.x + (g.u : ZMod (modPow n)) * h.x := rfl
@[simp] lemma Γ.mul_u {n : ℕ} (g h : Γ n) : (g * h).u = g.u * h.u := rfl
@[simp] lemma Γ.inv_x {n : ℕ} (g : Γ n) :
    (g⁻¹).x = -((g.u⁻¹ : (ZMod (modPow n))ˣ) : ZMod (modPow n)) * g.x := rfl
@[simp] lemma Γ.inv_u {n : ℕ} (g : Γ n) : (g⁻¹).u = g.u⁻¹ := rfl

/-! ### Section 2: Finite group algebras `Alg n = ℓ¹(Γ n)` -/

/-- The finite-dimensional `ℓ¹` group algebra `ℓ¹(Γ n)`. -/
structure Alg (n : ℕ) where
  toFun : Γ n → ℂ

namespace Alg

lemma ext {n : ℕ} {f h : Alg n} (heq : ∀ g, f.toFun g = h.toFun g) : f = h := by
  cases f; cases h; congr; funext g; exact heq g

instance (n : ℕ) : AddCommGroup (Alg n) where
  zero := ⟨0⟩
  add f h := ⟨f.toFun + h.toFun⟩
  neg f := ⟨-f.toFun⟩
  sub f h := ⟨f.toFun - h.toFun⟩
  add_assoc a b c := ext fun g => add_assoc _ _ _
  zero_add a := ext fun g => zero_add _
  add_zero a := ext fun g => add_zero _
  nsmul := fun k f => ⟨k • f.toFun⟩
  nsmul_zero a := ext fun g => zero_nsmul _
  nsmul_succ k a := ext fun g => succ_nsmul _ _
  zsmul := fun k f => ⟨fun g => (k : ℂ) * f.toFun g⟩
  zsmul_zero' a := ext fun g => by change ((0 : ℤ) : ℂ) * a.toFun g = 0; simp
  zsmul_succ' k a := ext fun g => by
    change (((k.succ : ℕ) : ℤ) : ℂ) * a.toFun g = (((k : ℕ) : ℤ) : ℂ) * a.toFun g + a.toFun g
    push_cast; ring
  zsmul_neg' k a := ext fun g => by
    change ((Int.negSucc k : ℤ) : ℂ) * a.toFun g = -((((k.succ : ℕ) : ℤ) : ℂ) * a.toFun g)
    rw [Int.cast_negSucc, Int.cast_natCast, Nat.cast_succ]; ring
  neg_add_cancel a := ext fun g => neg_add_cancel _
  add_comm a b := ext fun g => add_comm _ _
  sub_eq_add_neg a b := ext fun g => sub_eq_add_neg _ _

@[simp] lemma zero_apply (n : ℕ) (g : Γ n) : (0 : Alg n).toFun g = 0 := rfl
@[simp] lemma add_apply {n : ℕ} (f h : Alg n) (g : Γ n) : (f + h).toFun g = f.toFun g + h.toFun g := rfl
@[simp] lemma neg_apply {n : ℕ} (f : Alg n) (g : Γ n) : (-f).toFun g = -f.toFun g := rfl
@[simp] lemma sub_apply {n : ℕ} (f h : Alg n) (g : Γ n) : (f - h).toFun g = f.toFun g - h.toFun g := rfl

instance (n : ℕ) : NonUnitalRing (Alg n) :=
  { (inferInstance : AddCommGroup (Alg n)) with
    mul := fun f h => ⟨fun g => ∑ s : Γ n, f.toFun s * h.toFun (s⁻¹ * g)⟩
    left_distrib := fun a b c => ext fun g => by
      change ∑ s : Γ n, a.toFun s * (b.toFun (s⁻¹ * g) + c.toFun (s⁻¹ * g)) =
        (∑ s : Γ n, a.toFun s * b.toFun (s⁻¹ * g)) + ∑ s : Γ n, a.toFun s * c.toFun (s⁻¹ * g)
      simp [mul_add, Finset.sum_add_distrib]
    right_distrib := fun a b c => ext fun g => by
      change ∑ s : Γ n, (a.toFun s + b.toFun s) * c.toFun (s⁻¹ * g) =
        (∑ s : Γ n, a.toFun s * c.toFun (s⁻¹ * g)) + ∑ s : Γ n, b.toFun s * c.toFun (s⁻¹ * g)
      simp [add_mul, Finset.sum_add_distrib]
    zero_mul := fun a => ext fun g => by
      change ∑ s : Γ n, (0 : ℂ) * a.toFun (s⁻¹ * g) = 0; simp
    mul_zero := fun a => ext fun g => by
      change ∑ s : Γ n, a.toFun s * (0 : ℂ) = 0; simp
    mul_assoc := fun a b c => ext fun g => by
      change ∑ s : Γ n, (∑ t : Γ n, a.toFun t * b.toFun (t⁻¹ * s)) * c.toFun (s⁻¹ * g) =
        ∑ t : Γ n, a.toFun t * ∑ u : Γ n, b.toFun u * c.toFun (u⁻¹ * (t⁻¹ * g))
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      refine Fintype.sum_equiv (Equiv.mulLeft t⁻¹) _ _ fun s => ?_
      simp [mul_assoc] }

lemma mul_apply {n : ℕ} (f h : Alg n) (g : Γ n) :
    (f * h).toFun g = ∑ s : Γ n, f.toFun s * h.toFun (s⁻¹ * g) := rfl

instance (n : ℕ) : Module ℂ (Alg n) where
  smul c f := ⟨c • f.toFun⟩
  one_smul _ := ext fun _ => one_mul _
  mul_smul _ _ _ := ext fun _ => mul_assoc _ _ _
  smul_zero _ := ext fun _ => mul_zero _
  smul_add _ _ _ := ext fun _ => mul_add _ _ _
  add_smul _ _ _ := ext fun _ => add_mul _ _ _
  zero_smul _ := ext fun _ => zero_mul _

@[simp] lemma smul_apply {n : ℕ} (c : ℂ) (f : Alg n) (g : Γ n) : (c • f).toFun g = c * f.toFun g := rfl

def addGroupNorm (n : ℕ) : AddGroupNorm (Alg n) where
  toFun f := ∑ g : Γ n, ‖f.toFun g‖
  map_zero' := by simp
  add_le' f h := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun g _ => norm_add_le _ _
  neg' f := by simp
  eq_zero_of_map_eq_zero' f hf := by
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => norm_nonneg _)] at hf
    exact ext fun g => norm_eq_zero.mp (hf g (Finset.mem_univ g))

instance (n : ℕ) : NormedAddCommGroup (Alg n) :=
  (addGroupNorm n).toNormedAddCommGroup

lemma norm_def {n : ℕ} (f : Alg n) : ‖f‖ = ∑ g : Γ n, ‖f.toFun g‖ := rfl

instance (n : ℕ) : NormedSpace ℂ (Alg n) where
  norm_smul_le c f := by
    simp only [norm_def, smul_apply, norm_mul, ← Finset.mul_sum]
    exact le_rfl

instance (n : ℕ) : IsScalarTower ℂ (Alg n) (Alg n) where
  smul_assoc c a b := ext fun g => by
    simp [mul_apply, Finset.mul_sum, mul_assoc]

instance (n : ℕ) : SMulCommClass ℂ (Alg n) (Alg n) where
  smul_comm c a b := ext fun g => by
    simp [mul_apply, Finset.mul_sum]; congr 1; ext s; ring

instance (n : ℕ) : NonUnitalNormedRing (Alg n) :=
  { (inferInstance : NonUnitalRing (Alg n)),
    (inferInstance : NormedAddCommGroup (Alg n)) with
    norm_mul_le := fun a b => by
      calc ‖a * b‖ = ∑ g : Γ n, ‖∑ s : Γ n, a.toFun s * b.toFun (s⁻¹ * g)‖ := rfl
        _ ≤ ∑ g : Γ n, ∑ s : Γ n, ‖a.toFun s‖ * ‖b.toFun (s⁻¹ * g)‖ := by
            refine Finset.sum_le_sum fun g _ => ?_
            calc ‖∑ s : Γ n, a.toFun s * b.toFun (s⁻¹ * g)‖
                ≤ ∑ s : Γ n, ‖a.toFun s * b.toFun (s⁻¹ * g)‖ := norm_sum_le _ _
              _ = ∑ s : Γ n, ‖a.toFun s‖ * ‖b.toFun (s⁻¹ * g)‖ := by simp
        _ = ∑ s : Γ n, ‖a.toFun s‖ * ∑ g : Γ n, ‖b.toFun (s⁻¹ * g)‖ := by
            rw [Finset.sum_comm]; simp [Finset.mul_sum]
        _ = ∑ s : Γ n, ‖a.toFun s‖ * ∑ t : Γ n, ‖b.toFun t‖ := by
            refine Finset.sum_congr rfl fun s _ => congrArg (‖a.toFun s‖ * ·) ?_
            exact Fintype.sum_equiv (Equiv.mulLeft s⁻¹) _ _ fun _ => rfl
        _ = ‖a‖ * ‖b‖ := by rw [← Finset.sum_mul]; rfl }

/-- Standard point-mass basis element `δ_g ∈ ℓ¹(Γ n)`. -/
def δ (n : ℕ) (g : Γ n) : Alg n :=
  ⟨fun s => if s = g then 1 else 0⟩

@[simp] lemma δ_apply (n : ℕ) (g s : Γ n) : (δ n g).toFun s = if s = g then 1 else 0 := rfl

lemma norm_δ (n : ℕ) (g : Γ n) : ‖δ n g‖ = 1 := by
  simp [norm_def, δ, apply_ite]

lemma δ_mul_δ {n : ℕ} (g h : Γ n) : δ n g * δ n h = δ n (g * h) := ext fun s => by
  simp only [mul_apply, δ_apply]
  rw [Finset.sum_eq_single g]
  · simp only [↓reduceIte, one_mul]
    by_cases hs : s = g * h
    · subst hs; simp
    · have : g⁻¹ * s ≠ h := fun hh => hs (by rw [← hh, mul_inv_cancel_left])
      simp [hs, this]
  · intro t _ ht; simp [ht]
  · intro hg; exact absurd (Finset.mem_univ g) hg

lemma sum_apply {n : ℕ} {ι' : Type*} (S : Finset ι') (F : ι' → Alg n) (s : Γ n) :
    (∑ i ∈ S, F i).toFun s = ∑ i ∈ S, (F i).toFun s := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a S ha ih => simp [Finset.sum_cons, ih]

lemma eq_sum_δ {n : ℕ} (f : Alg n) : f = ∑ g : Γ n, f.toFun g • δ n g := ext fun s => by
  rw [sum_apply]; simp [δ_apply]

end Alg

/-! ### Section 3: Isometric algebra embeddings `step n : Alg n → Alg (n + 1)` -/

/-- The doubling map `ℤ / 2^(n+1) ℤ → ℤ / 2^(n+2) ℤ`. -/
def embX (n : ℕ) (x : ZMod (modPow n)) : ZMod (modPow (n + 1)) :=
  ((2 * x.val : ℕ) : ZMod (modPow (n + 1)))

lemma embX_val {n : ℕ} (x : ZMod (modPow n)) : (embX n x).val = 2 * x.val := by
  unfold embX
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
  rw [modPow_succ]
  exact Nat.mul_lt_mul_of_pos_left x.val_lt (by decide)

/-- Reduction homomorphism `(ℤ / 2^(n+2) ℤ)ˣ →* (ℤ / 2^(n+1) ℤ)ˣ`. -/
def projU (n : ℕ) : (ZMod (modPow (n + 1)))ˣ →* (ZMod (modPow n))ˣ :=
  Units.map (ZMod.castHom (modPow_dvd_succ n) (ZMod (modPow n)))

lemma castHom_val (n : ℕ) (a : ZMod (modPow (n + 1))) :
    (ZMod.castHom (modPow_dvd_succ n) (ZMod (modPow n)) a).val = a.val % modPow n := by
  conv_lhs => rw [← ZMod.natCast_zmod_val a]
  rw [map_natCast, ZMod.val_natCast]

lemma unit_val_odd {n : ℕ} (v : (ZMod (modPow n))ˣ) : (v : ZMod (modPow n)).val % 2 = 1 := by
  have hcop : Nat.Coprime (v : ZMod (modPow n)).val (modPow n) :=
    (ZMod.isUnit_iff_coprime _ _).mp (by simp)
  have h2 : Nat.Coprime (v : ZMod (modPow n)).val 2 :=
    hcop.coprime_dvd_right (two_dvd_modPow n)
  have : ¬ 2 ∣ (v : ZMod (modPow n)).val := fun hd => by
    have := Nat.dvd_gcd hd dvd_rfl
    rw [h2.gcd_eq_one] at this
    omega
  omega

/-- The subgroup of elements of `Γ (n + 1)` with even `x`-coordinate. -/
def isEvenX {n : ℕ} (g : Γ (n + 1)) : Prop := g.x.val % 2 = 0

instance {n : ℕ} (g : Γ (n + 1)) : Decidable (isEvenX g) :=
  inferInstanceAs (Decidable (g.x.val % 2 = 0))

lemma zmod_even_add {n : ℕ} {a b : ZMod (modPow (n + 1))}
    (ha : a.val % 2 = 0) (hb : b.val % 2 = 0) : (a + b).val % 2 = 0 := by
  rw [ZMod.val_add]
  have hdvd : 2 ∣ (a.val + b.val) % modPow (n + 1) := by
    rw [Nat.dvd_mod_iff (two_dvd_modPow (n + 1))]
    omega
  exact Nat.mod_eq_zero_of_dvd hdvd

lemma zmod_even_mul_right {n : ℕ} (a : ZMod (modPow (n + 1))) {b : ZMod (modPow (n + 1))}
    (hb : b.val % 2 = 0) : (a * b).val % 2 = 0 := by
  rw [ZMod.val_mul]
  have hdvd : 2 ∣ (a.val * b.val) % modPow (n + 1) := by
    rw [Nat.dvd_mod_iff (two_dvd_modPow (n + 1))]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hb) _
  exact Nat.mod_eq_zero_of_dvd hdvd

lemma isEvenX_one (n : ℕ) : isEvenX (1 : Γ (n + 1)) := by
  simp [isEvenX]

lemma isEvenX_mul {n : ℕ} {g h : Γ (n + 1)} (hg : isEvenX g) (hh : isEvenX h) :
    isEvenX (g * h) :=
  zmod_even_add hg (zmod_even_mul_right _ hh)

lemma isEvenX_inv {n : ℕ} {g : Γ (n + 1)} (hg : isEvenX g) : isEvenX g⁻¹ := by
  unfold isEvenX
  rw [Γ.inv_x, neg_mul]
  set y : ZMod (modPow (n + 1)) := ((g.u⁻¹ : (ZMod (modPow (n + 1)))ˣ) : ZMod (modPow (n + 1))) * g.x
  have hy : y.val % 2 = 0 := zmod_even_mul_right _ hg
  by_cases h0 : y = 0
  · simp [h0]
  · have hneg : (-y).val = modPow (n + 1) - y.val := by
      have : NeZero y := ⟨h0⟩
      exact ZMod.val_neg_of_ne_zero y
    have hmp : modPow (n + 1) = 2 * modPow n := modPow_succ n
    have hlt : y.val < 2 * modPow n := by rw [← hmp]; exact y.val_lt
    rw [hneg]
    omega

/-- Projection `πΓ n : {g : Γ (n + 1) // isEvenX g} → Γ n`. -/
def πΓ (n : ℕ) (g : Γ (n + 1)) : Γ n :=
  ⟨(g.x.val / 2 : ℕ), projU n g.u⟩

lemma πΓ_mul {n : ℕ} {g h : Γ (n + 1)} (hg : isEvenX g) (hh : isEvenX h) :
    πΓ n (g * h) = πΓ n g * πΓ n h := by
  have hx1 : g.x.val % 2 = 0 := hg
  have hx2 : h.x.val % 2 = 0 := hh
  have hgx_lt : g.x.val < 2 * modPow n := by rw [← modPow_succ]; exact g.x.val_lt
  have hhx_lt : h.x.val < 2 * modPow n := by rw [← modPow_succ]; exact h.x.val_lt
  apply Γ.ext
  · change (((g * h).x.val / 2 : ℕ) : ZMod (modPow n)) =
        ((g.x.val / 2 : ℕ) : ZMod (modPow n)) +
          ((projU n g.u : (ZMod (modPow n))ˣ) : ZMod (modPow n)) * ((h.x.val / 2 : ℕ) : ZMod (modPow n))
    apply ZMod.val_injective
    have hv : ((projU n g.u : (ZMod (modPow n))ˣ) : ZMod (modPow n)).val =
        (g.u : ZMod (modPow (n + 1))).val % modPow n := castHom_val n _
    rw [ZMod.val_natCast, ZMod.val_add, ZMod.val_mul, ZMod.val_natCast, ZMod.val_natCast, hv]
    have hgx_mul : (g * h).x.val =
        (g.x.val + (g.u : ZMod (modPow (n + 1))).val * h.x.val % (2 * modPow n)) % (2 * modPow n) := by
      have hraw : (g * h).x.val =
          (g.x.val + (g.u : ZMod (modPow (n + 1))).val * h.x.val % modPow (n + 1)) % modPow (n + 1) := by
        rw [Γ.mul_x, ZMod.val_add, ZMod.val_mul]
      have hmp : modPow (n + 1) = 2 * modPow n := modPow_succ n
      rw [hraw]
      exact congrArg (fun M => (g.x.val + (g.u : ZMod (modPow (n + 1))).val * h.x.val % M) % M) hmp
    rw [hgx_mul]
    set a := g.x.val / 2
    set b := h.x.val / 2
    set u := (g.u : ZMod (modPow (n + 1))).val
    have hga : g.x.val = 2 * a := by omega
    have hhb : h.x.val = 2 * b := by omega
    have ha_lt : a < modPow n := by omega
    have hb_lt : b < modPow n := by omega
    rw [hga, hhb, Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt]
    have h1 : (2 * a + u * (2 * b) % (2 * modPow n)) % (2 * modPow n) / 2 =
        (a + u * b) % modPow n := by
      have hmul : u * (2 * b) = 2 * (u * b) := by ring
      rw [hmul, Nat.mul_mod_mul_left, ← mul_add, Nat.mul_mod_mul_left,
        Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      simp [Nat.add_mod]
    rw [h1, Nat.mod_mod]
    simp [Nat.add_mod, Nat.mul_mod]
  · simp [πΓ]

lemma πΓ_inv {n : ℕ} {g : Γ (n + 1)} (hg : isEvenX g) :
    πΓ n g⁻¹ = (πΓ n g)⁻¹ := by
  have h1 : πΓ n (g⁻¹ * g) = πΓ n 1 := by simp
  rw [πΓ_mul (isEvenX_inv hg) hg] at h1
  have h2 : πΓ n 1 = 1 := by apply Γ.ext <;> simp [πΓ]
  rw [h2] at h1
  exact eq_inv_of_mul_eq_one_left h1

/-- Lift of a unit in `ZMod (modPow n)` to `ZMod (modPow (n + 1))` with a bit `b : Bool`. -/
def liftU (n : ℕ) (u : (ZMod (modPow n))ˣ) (b : Bool) : (ZMod (modPow (n + 1)))ˣ :=
  ZMod.unitOfCoprime (u.val.val + if b then modPow n else 0) (by
    have hodd : u.val.val % 2 = 1 := unit_val_odd u
    have hmod_even : (if b then modPow n else 0) % 2 = 0 := by
      cases b
      · simp
      · simp [modPow, pow_succ]
    have hsum_odd : (u.val.val + if b then modPow n else 0) % 2 = 1 := by omega
    have hcop2 : Nat.Coprime (u.val.val + if b then modPow n else 0) 2 := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
      omega
    exact hcop2.pow_right (n + 2))

lemma liftU_val (n : ℕ) (u : (ZMod (modPow n))ˣ) (b : Bool) :
    ((liftU n u b : (ZMod (modPow (n + 1)))ˣ) : ZMod (modPow (n + 1))).val =
      u.val.val + if b then modPow n else 0 := by
  unfold liftU
  rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt]
  have hlt := u.val.val_lt
  rw [modPow_succ]
  cases b <;> simp <;> omega

lemma projU_liftU (n : ℕ) (u : (ZMod (modPow n))ˣ) (b : Bool) :
    projU n (liftU n u b) = u := by
  apply Units.ext
  apply ZMod.val_injective
  rw [projU, Units.coe_map, MonoidHom.coe_coe, castHom_val, liftU_val]
  cases b
  · simp [Nat.mod_eq_of_lt u.val.val_lt]
  · simp [Nat.add_mod_right, Nat.mod_eq_of_lt u.val.val_lt]

/-- Explicit bijection `{g : Γ (n + 1) // isEvenX g} ≃ Γ n × Bool`. -/
def evenEquiv (n : ℕ) : { g : Γ (n + 1) // isEvenX g } ≃ Γ n × Bool where
  toFun g := (πΓ n g.1, decide (modPow n ≤ (g.1.u : ZMod (modPow (n + 1))).val))
  invFun p := ⟨⟨embX n p.1.x, liftU n p.1.u p.2⟩, by simp [isEvenX, embX_val]⟩
  left_inv g := by
    apply Subtype.ext
    apply Γ.ext
    · apply ZMod.val_injective
      have hx : g.1.x.val % 2 = 0 := g.2
      have hlt_raw : g.1.x.val < 2 * modPow n := by rw [← modPow_succ]; exact g.1.x.val_lt
      have hlt : g.1.x.val / 2 < modPow n := by omega
      simp only [embX_val, πΓ, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      omega
    · apply Units.ext
      apply ZMod.val_injective
      rw [liftU_val]
      simp only [πΓ, projU, Units.coe_map, MonoidHom.coe_coe, castHom_val]
      set v := (g.1.u : ZMod (modPow (n + 1))).val
      have hlt : v < 2 * modPow n := by rw [← modPow_succ]; exact (g.1.u : ZMod (modPow (n + 1))).val_lt
      change v % modPow n + (if decide (modPow n ≤ v) then modPow n else 0) = v
      by_cases hge : modPow n ≤ v
      · simp only [hge, decide_true, ↓reduceIte]
        have hmod : v % modPow n = v - modPow n := by
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
        omega
      · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
        exact Nat.mod_eq_of_lt (by omega)
  right_inv p := by
    rcases p with ⟨⟨x, u⟩, b⟩
    apply Prod.ext
    · apply Γ.ext
      · apply ZMod.val_injective
        simp only [πΓ, embX_val, Nat.mul_div_cancel_left _ (by decide : 0 < 2), ZMod.val_natCast,
          Nat.mod_eq_of_lt x.val_lt]
      · exact projU_liftU n u b
    · simp only [liftU_val]
      have hlt := u.val.val_lt
      cases b
      · simp; omega
      · simp

lemma evenEquiv_fst (n : ℕ) (g : { g : Γ (n + 1) // isEvenX g }) :
    (evenEquiv n g).1 = πΓ n g.1 := rfl

/-- The isometric algebra embedding `step n : Alg n → Alg (n + 1)`. -/
def step (n : ℕ) (f : Alg n) : Alg (n + 1) :=
  ⟨fun g => if isEvenX g then (2 : ℂ)⁻¹ * f.toFun (πΓ n g) else 0⟩

lemma step_apply (n : ℕ) (f : Alg n) (g : Γ (n + 1)) :
    (step n f).toFun g = if isEvenX g then (2 : ℂ)⁻¹ * f.toFun (πΓ n g) else 0 := rfl

lemma step_zero (n : ℕ) : step n 0 = 0 := Alg.ext fun g => by
  simp [step_apply]

lemma step_add (n : ℕ) (f h : Alg n) : step n (f + h) = step n f + step n h := Alg.ext fun g => by
  by_cases hg : isEvenX g <;> simp [step_apply, hg, mul_add]

lemma step_smul (n : ℕ) (c : ℂ) (f : Alg n) : step n (c • f) = c • step n f := Alg.ext fun g => by
  by_cases hg : isEvenX g <;> simp [step_apply, hg]; ring

lemma step_norm (n : ℕ) (f : Alg n) : ‖step n f‖ = ‖f‖ := by
  rw [Alg.norm_def, Alg.norm_def]
  have h1 : ∑ g : Γ (n + 1), ‖(step n f).toFun g‖ =
      ∑ g : { g : Γ (n + 1) // isEvenX g }, ‖(2 : ℂ)⁻¹ * f.toFun (πΓ n g.1)‖ := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun g : Γ (n + 1) => isEvenX g)]
    have hzero : ∑ g ∈ Finset.univ.filter (fun g : Γ (n + 1) => ¬ isEvenX g), ‖(step n f).toFun g‖ = 0 := by
      refine Finset.sum_eq_zero fun g hg => ?_
      simp [step_apply, (Finset.mem_filter.mp hg).2]
    rw [hzero, add_zero]
    rw [Finset.sum_subtype (p := fun g : Γ (n + 1) => isEvenX g)
      (Finset.univ.filter (fun g : Γ (n + 1) => isEvenX g)) (fun _ => by simp)]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp [step_apply, g.2]
  rw [h1]
  rw [Fintype.sum_equiv (evenEquiv n) _ (fun p : Γ n × Bool => ‖(2 : ℂ)⁻¹ * f.toFun p.1‖)
    (fun g => by simp [evenEquiv_fst])]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, norm_mul, norm_inv, Complex.norm_ofNat]
  refine Finset.sum_congr rfl fun g _ => by ring

lemma step_mul (n : ℕ) (f h : Alg n) : step n (f * h) = step n f * step n h := Alg.ext fun g => by
  by_cases hg : isEvenX g
  · rw [step_apply, if_pos hg, Alg.mul_apply, Alg.mul_apply]
    have hsplit : ∑ s : Γ (n + 1), (step n f).toFun s * (step n h).toFun (s⁻¹ * g) =
        ∑ s : { s : Γ (n + 1) // isEvenX s },
          (2 : ℂ)⁻¹ * f.toFun (πΓ n s.1) * ((2 : ℂ)⁻¹ * h.toFun ((πΓ n s.1)⁻¹ * πΓ n g)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : Γ (n + 1) => isEvenX s)]
      have hzero : ∑ s ∈ Finset.univ.filter (fun s : Γ (n + 1) => ¬ isEvenX s),
          (step n f).toFun s * (step n h).toFun (s⁻¹ * g) = 0 := by
        refine Finset.sum_eq_zero fun s hs => ?_
        simp [step_apply, (Finset.mem_filter.mp hs).2]
      rw [hzero, add_zero]
      rw [Finset.sum_subtype (p := fun s : Γ (n + 1) => isEvenX s)
        (Finset.univ.filter (fun s : Γ (n + 1) => isEvenX s)) (fun _ => by simp)]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hsg : isEvenX (s.1⁻¹ * g) := isEvenX_mul (isEvenX_inv s.2) hg
      rw [step_apply, if_pos s.2, step_apply, if_pos hsg, πΓ_mul (isEvenX_inv s.2) hg, πΓ_inv s.2]
    rw [hsplit]
    rw [Fintype.sum_equiv (evenEquiv n) _
      (fun p : Γ n × Bool => (2 : ℂ)⁻¹ * f.toFun p.1 * ((2 : ℂ)⁻¹ * h.toFun (p.1⁻¹ * πΓ n g)))
      (fun s => by simp [evenEquiv_fst])]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => by ring
  · rw [step_apply, if_neg hg, Alg.mul_apply]
    symm
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases hs : isEvenX s
    · have hsg : ¬ isEvenX (s⁻¹ * g) := fun hsg => by
        have := isEvenX_mul hs hsg
        rw [mul_inv_cancel_left] at this
        exact hg this
      simp [step_apply, hsg]
    · simp [step_apply, hs]

/-! ### Section 4: Direct limit `PreA` and its completion `A` -/

/-- Embedding `lift h : Alg n → Alg m` for `n ≤ m`, defined by recursion on `m`. -/
def lift : ∀ {n m : ℕ}, n ≤ m → Alg n → Alg m
  | _, 0, h, f => (Nat.eq_zero_of_le_zero h) ▸ f
  | n, m + 1, h, f =>
    if heq : n = m + 1 then heq ▸ f
    else step m (lift (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h heq)) f)

lemma lift_refl {n : ℕ} (a : Alg n) : lift (le_refl n) a = a := by
  cases n <;> simp [lift]

lemma lift_succ_right {n m : ℕ} (h : n ≤ m) (a : Alg n) :
    lift (Nat.le_succ_of_le h) a = step m (lift h a) := by
  have hne : n ≠ m + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le h)
  simp [lift, hne]

lemma lift_zero {n m : ℕ} (h : n ≤ m) : lift h (0 : Alg n) = 0 := by
  induction m with
  | zero =>
    obtain rfl : n = 0 := Nat.eq_zero_of_le_zero h
    exact lift_refl 0
  | succ m ih =>
    by_cases heq : n = m + 1
    · subst heq; exact lift_refl 0
    · have h' : n ≤ m := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h heq)
      rw [lift_succ_right h', ih h', step_zero]

lemma lift_add {n m : ℕ} (h : n ≤ m) (a b : Alg n) : lift h (a + b) = lift h a + lift h b := by
  induction m with
  | zero =>
    obtain rfl : n = 0 := Nat.eq_zero_of_le_zero h
    simp [lift_refl]
  | succ m ih =>
    by_cases heq : n = m + 1
    · subst heq; simp [lift_refl]
    · have h' : n ≤ m := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h heq)
      rw [lift_succ_right h', lift_succ_right h', lift_succ_right h', ih h', step_add]

lemma lift_smul {n m : ℕ} (h : n ≤ m) (c : ℂ) (a : Alg n) : lift h (c • a) = c • lift h a := by
  induction m with
  | zero =>
    obtain rfl : n = 0 := Nat.eq_zero_of_le_zero h
    simp [lift_refl]
  | succ m ih =>
    by_cases heq : n = m + 1
    · subst heq; simp [lift_refl]
    · have h' : n ≤ m := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h heq)
      rw [lift_succ_right h', lift_succ_right h', ih h', step_smul]

lemma lift_mul {n m : ℕ} (h : n ≤ m) (a b : Alg n) : lift h (a * b) = lift h a * lift h b := by
  induction m with
  | zero =>
    obtain rfl : n = 0 := Nat.eq_zero_of_le_zero h
    simp [lift_refl]
  | succ m ih =>
    by_cases heq : n = m + 1
    · subst heq; simp [lift_refl]
    · have h' : n ≤ m := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h heq)
      rw [lift_succ_right h', lift_succ_right h', lift_succ_right h', ih h', step_mul]

lemma lift_norm {n m : ℕ} (h : n ≤ m) (a : Alg n) : ‖lift h a‖ = ‖a‖ := by
  induction m with
  | zero =>
    obtain rfl : n = 0 := Nat.eq_zero_of_le_zero h
    simp [lift_refl]
  | succ m ih =>
    by_cases heq : n = m + 1
    · subst heq; simp [lift_refl]
    · have h' : n ≤ m := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h heq)
      rw [lift_succ_right h', step_norm, ih h']

lemma lift_sub {n m : ℕ} (h : n ≤ m) (a b : Alg n) : lift h (a - b) = lift h a - lift h b := by
  rw [sub_eq_add_neg, lift_add, ← neg_one_smul ℂ b, lift_smul, neg_one_smul, ← sub_eq_add_neg]

lemma lift_injective {n m : ℕ} (h : n ≤ m) : Function.Injective (lift h) := by
  intro a b hab
  have hnorm : ‖a - b‖ = 0 := by
    rw [← lift_norm h, lift_sub, hab, sub_self, norm_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

lemma lift_trans {n m k : ℕ} (h1 : n ≤ m) (h2 : m ≤ k) (a : Alg n) :
    lift (h1.trans h2) a = lift h2 (lift h1 a) := by
  induction h2 with
  | refl => rw [lift_refl]
  | @step k' h2' ih =>
    rw [lift_succ_right (h1.trans h2'), lift_succ_right h2', ih]

/-- Raw elements of the direct limit `⋃ₙ Alg n`. -/
abbrev RawA := Σ n : ℕ, Alg n

def rawRel (a b : RawA) : Prop :=
  lift (le_max_left a.1 b.1) a.2 = lift (le_max_right a.1 b.1) b.2

lemma rawRel_iff (a b : RawA) :
    rawRel a b ↔ ∃ k, ∃ (h1 : a.1 ≤ k) (h2 : b.1 ≤ k), lift h1 a.2 = lift h2 b.2 := by
  constructor
  · intro h; exact ⟨max a.1 b.1, le_max_left _ _, le_max_right _ _, h⟩
  · rintro ⟨k, h1, h2, h⟩
    have hm : max a.1 b.1 ≤ k := max_le h1 h2
    apply lift_injective hm
    rw [← lift_trans (le_max_left a.1 b.1) hm, ← lift_trans (le_max_right a.1 b.1) hm]
    exact h

instance rawSetoid : Setoid RawA where
  r := rawRel
  iseqv :=
    { refl := fun a => by rw [rawRel_iff]; exact ⟨a.1, le_rfl, le_rfl, rfl⟩
      symm := fun {a b} h => by
        rw [rawRel_iff] at h ⊢
        rcases h with ⟨k, h1, h2, h⟩
        exact ⟨k, h2, h1, h.symm⟩
      trans := fun {a b c} h1 h2 => by
        rw [rawRel_iff] at h1 h2 ⊢
        rcases h1 with ⟨k1, ha1, hb1, hab⟩
        rcases h2 with ⟨k2, hb2, hc2, hbc⟩
        let k := max k1 k2
        refine ⟨k, ha1.trans (le_max_left _ _), hc2.trans (le_max_right _ _), ?_⟩
        rw [lift_trans ha1 (le_max_left _ _), hab, ← lift_trans hb1 (le_max_left _ _),
          lift_trans hb2 (le_max_right _ _), hbc, ← lift_trans hc2 (le_max_right _ _)] }

lemma rawEquiv_iff (a b : RawA) :
    a ≈ b ↔ ∃ k, ∃ (h1 : a.1 ≤ k) (h2 : b.1 ≤ k), lift h1 a.2 = lift h2 b.2 :=
  rawRel_iff a b

/-- The uncompleted normed algebra `PreA = ⋃ₙ Alg n`. -/
def PreA : Type := Quotient rawSetoid

namespace PreA

def ofAlg {n : ℕ} (a : Alg n) : PreA := Quotient.mk rawSetoid ⟨n, a⟩

lemma ofAlg_lift {n m : ℕ} (h : n ≤ m) (a : Alg n) : ofAlg (lift h a) = ofAlg a := by
  apply Quotient.sound
  rw [rawEquiv_iff]
  exact ⟨m, le_rfl, h, lift_refl _⟩

lemma ofAlg_eq_iff {n : ℕ} (a b : Alg n) : ofAlg a = ofAlg b ↔ a = b := by
  constructor
  · intro h
    have hr := Quotient.exact h
    rw [rawEquiv_iff] at hr
    rcases hr with ⟨k, h1, _, heq⟩
    exact lift_injective h1 heq
  · intro h; rw [h]

def addRaw (a b : RawA) : PreA :=
  ofAlg (lift (le_max_left a.1 b.1) a.2 + lift (le_max_right a.1 b.1) b.2)

def mulRaw (a b : RawA) : PreA :=
  ofAlg (lift (le_max_left a.1 b.1) a.2 * lift (le_max_right a.1 b.1) b.2)

def addPre : PreA → PreA → PreA :=
  Quotient.lift₂ addRaw fun a1 b1 a2 b2 ha hb => by
    rw [rawEquiv_iff] at ha hb
    rcases ha with ⟨k1, ha1, ha2, hha⟩
    rcases hb with ⟨k2, hb1, hb2, hhb⟩
    let k := max k1 k2
    have hm1 : max a1.1 b1.1 ≤ k := max_le (ha1.trans (le_max_left _ _)) (hb1.trans (le_max_right _ _))
    have hm2 : max a2.1 b2.1 ≤ k := max_le (ha2.trans (le_max_left _ _)) (hb2.trans (le_max_right _ _))
    apply Quotient.sound
    rw [rawEquiv_iff]
    refine ⟨k, hm1, hm2, ?_⟩
    rw [lift_add, lift_add, ← lift_trans, ← lift_trans, ← lift_trans, ← lift_trans]
    have hA : lift (ha1.trans (le_max_left k1 k2)) a1.2 = lift (ha2.trans (le_max_left k1 k2)) a2.2 := by
      rw [lift_trans ha1 (le_max_left k1 k2), hha, ← lift_trans ha2 (le_max_left k1 k2)]
    have hB : lift (hb1.trans (le_max_right k1 k2)) b1.2 = lift (hb2.trans (le_max_right k1 k2)) b2.2 := by
      rw [lift_trans hb1 (le_max_right k1 k2), hhb, ← lift_trans hb2 (le_max_right k1 k2)]
    rw [hA, hB]

def negPre : PreA → PreA :=
  Quotient.lift (fun a : RawA => ofAlg (-a.2)) fun a b h => by
    rw [rawEquiv_iff] at h
    rcases h with ⟨k, h1, h2, heq⟩
    apply Quotient.sound; rw [rawEquiv_iff]
    refine ⟨k, h1, h2, ?_⟩
    change lift h1 (-a.2) = lift h2 (-b.2)
    rw [← neg_one_smul ℂ a.2, ← neg_one_smul ℂ b.2, lift_smul, lift_smul, heq]

def smulPre (c : ℂ) : PreA → PreA :=
  Quotient.lift (fun a : RawA => ofAlg (c • a.2)) fun a b h => by
    rw [rawEquiv_iff] at h
    rcases h with ⟨k, h1, h2, heq⟩
    apply Quotient.sound; rw [rawEquiv_iff]
    exact ⟨k, h1, h2, by change lift h1 (c • a.2) = lift h2 (c • b.2); rw [lift_smul, lift_smul, heq]⟩

def mulPre : PreA → PreA → PreA :=
  Quotient.lift₂ mulRaw fun a1 b1 a2 b2 ha hb => by
    rw [rawEquiv_iff] at ha hb
    rcases ha with ⟨k1, ha1, ha2, hha⟩
    rcases hb with ⟨k2, hb1, hb2, hhb⟩
    let k := max k1 k2
    have hm1 : max a1.1 b1.1 ≤ k := max_le (ha1.trans (le_max_left _ _)) (hb1.trans (le_max_right _ _))
    have hm2 : max a2.1 b2.1 ≤ k := max_le (ha2.trans (le_max_left _ _)) (hb2.trans (le_max_right _ _))
    apply Quotient.sound
    rw [rawEquiv_iff]
    refine ⟨k, hm1, hm2, ?_⟩
    rw [lift_mul, lift_mul, ← lift_trans, ← lift_trans, ← lift_trans, ← lift_trans]
    have hA : lift (ha1.trans (le_max_left k1 k2)) a1.2 = lift (ha2.trans (le_max_left k1 k2)) a2.2 := by
      rw [lift_trans ha1 (le_max_left k1 k2), hha, ← lift_trans ha2 (le_max_left k1 k2)]
    have hB : lift (hb1.trans (le_max_right k1 k2)) b1.2 = lift (hb2.trans (le_max_right k1 k2)) b2.2 := by
      rw [lift_trans hb1 (le_max_right k1 k2), hhb, ← lift_trans hb2 (le_max_right k1 k2)]
    rw [hA, hB]

def normPre : PreA → ℝ :=
  Quotient.lift (fun a : RawA => ‖a.2‖) fun a b h => by
    rw [rawEquiv_iff] at h
    rcases h with ⟨k, h1, h2, heq⟩
    rw [← lift_norm h1, heq, lift_norm h2]

lemma exists_common2 (x y : PreA) : ∃ (n : ℕ) (a b : Alg n), x = ofAlg a ∧ y = ofAlg b := by
  refine Quotient.inductionOn₂ x y fun a b => ?_
  exact ⟨max a.1 b.1, lift (le_max_left _ _) a.2, lift (le_max_right _ _) b.2,
    (ofAlg_lift _ _).symm, (ofAlg_lift _ _).symm⟩

lemma exists_common3 (x y z : PreA) :
    ∃ (n : ℕ) (a b c : Alg n), x = ofAlg a ∧ y = ofAlg b ∧ z = ofAlg c := by
  refine Quotient.inductionOn₃ x y z fun a b c => ?_
  let n := max a.1 (max b.1 c.1)
  exact ⟨n, lift (le_max_left _ _) a.2,
    lift ((le_max_left _ _).trans (le_max_right _ _)) b.2,
    lift ((le_max_right _ _).trans (le_max_right _ _)) c.2,
    (ofAlg_lift _ _).symm, (ofAlg_lift _ _).symm, (ofAlg_lift _ _).symm⟩

lemma ofAlg_zero_eq (n : ℕ) : ofAlg (0 : Alg n) = ofAlg (0 : Alg 0) := by
  rw [← ofAlg_lift (Nat.zero_le n) (0 : Alg 0), lift_zero]

lemma addPre_ofAlg {n : ℕ} (a b : Alg n) : addPre (ofAlg a) (ofAlg b) = ofAlg (a + b) := by
  apply Quotient.sound
  rw [rawEquiv_iff]
  refine ⟨n, max_le le_rfl le_rfl, le_rfl, ?_⟩
  rw [lift_add, ← lift_trans, ← lift_trans, lift_refl, lift_refl, lift_refl]

lemma mulPre_ofAlg {n : ℕ} (a b : Alg n) : mulPre (ofAlg a) (ofAlg b) = ofAlg (a * b) := by
  apply Quotient.sound
  rw [rawEquiv_iff]
  refine ⟨n, max_le le_rfl le_rfl, le_rfl, ?_⟩
  rw [lift_mul, ← lift_trans, ← lift_trans, lift_refl, lift_refl, lift_refl]

instance : AddCommGroup PreA where
  zero := ofAlg (0 : Alg 0)
  add := addPre
  neg := negPre
  sub x y := addPre x (negPre y)
  add_assoc x y z := by
    rcases exists_common3 x y z with ⟨n, a, b, c, rfl, rfl, rfl⟩
    change addPre (addPre (ofAlg a) (ofAlg b)) (ofAlg c) =
      addPre (ofAlg a) (addPre (ofAlg b) (ofAlg c))
    simp only [addPre_ofAlg, add_assoc]
  zero_add x := by
    refine Quotient.inductionOn x fun ⟨n, a⟩ => ?_
    change addPre (ofAlg (0 : Alg 0)) (ofAlg a) = ofAlg a
    rw [← ofAlg_zero_eq n, addPre_ofAlg, zero_add]
  add_zero x := by
    refine Quotient.inductionOn x fun ⟨n, a⟩ => ?_
    change addPre (ofAlg a) (ofAlg (0 : Alg 0)) = ofAlg a
    rw [← ofAlg_zero_eq n, addPre_ofAlg, add_zero]
  nsmul := fun k x => smulPre (k : ℂ) x
  nsmul_zero x := by
    refine Quotient.inductionOn x fun ⟨n, a⟩ => ?_
    change ofAlg (((0 : ℕ) : ℂ) • a) = ofAlg (0 : Alg 0)
    rw [Nat.cast_zero, zero_smul, ofAlg_zero_eq]
  nsmul_succ k x := by
    refine Quotient.inductionOn x fun ⟨n, a⟩ => ?_
    change ofAlg (((k + 1 : ℕ) : ℂ) • a) = addPre (ofAlg ((k : ℂ) • a)) (ofAlg a)
    rw [addPre_ofAlg, Nat.cast_succ, add_smul, one_smul]
  zsmul := fun k x => smulPre (k : ℂ) x
  zsmul_zero' x := by
    refine Quotient.inductionOn x fun ⟨n, a⟩ => ?_
    change ofAlg (((0 : ℤ) : ℂ) • a) = ofAlg (0 : Alg 0)
    rw [Int.cast_zero, zero_smul, ofAlg_zero_eq]
  zsmul_succ' k x := by
    refine Quotient.inductionOn x fun ⟨n, a⟩ => ?_
    change ofAlg ((((k.succ : ℕ) : ℤ) : ℂ) • a) = addPre (ofAlg ((((k : ℕ) : ℤ) : ℂ) • a)) (ofAlg a)
    rw [addPre_ofAlg]
    congr 1; push_cast; rw [add_smul, one_smul]
  zsmul_neg' k x := by
    refine Quotient.inductionOn x fun ⟨n, a⟩ => ?_
    change ofAlg (((Int.negSucc k : ℤ) : ℂ) • a) = ofAlg (-((((k.succ : ℕ) : ℤ) : ℂ) • a))
    congr 1
    rw [Int.cast_negSucc, Int.cast_natCast, Nat.cast_succ, neg_smul]
  neg_add_cancel x := by
    refine Quotient.inductionOn x fun ⟨n, a⟩ => ?_
    change addPre (ofAlg (-a)) (ofAlg a) = ofAlg (0 : Alg 0)
    rw [addPre_ofAlg, neg_add_cancel, ofAlg_zero_eq]
  add_comm x y := by
    rcases exists_common2 x y with ⟨n, a, b, rfl, rfl⟩
    change addPre (ofAlg a) (ofAlg b) = addPre (ofAlg b) (ofAlg a)
    simp only [addPre_ofAlg, add_comm]
  sub_eq_add_neg _ _ := rfl

instance : NonUnitalRing PreA :=
  { (inferInstance : AddCommGroup PreA) with
    mul := mulPre
    left_distrib := fun x y z => by
      rcases exists_common3 x y z with ⟨n, a, b, c, rfl, rfl, rfl⟩
      change mulPre (ofAlg a) (addPre (ofAlg b) (ofAlg c)) =
        addPre (mulPre (ofAlg a) (ofAlg b)) (mulPre (ofAlg a) (ofAlg c))
      simp only [addPre_ofAlg, mulPre_ofAlg, left_distrib]
    right_distrib := fun x y z => by
      rcases exists_common3 x y z with ⟨n, a, b, c, rfl, rfl, rfl⟩
      change mulPre (addPre (ofAlg a) (ofAlg b)) (ofAlg c) =
        addPre (mulPre (ofAlg a) (ofAlg c)) (mulPre (ofAlg b) (ofAlg c))
      simp only [addPre_ofAlg, mulPre_ofAlg, right_distrib]
    zero_mul := fun x => by
      refine Quotient.inductionOn x fun ⟨n, a⟩ => ?_
      change mulPre (ofAlg (0 : Alg 0)) (ofAlg a) = ofAlg (0 : Alg 0)
      rw [← ofAlg_zero_eq n, mulPre_ofAlg, zero_mul, ofAlg_zero_eq]
    mul_zero := fun x => by
      refine Quotient.inductionOn x fun ⟨n, a⟩ => ?_
      change mulPre (ofAlg a) (ofAlg (0 : Alg 0)) = ofAlg (0 : Alg 0)
      rw [← ofAlg_zero_eq n, mulPre_ofAlg, mul_zero, ofAlg_zero_eq]
    mul_assoc := fun x y z => by
      rcases exists_common3 x y z with ⟨n, a, b, c, rfl, rfl, rfl⟩
      change mulPre (mulPre (ofAlg a) (ofAlg b)) (ofAlg c) =
        mulPre (ofAlg a) (mulPre (ofAlg b) (ofAlg c))
      simp only [mulPre_ofAlg, mul_assoc] }

@[simp] lemma ofAlg_zero (n : ℕ) : ofAlg (0 : Alg n) = 0 := ofAlg_zero_eq n
@[simp] lemma ofAlg_add {n : ℕ} (a b : Alg n) : ofAlg (a + b) = ofAlg a + ofAlg b := (addPre_ofAlg a b).symm
@[simp] lemma ofAlg_neg {n : ℕ} (a : Alg n) : ofAlg (-a) = -ofAlg a := rfl
@[simp] lemma ofAlg_sub {n : ℕ} (a b : Alg n) : ofAlg (a - b) = ofAlg a - ofAlg b := by
  rw [sub_eq_add_neg, ofAlg_add, ofAlg_neg, sub_eq_add_neg]
@[simp] lemma ofAlg_mul {n : ℕ} (a b : Alg n) : ofAlg (a * b) = ofAlg a * ofAlg b := (mulPre_ofAlg a b).symm

instance : Module ℂ PreA where
  smul := smulPre
  one_smul x := by
    refine Quotient.inductionOn x fun ⟨n, a⟩ => ?_
    change ofAlg ((1 : ℂ) • a) = ofAlg a
    rw [one_smul]
  mul_smul c d x := by
    refine Quotient.inductionOn x fun ⟨n, a⟩ => ?_
    change ofAlg ((c * d) • a) = ofAlg (c • (d • a))
    rw [mul_smul]
  smul_zero c := by
    change ofAlg (c • (0 : Alg 0)) = ofAlg (0 : Alg 0)
    rw [smul_zero]
  smul_add c x y := by
    rcases exists_common2 x y with ⟨n, a, b, rfl, rfl⟩
    change smulPre c (ofAlg a + ofAlg b) = ofAlg (c • a) + ofAlg (c • b)
    rw [← ofAlg_add, ← ofAlg_add]
    exact congrArg ofAlg (smul_add c a b)
  add_smul c d x := by
    refine Quotient.inductionOn x fun ⟨n, a⟩ => ?_
    change ofAlg ((c + d) • a) = ofAlg (c • a) + ofAlg (d • a)
    rw [← ofAlg_add, add_smul]
  zero_smul x := by
    refine Quotient.inductionOn x fun ⟨n, a⟩ => ?_
    change ofAlg ((0 : ℂ) • a) = 0
    rw [zero_smul, ofAlg_zero]

@[simp] lemma ofAlg_smul {n : ℕ} (c : ℂ) (a : Alg n) : ofAlg (c • a) = c • ofAlg a := rfl

def addGroupNorm : AddGroupNorm PreA where
  toFun := normPre
  map_zero' := by change ‖(0 : Alg 0)‖ = 0; simp
  add_le' x y := by
    rcases exists_common2 x y with ⟨n, a, b, rfl, rfl⟩
    rw [← ofAlg_add]
    exact norm_add_le a b
  neg' x := by
    refine Quotient.inductionOn x fun ⟨n, a⟩ => ?_
    exact norm_neg a
  eq_zero_of_map_eq_zero' x hx := by
    refine Quotient.inductionOn x (fun ⟨n, a⟩ hx => ?_) hx
    change ‖a‖ = 0 at hx
    rw [norm_eq_zero] at hx
    change ofAlg a = 0
    rw [hx, ofAlg_zero]

instance : NormedAddCommGroup PreA := addGroupNorm.toNormedAddCommGroup

@[simp] lemma norm_ofAlg {n : ℕ} (a : Alg n) : ‖ofAlg a‖ = ‖a‖ := rfl

instance : NormedSpace ℂ PreA where
  norm_smul_le c x := by
    refine Quotient.inductionOn x fun ⟨n, a⟩ => ?_
    change ‖c • ofAlg a‖ ≤ ‖c‖ * ‖ofAlg a‖
    rw [← ofAlg_smul, norm_ofAlg, norm_ofAlg]
    exact norm_smul_le c a

instance : NonUnitalNormedRing PreA :=
  { (inferInstance : NonUnitalRing PreA),
    (inferInstance : NormedAddCommGroup PreA) with
    norm_mul_le := fun x y => by
      rcases exists_common2 x y with ⟨n, a, b, rfl, rfl⟩
      rw [← ofAlg_mul, norm_ofAlg, norm_ofAlg, norm_ofAlg]
      exact norm_mul_le a b }

instance : IsScalarTower ℂ PreA PreA where
  smul_assoc c x y := by
    rcases exists_common2 x y with ⟨n, a, b, rfl, rfl⟩
    change (c • ofAlg a) * ofAlg b = c • (ofAlg a * ofAlg b)
    rw [← ofAlg_smul, ← ofAlg_mul, ← ofAlg_mul, ← ofAlg_smul, smul_mul_assoc]

instance : SMulCommClass ℂ PreA PreA where
  smul_comm c x y := by
    rcases exists_common2 x y with ⟨n, a, b, rfl, rfl⟩
    change c • (ofAlg a * ofAlg b) = ofAlg a * (c • ofAlg b)
    rw [← ofAlg_smul, ← ofAlg_mul, ← ofAlg_mul, ← ofAlg_smul, mul_smul_comm]

end PreA

/-- The Banach algebra `A = Completion PreA ≅ L¹(ℤ(2^∞) ⋊ ℤ₂ˣ)`. -/
abbrev A : Type := UniformSpace.Completion PreA

/-- Canonical dense isometric embedding `PreA →L[ℂ] A`. -/
def toA : PreA →L[ℂ] A := UniformSpace.Completion.toComplL

lemma norm_toA (x : PreA) : ‖toA x‖ = ‖x‖ :=
  UniformSpace.Completion.norm_coe x

lemma denseRange_toA : DenseRange (toA : PreA → A) :=
  UniformSpace.Completion.denseRange_coe

/-- Extend any `f : PreA →L[ℂ] E` (into a Banach space `E`) to `A →L[ℂ] E`. -/
def extendA {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (f : PreA →L[ℂ] E) : A →L[ℂ] E :=
  f.extend toA

lemma extendA_toA {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (f : PreA →L[ℂ] E) (x : PreA) : extendA f (toA x) = f x :=
  ContinuousLinearMap.extend_eq f UniformSpace.Completion.denseRange_coe
    (UniformSpace.Completion.isUniformInducing_coe PreA) x

lemma opNorm_extendA_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (f : PreA →L[ℂ] E) {C : ℝ} (hC : 0 ≤ C) (hf : ∀ x : PreA, ‖f x‖ ≤ C * ‖x‖) :
    ‖extendA f‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun y => ?_
  refine denseRange_toA.induction_on y
    (isClosed_le (extendA f).continuous.norm (continuous_const.mul continuous_norm)) fun x => ?_
  rw [extendA_toA, norm_toA]
  exact hf x

/-- Left multiplication by `a : PreA` as a continuous linear map `PreA →L[ℂ] A`. -/
def leftMulPre (a : PreA) : PreA →L[ℂ] A :=
  LinearMap.mkContinuous
    { toFun := fun b => toA (a * b)
      map_add' := fun b c => by rw [mul_add, map_add]
      map_smul' := fun c b => by simp [mul_smul_comm] }
    ‖a‖ fun b => by
      rw [LinearMap.coe_mk, AddHom.coe_mk, norm_toA]
      exact norm_mul_le a b

/-- Left multiplication by `a : PreA` extended to `A →L[ℂ] A`. -/
def leftMulPreExt (a : PreA) : A →L[ℂ] A :=
  extendA (leftMulPre a)

lemma leftMulPreExt_toA (a b : PreA) : leftMulPreExt a (toA b) = toA (a * b) :=
  extendA_toA (leftMulPre a) b

lemma opNorm_leftMulPreExt_le (a : PreA) : ‖leftMulPreExt a‖ ≤ ‖a‖ :=
  opNorm_extendA_le (leftMulPre a) (norm_nonneg a) fun b => by
    change ‖toA (a * b)‖ ≤ ‖a‖ * ‖b‖
    rw [norm_toA]
    exact norm_mul_le a b

/-- Multiplication bilinear map `PreA →L[ℂ] (A →L[ℂ] A)`. -/
def mulPreToA : PreA →L[ℂ] (A →L[ℂ] A) :=
  LinearMap.mkContinuous
    { toFun := leftMulPreExt
      map_add' := fun a₁ a₂ => by
        ext y
        refine denseRange_toA.induction_on y
          (isClosed_eq (leftMulPreExt (a₁ + a₂)).continuous
            ((leftMulPreExt a₁ + leftMulPreExt a₂).continuous)) fun b => ?_
        simp [leftMulPreExt_toA, add_mul]
      map_smul' := fun c a => by
        ext y
        refine denseRange_toA.induction_on y
          (isClosed_eq (leftMulPreExt (c • a)).continuous
            ((c • leftMulPreExt a).continuous)) fun b => ?_
        simp [leftMulPreExt_toA, smul_mul_assoc] }
    1 fun a => by
      simpa using opNorm_leftMulPreExt_le a

/-- Continuous bilinear multiplication `mulA : A →L[ℂ] (A →L[ℂ] A)` with `‖mulA‖ ≤ 1`. -/
def mulA : A →L[ℂ] (A →L[ℂ] A) :=
  mulPreToA.extend toA

lemma mulA_toA (a b : PreA) : mulA (toA a) (toA b) = toA (a * b) := by
  have h1 : mulA (toA a) = leftMulPreExt a :=
    ContinuousLinearMap.extend_eq mulPreToA UniformSpace.Completion.denseRange_coe
      (UniformSpace.Completion.isUniformInducing_coe PreA) a
  rw [h1, leftMulPreExt_toA]

lemma norm_mulA_apply_le (x y : A) : ‖mulA x y‖ ≤ ‖x‖ * ‖y‖ := by
  have hcont : Continuous (fun u : A => mulA u y) :=
    (ContinuousLinearMap.apply ℂ A y).continuous.comp mulA.continuous
  refine denseRange_toA.induction_on x
    (isClosed_le hcont.norm (continuous_norm.mul continuous_const)) fun a => ?_
  have h1 : mulA (toA a) = leftMulPreExt a :=
    ContinuousLinearMap.extend_eq mulPreToA UniformSpace.Completion.denseRange_coe
      (UniformSpace.Completion.isUniformInducing_coe PreA) a
  rw [h1, norm_toA]
  calc ‖leftMulPreExt a y‖ ≤ ‖leftMulPreExt a‖ * ‖y‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖a‖ * ‖y‖ := mul_le_mul_of_nonneg_right (opNorm_leftMulPreExt_le a) (norm_nonneg _)

lemma continuous_mulA_raw : Continuous (fun p : A × A => mulA p.1 p.2) :=
  mulA.isBoundedBilinearMap.continuous

instance : NonUnitalRing A :=
  { (inferInstance : AddCommGroup A) with
    mul := fun x y => mulA x y
    left_distrib := fun x y z => map_add (mulA x) y z
    right_distrib := fun x y z => by
      change mulA (x + y) z = mulA x z + mulA y z
      simp
    zero_mul := fun x => by change mulA 0 x = 0; simp
    mul_zero := fun x => map_zero (mulA x)
    mul_assoc := fun x y z => by
      change mulA (mulA x y) z = mulA x (mulA y z)
      have hcont1 : ∀ a b : A, Continuous (fun c : A => mulA (mulA a b) c) :=
        fun a b => (mulA (mulA a b)).continuous
      have hcont2 : ∀ a b : A, Continuous (fun c : A => mulA a (mulA b c)) :=
        fun a b => (mulA a).continuous.comp (mulA b).continuous
      refine denseRange_toA.induction_on z (isClosed_eq (hcont1 x y) (hcont2 x y)) fun c => ?_
      have hcont1' : ∀ a : A, Continuous (fun b : A => mulA (mulA a b) (toA c)) :=
        fun a => continuous_mulA_raw.comp ((mulA a).continuous.prodMk continuous_const)
      have hcont2' : ∀ a : A, Continuous (fun b : A => mulA a (mulA b (toA c))) :=
        fun a => (mulA a).continuous.comp (continuous_mulA_raw.comp (continuous_id.prodMk continuous_const))
      refine denseRange_toA.induction_on y (isClosed_eq (hcont1' x) (hcont2' x)) fun b => ?_
      have hcont1'' : Continuous (fun a : A => mulA (mulA a (toA b)) (toA c)) :=
        continuous_mulA_raw.comp ((continuous_mulA_raw.comp (continuous_id.prodMk continuous_const)).prodMk continuous_const)
      have hcont2'' : Continuous (fun a : A => mulA a (mulA (toA b) (toA c))) :=
        continuous_mulA_raw.comp (continuous_id.prodMk continuous_const)
      refine denseRange_toA.induction_on x (isClosed_eq hcont1'' hcont2'') fun a => ?_
      simp only [mulA_toA, mul_assoc] }

lemma mul_defA (x y : A) : x * y = mulA x y := rfl

lemma toA_mul (a b : PreA) : toA (a * b) = toA a * toA b := (mulA_toA a b).symm

instance : NonUnitalNormedRing A :=
  { (inferInstance : NonUnitalRing A),
    (inferInstance : NormedAddCommGroup A) with
    norm_mul_le := norm_mulA_apply_le }

instance : IsScalarTower ℂ A A where
  smul_assoc c x y := by simp [mul_defA]

instance : SMulCommClass ℂ A A where
  smul_comm c x y := by simp [mul_defA]

/-- Embedding `ι n : Alg n → A`. -/
def ι (n : ℕ) (f : Alg n) : A := toA (PreA.ofAlg f)

lemma ι_zero (n : ℕ) : ι n 0 = 0 := by simp [ι]
lemma ι_add {n : ℕ} (a b : Alg n) : ι n (a + b) = ι n a + ι n b := by simp [ι]
lemma ι_smul {n : ℕ} (c : ℂ) (a : Alg n) : ι n (c • a) = c • ι n a := by simp [ι]
lemma ι_mul {n : ℕ} (a b : Alg n) : ι n (a * b) = ι n a * ι n b := by simp [ι, toA_mul]
lemma norm_ι {n : ℕ} (a : Alg n) : ‖ι n a‖ = ‖a‖ := by simp [ι, norm_toA]
lemma ι_lift {n m : ℕ} (h : n ≤ m) (a : Alg n) : ι m (lift h a) = ι n a := by
  simp [ι, PreA.ofAlg_lift]

/-! ### Section 5: Proof that `A` is amenable -/

/-- The basis elements `δ_g ∈ Alg n` viewed inside `A`. -/
def δA (n : ℕ) (g : Γ n) : A := ι n (Alg.δ n g)

lemma δA_mul {n : ℕ} (g h : Γ n) : δA n g * δA n h = δA n (g * h) := by
  rw [δA, δA, ← ι_mul, Alg.δ_mul_δ]; rfl

lemma norm_δA (n : ℕ) (g : Γ n) : ‖δA n g‖ = 1 := by
  rw [δA, norm_ι, Alg.norm_δ]

lemma ι_eq_sum_δA {n : ℕ} (f : Alg n) : ι n f = ∑ g : Γ n, f.toFun g • δA n g := by
  conv_lhs => rw [Alg.eq_sum_δ f]
  have hsum : ∀ (S : Finset (Γ n)) (F : Γ n → Alg n),
      ι n (∑ g ∈ S, F g) = ∑ g ∈ S, ι n (F g) := by
    intro S F
    induction S using Finset.induction_on with
    | empty => simp [ι_zero]
    | @insert a S ha ih => simp [Finset.sum_insert ha, ι_add, ih]
  rw [hsum]
  refine Finset.sum_congr rfl fun g _ => ι_smul _ _

lemma dualLmul_mul {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (M : BanachBimodule A X) (a b : A) (φ : StrongDual ℂ X) :
    M.dualLmul (a * b) φ = M.dualLmul a (M.dualLmul b φ) := by
  ext x; simp [BanachBimodule.dualLmul, M.rmul_mul]

lemma dualRmul_mul {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (M : BanachBimodule A X) (a b : A) (φ : StrongDual ℂ X) :
    M.dualRmul (a * b) φ = M.dualRmul b (M.dualRmul a φ) := by
  ext x; simp [BanachBimodule.dualRmul, M.lmul_mul]

lemma dualLmul_dualRmul {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (M : BanachBimodule A X) (a b : A) (φ : StrongDual ℂ X) :
    M.dualLmul a (M.dualRmul b φ) = M.dualRmul b (M.dualLmul a φ) := by
  ext x; simp [BanachBimodule.dualLmul, BanachBimodule.dualRmul, M.lmul_rmul]

lemma dualLmul_add_right {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (M : BanachBimodule A X) (a : A) (φ ψ : StrongDual ℂ X) :
    M.dualLmul a (φ + ψ) = M.dualLmul a φ + M.dualLmul a ψ := by
  ext x; simp [BanachBimodule.dualLmul]

lemma dualRmul_add_right {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (M : BanachBimodule A X) (a : A) (φ ψ : StrongDual ℂ X) :
    M.dualRmul a (φ + ψ) = M.dualRmul a φ + M.dualRmul a ψ := by
  ext x; simp [BanachBimodule.dualRmul]

lemma dualLmul_sub_right {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (M : BanachBimodule A X) (a : A) (φ ψ : StrongDual ℂ X) :
    M.dualLmul a (φ - ψ) = M.dualLmul a φ - M.dualLmul a ψ := by
  ext x; simp [BanachBimodule.dualLmul]

lemma dualRmul_sub_right {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (M : BanachBimodule A X) (a : A) (φ ψ : StrongDual ℂ X) :
    M.dualRmul a (φ - ψ) = M.dualRmul a φ - M.dualRmul a ψ := by
  ext x; simp [BanachBimodule.dualRmul]

lemma dualLmul_smul_right {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (M : BanachBimodule A X) (a : A) (c : ℂ) (φ : StrongDual ℂ X) :
    M.dualLmul a (c • φ) = c • M.dualLmul a φ := by
  ext x; simp [BanachBimodule.dualLmul]

lemma dualRmul_smul_right {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (M : BanachBimodule A X) (a : A) (c : ℂ) (φ : StrongDual ℂ X) :
    M.dualRmul a (c • φ) = c • M.dualRmul a φ := by
  ext x; simp [BanachBimodule.dualRmul]

lemma dualLmul_sum_right {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] {ι' : Type*}
    (M : BanachBimodule A X) (a : A) (S : Finset ι') (F : ι' → StrongDual ℂ X) :
    M.dualLmul a (∑ i ∈ S, F i) = ∑ i ∈ S, M.dualLmul a (F i) := by
  ext x; simp [BanachBimodule.dualLmul]

lemma dualRmul_sum_right {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] {ι' : Type*}
    (M : BanachBimodule A X) (a : A) (S : Finset ι') (F : ι' → StrongDual ℂ X) :
    M.dualRmul a (∑ i ∈ S, F i) = ∑ i ∈ S, M.dualRmul a (F i) := by
  ext x; simp [BanachBimodule.dualRmul]

lemma norm_dualLmul_le {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (M : BanachBimodule A X) (a : A) (φ : StrongDual ℂ X) :
    ‖M.dualLmul a φ‖ ≤ ‖φ‖ * ‖M.rmul‖ * ‖a‖ := by
  calc ‖φ.comp (M.rmul a)‖ ≤ ‖φ‖ * ‖M.rmul a‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖φ‖ * (‖M.rmul‖ * ‖a‖) := mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = ‖φ‖ * ‖M.rmul‖ * ‖a‖ := by ring

lemma norm_dualRmul_le {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (M : BanachBimodule A X) (a : A) (φ : StrongDual ℂ X) :
    ‖M.dualRmul a φ‖ ≤ ‖φ‖ * ‖M.lmul‖ * ‖a‖ := by
  calc ‖φ.comp (M.lmul a)‖ ≤ ‖φ‖ * ‖M.lmul a‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖φ‖ * (‖M.lmul‖ * ‖a‖) := mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = ‖φ‖ * ‖M.lmul‖ * ‖a‖ := by ring

/-- The finite-level averaging functional implementing `D` on `ι n (Alg n)`. -/
def avgFunc {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (M : BanachBimodule A X) (D : A →L[ℂ] StrongDual ℂ X) (n : ℕ) : StrongDual ℂ X :=
  M.dualLmul (δA n 1) (D (δA n 1)) -
    ((Fintype.card (Γ n) : ℂ)⁻¹ • ∑ g : Γ n, M.dualRmul (δA n g⁻¹) (D (δA n g)))

lemma norm_avgFunc_le {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (M : BanachBimodule A X) (D : A →L[ℂ] StrongDual ℂ X) (n : ℕ) :
    ‖avgFunc M D n‖ ≤ (‖M.rmul‖ + ‖M.lmul‖) * ‖D‖ := by
  unfold avgFunc
  have h1 : ‖M.dualLmul (δA n 1) (D (δA n 1))‖ ≤ ‖M.rmul‖ * ‖D‖ := by
    calc ‖M.dualLmul (δA n 1) (D (δA n 1))‖
        ≤ ‖D (δA n 1)‖ * ‖M.rmul‖ * ‖δA n 1‖ := norm_dualLmul_le M _ _
      _ ≤ (‖D‖ * ‖δA n 1‖) * ‖M.rmul‖ * ‖δA n 1‖ := by
          gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ = ‖M.rmul‖ * ‖D‖ := by rw [norm_δA]; ring
  have hcard : (0 : ℝ) < (Fintype.card (Γ n) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h2 : ‖((Fintype.card (Γ n) : ℂ)⁻¹ • ∑ g : Γ n, M.dualRmul (δA n g⁻¹) (D (δA n g)))‖ ≤
      ‖M.lmul‖ * ‖D‖ := by
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    have hsum : ‖∑ g : Γ n, M.dualRmul (δA n g⁻¹) (D (δA n g))‖ ≤
        (Fintype.card (Γ n) : ℝ) * (‖M.lmul‖ * ‖D‖) := by
      calc ‖∑ g : Γ n, M.dualRmul (δA n g⁻¹) (D (δA n g))‖
          ≤ ∑ g : Γ n, ‖M.dualRmul (δA n g⁻¹) (D (δA n g))‖ := norm_sum_le _ _
        _ ≤ ∑ _g : Γ n, (‖M.lmul‖ * ‖D‖) := by
            refine Finset.sum_le_sum fun g _ => ?_
            calc ‖M.dualRmul (δA n g⁻¹) (D (δA n g))‖
                ≤ ‖D (δA n g)‖ * ‖M.lmul‖ * ‖δA n g⁻¹‖ := norm_dualRmul_le M _ _
              _ ≤ (‖D‖ * ‖δA n g‖) * ‖M.lmul‖ * ‖δA n g⁻¹‖ := by
                  gcongr; exact ContinuousLinearMap.le_opNorm _ _
              _ = ‖M.lmul‖ * ‖D‖ := by rw [norm_δA, norm_δA]; ring
        _ = (Fintype.card (Γ n) : ℝ) * (‖M.lmul‖ * ‖D‖) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    calc (Fintype.card (Γ n) : ℝ)⁻¹ * ‖∑ g : Γ n, M.dualRmul (δA n g⁻¹) (D (δA n g))‖
        ≤ (Fintype.card (Γ n) : ℝ)⁻¹ * ((Fintype.card (Γ n) : ℝ) * (‖M.lmul‖ * ‖D‖)) := by gcongr
      _ = ‖M.lmul‖ * ‖D‖ := by field_simp [hcard.ne']
  calc ‖M.dualLmul (δA n 1) (D (δA n 1)) - _‖
      ≤ ‖M.dualLmul (δA n 1) (D (δA n 1))‖ + ‖((Fintype.card (Γ n) : ℂ)⁻¹ • _)‖ := norm_sub_le _ _
    _ ≤ ‖M.rmul‖ * ‖D‖ + ‖M.lmul‖ * ‖D‖ := add_le_add h1 h2
    _ = (‖M.rmul‖ + ‖M.lmul‖) * ‖D‖ := by ring

lemma avgFunc_implements_δA {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (M : BanachBimodule A X) (D : A →L[ℂ] StrongDual ℂ X)
    (hD : ∀ a b, D (a * b) = M.dualLmul a (D b) + M.dualRmul b (D a))
    (n : ℕ) (s : Γ n) :
    D (δA n s) = M.dualLmul (δA n s) (avgFunc M D n) - M.dualRmul (δA n s) (avgFunc M D n) := by
  set e := δA n 1
  set c : ℂ := (Fintype.card (Γ n) : ℂ)⁻¹
  have hc_ne : (Fintype.card (Γ n) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hes : e * δA n s = δA n s := by simp [e, δA_mul]
  have hse : δA n s * e = δA n s := by simp [e, δA_mul]
  have hee : e * e = e := by simp [e, δA_mul]
  have hDe_zero : M.dualRmul (δA n s) (M.dualLmul e (D e)) = 0 := by
    have h1 : D e = M.dualLmul e (D e) + M.dualRmul e (D e) := by
      have := hD e e; rwa [hee] at this
    have h2 : M.dualRmul (δA n s) (D e) =
        M.dualRmul (δA n s) (M.dualLmul e (D e)) + M.dualRmul (δA n s) (M.dualRmul e (D e)) := by
      rw [← dualRmul_add_right, ← h1]
    rw [← dualRmul_mul, hes] at h2
    have h3 : M.dualRmul (δA n s) (M.dualLmul e (D e)) + M.dualRmul (δA n s) (D e) =
        0 + M.dualRmul (δA n s) (D e) := by rw [zero_add, ← h2]
    exact add_right_cancel h3
  have hpart1 : M.dualLmul (δA n s) (M.dualLmul e (D e)) -
      M.dualRmul (δA n s) (M.dualLmul e (D e)) = M.dualLmul (δA n s) (D e) := by
    rw [← dualLmul_mul, hse, hDe_zero, sub_zero]
  set S := ∑ g : Γ n, M.dualRmul (δA n g⁻¹) (D (δA n g))
  have hS1 : M.dualLmul (δA n s) S =
      ∑ g : Γ n, M.dualRmul (δA n g⁻¹) (D (δA n (s * g))) -
      ∑ g : Γ n, M.dualRmul (δA n g⁻¹) (M.dualRmul (δA n g) (D (δA n s))) := by
    rw [dualLmul_sum_right, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [dualLmul_dualRmul]
    have hsg := hD (δA n s) (δA n g)
    rw [δA_mul] at hsg
    have hsub : M.dualLmul (δA n s) (D (δA n g)) =
        D (δA n (s * g)) - M.dualRmul (δA n g) (D (δA n s)) := eq_sub_of_add_eq hsg.symm
    rw [hsub, dualRmul_sub_right]
  have hS_reindex : ∑ g : Γ n, M.dualRmul (δA n g⁻¹) (D (δA n (s * g))) =
      M.dualRmul (δA n s) S := by
    rw [dualRmul_sum_right]
    refine Fintype.sum_equiv (Equiv.mulLeft s) _ _ fun g => ?_
    simp only [Equiv.coe_mulLeft, ← dualRmul_mul, δA_mul]
    congr 2; group
  have hS_diag : ∑ g : Γ n, M.dualRmul (δA n g⁻¹) (M.dualRmul (δA n g) (D (δA n s))) =
      (Fintype.card (Γ n) : ℂ) • M.dualRmul e (D (δA n s)) := by
    have hterm : ∀ g : Γ n, M.dualRmul (δA n g⁻¹) (M.dualRmul (δA n g) (D (δA n s))) =
        M.dualRmul e (D (δA n s)) := fun g => by
      rw [← dualRmul_mul, δA_mul, mul_inv_cancel]
    simp only [hterm, Finset.sum_const, Finset.card_univ]
    ext x; simp
  have hpart2 : -(M.dualLmul (δA n s) (c • S) - M.dualRmul (δA n s) (c • S)) =
      M.dualRmul e (D (δA n s)) := by
    rw [dualLmul_smul_right, dualRmul_smul_right, hS1, hS_reindex, hS_diag]
    rw [smul_sub, sub_sub_cancel_left, neg_neg, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
  have hcomb : M.dualLmul (δA n s) (avgFunc M D n) - M.dualRmul (δA n s) (avgFunc M D n) =
      M.dualLmul (δA n s) (D e) + M.dualRmul e (D (δA n s)) := by
    unfold avgFunc
    rw [dualLmul_sub_right, dualRmul_sub_right]
    have hrew : (M.dualLmul (δA n s) (M.dualLmul e (D e)) - M.dualLmul (δA n s) (c • S)) -
        (M.dualRmul (δA n s) (M.dualLmul e (D e)) - M.dualRmul (δA n s) (c • S)) =
        (M.dualLmul (δA n s) (M.dualLmul e (D e)) - M.dualRmul (δA n s) (M.dualLmul e (D e))) +
        -(M.dualLmul (δA n s) (c • S) - M.dualRmul (δA n s) (c • S)) := by abel
    rw [hrew, hpart1, hpart2]
  rw [hcomb, ← hD (δA n s) e, hse]

lemma avgFunc_implements_ι {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (M : BanachBimodule A X) (D : A →L[ℂ] StrongDual ℂ X)
    (hD : ∀ a b, D (a * b) = M.dualLmul a (D b) + M.dualRmul b (D a))
    (n : ℕ) (f : Alg n) :
    D (ι n f) = M.dualLmul (ι n f) (avgFunc M D n) - M.dualRmul (ι n f) (avgFunc M D n) := by
  rw [ι_eq_sum_δA f, map_sum]
  ext x
  simp only [FunLike.coe_sum, Finset.sum_apply, sub_apply,
    BanachBimodule.dualLmul, BanachBimodule.dualRmul, ContinuousLinearMap.comp_apply,
    map_sum, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  have hg := congrArg (fun φ : StrongDual ℂ X => φ x) (avgFunc_implements_δA M D hD n g)
  simp only [sub_apply, BanachBimodule.dualLmul, BanachBimodule.dualRmul,
    ContinuousLinearMap.comp_apply] at hg
  rw [hg]; ring

theorem amenable_A : IsAmenable A := by
  intro X _ _ _ M D hD
  let R : ℝ := (‖M.rmul‖ + ‖M.lmul‖) * ‖D‖
  let K : Set (WeakDual ℂ X) := (WeakDual.toStrongDual (𝕜 := ℂ) (E := X)) ⁻¹' Metric.closedBall 0 R
  have hK : IsCompact K := WeakDual.isCompact_closedBall 0 R
  let seq : ℕ → WeakDual ℂ X := fun n => WeakDual.toStrongDual.symm (avgFunc M D n)
  have hmem : ∀ n, seq n ∈ K := fun n => by
    change WeakDual.toStrongDual (WeakDual.toStrongDual.symm (avgFunc M D n)) ∈ Metric.closedBall 0 R
    rw [LinearEquiv.apply_symm_apply, Metric.mem_closedBall, dist_zero_right]
    exact norm_avgFunc_le M D n
  have hle : Filter.map seq Filter.atTop ≤ Filter.principal K :=
    Filter.le_principal_iff.mpr (Filter.eventually_map.mpr (Filter.Eventually.of_forall hmem))
  obtain ⟨ψw, _, hcl⟩ := hK.exists_clusterPt hle
  let ψ : StrongDual ℂ X := WeakDual.toStrongDual ψw
  refine ⟨ψ, ?_⟩
  have hPre : ∀ a : PreA, D (toA a) = M.dualLmul (toA a) ψ - M.dualRmul (toA a) ψ := by
    intro a
    refine Quotient.inductionOn a fun ⟨k, f⟩ => ?_
    ext x
    let y : X := M.rmul (ι k f) x - M.lmul (ι k f) x
    have hev : ∀ᶠ n in Filter.atTop, (seq n) y = D (ι k f) x := by
      rw [Filter.eventually_atTop]
      refine ⟨k, fun n hn => ?_⟩
      have h1 := congrArg (fun φ : StrongDual ℂ X => φ x) (avgFunc_implements_ι M D hD n (lift hn f))
      rw [ι_lift hn f] at h1
      change (avgFunc M D n) y = D (ι k f) x
      simp only [y, map_sub]
      simpa [BanachBimodule.dualLmul, BanachBimodule.dualRmul] using h1.symm
    have hcont : Continuous (fun φ : WeakDual ℂ X => φ y) := WeakDual.eval_continuous y
    have hcl_img : ClusterPt (ψw y) (Filter.map (fun n => (seq n) y) Filter.atTop) := by
      have h1 := hcl.map hcont.continuousAt Filter.tendsto_map
      rwa [Filter.map_map] at h1
    have htend : Filter.Tendsto (fun n => (seq n) y) Filter.atTop (nhds (D (ι k f) x)) :=
      tendsto_const_nhds.congr' (hev.mono fun n hn => hn.symm)
    have heq : ψw y = D (ι k f) x := eq_of_nhds_neBot (hcl_img.mono htend)
    change D (ι k f) x = ψ (M.rmul (ι k f) x) - ψ (M.lmul (ι k f) x)
    rw [← map_sub]
    exact heq.symm
  intro a
  have hcontR : Continuous (fun u : A => M.dualLmul u ψ - M.dualRmul u ψ) := by
    have h1 : Continuous (fun u : A => M.dualLmul u ψ) :=
      ((ContinuousLinearMap.compL ℂ X X ℂ) ψ).continuous.comp M.rmul.continuous
    have h2 : Continuous (fun u : A => M.dualRmul u ψ) :=
      ((ContinuousLinearMap.compL ℂ X X ℂ) ψ).continuous.comp M.lmul.continuous
    exact h1.sub h2
  exact denseRange_toA.induction_on a (isClosed_eq D.continuous hcontR) hPre


/-! ### Section 6: The 2-adic hypergroup algebra `L1 = ℓ¹(ℕ)` and its non-amenability -/

/-- Structure constants of the 2-adic / Dunkl-Ramirez hypergroup convolution on `ℕ`. -/
def coeff (i j k : ℕ) : ℝ :=
  if i ≠ j then
    if k = max i j then 1 else 0
  else if i = 0 then
    if k = 0 then 1 else 0
  else
    if k = 0 then (2 : ℝ)⁻¹ ^ (i - 1)
    else if k < i then (2 : ℝ)⁻¹ ^ (i - k)
    else 0

lemma coeff_nonneg (i j k : ℕ) : 0 ≤ coeff i j k := by
  unfold coeff
  split_ifs <;> positivity

lemma coeff_comm (i j k : ℕ) : coeff i j k = coeff j i k := by
  unfold coeff
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := Ne.symm h
    simp [h, h', max_comm]

lemma coeff_zero_of_gt {i j k : ℕ} (hk : max i j < k) : coeff i j k = 0 := by
  unfold coeff
  split_ifs with h1 h2 h3 h4 h5
  · omega
  · rfl
  · omega
  · rfl
  · omega
  · omega
  · rfl

lemma coeff_zero_left (j k : ℕ) : coeff 0 j k = if k = j then 1 else 0 := by
  unfold coeff
  by_cases hj : j = 0
  · subst hj; simp
  · have hne : (0 : ℕ) ≠ j := Ne.symm hj
    simp [hne]

lemma coeff_zero_right (i k : ℕ) : coeff i 0 k = if k = i then 1 else 0 := by
  rw [coeff_comm, coeff_zero_left]

lemma sum_coeff_diag (i : ℕ) : ∑ k ∈ Finset.range (i + 1), coeff i i k = 1 := by
  induction i with
  | zero => simp [coeff]
  | succ i ih =>
    cases i with
    | zero =>
      simp [coeff, Finset.sum_range_succ]
    | succ i =>
      rw [Finset.sum_range_succ]
      have hlast : coeff (i + 2) (i + 2) (i + 2) = 0 := by simp [coeff]
      rw [hlast, add_zero, Finset.sum_range_succ]
      have hpen : coeff (i + 2) (i + 2) (i + 1) = (2 : ℝ)⁻¹ := by
        simp [coeff]
      rw [hpen]
      have hscale : ∑ k ∈ Finset.range (i + 1), coeff (i + 2) (i + 2) k =
          (2 : ℝ)⁻¹ * ∑ k ∈ Finset.range (i + 1), coeff (i + 1) (i + 1) k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkl : k < i + 1 := Finset.mem_range.mp hk
        have h1ne : i + 1 ≠ 0 := Nat.succ_ne_zero i
        have h2ne : i + 2 ≠ 0 := Nat.succ_ne_zero (i + 1)
        by_cases hk0 : k = 0
        · subst hk0
          simp only [coeff, ne_eq, not_true_eq_false, ↓reduceIte, h1ne, h2ne]
          have hsub : i + 2 - 1 = (i + 1 - 1) + 1 := by omega
          rw [hsub, pow_succ']
        · have hkl2 : k < i + 2 := by omega
          simp only [coeff, ne_eq, not_true_eq_false, ↓reduceIte, h1ne, h2ne, hk0, hkl2, hkl]
          have hsub : i + 2 - k = (i + 1 - k) + 1 := by omega
          rw [hsub, pow_succ']
      rw [hscale]
      have hih : ∑ k ∈ Finset.range (i + 1), coeff (i + 1) (i + 1) k = 1 := by
        have := ih
        rw [Finset.sum_range_succ] at this
        have h0 : coeff (i + 1) (i + 1) (i + 1) = 0 := by simp [coeff]
        rwa [h0, add_zero] at this
      rw [hih]; ring

lemma sum_coeff (i j : ℕ) : ∑ k ∈ Finset.range (max i j + 1), coeff i j k = 1 := by
  by_cases h : i = j
  · subst h; simpa using sum_coeff_diag i
  · rw [Finset.sum_eq_single (max i j)]
    · simp [coeff, h]
    · intro k _ hk; simp [coeff, h, hk]
    · intro hm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hm

lemma hasSum_coeff (i j : ℕ) : HasSum (fun k : ℕ => coeff i j k) 1 := by
  rw [← sum_coeff i j]
  exact hasSum_sum_of_ne_finset_zero fun k hk =>
    coeff_zero_of_gt (by rw [Finset.mem_range] at hk; omega)

lemma tsum_coeff (i j : ℕ) : ∑' k : ℕ, coeff i j k = 1 :=
  (hasSum_coeff i j).tsum_eq

lemma coeff_le_one (i j k : ℕ) : coeff i j k ≤ 1 := by
  have h1 : coeff i j k ≤ ∑ m ∈ Finset.range (max i j + 1), coeff i j m := by
    by_cases hk : k < max i j + 1
    · exact Finset.single_le_sum (fun m _ => coeff_nonneg i j m) (Finset.mem_range.mpr hk)
    · rw [coeff_zero_of_gt (by omega), sum_coeff]; norm_num
  rwa [sum_coeff] at h1

/-- Character values `χ_N(e_k)` for `N ≥ 1`. -/
def chiVal (N k : ℕ) : ℝ :=
  if k < N then 1 else if k = N then -1 else 0

lemma abs_chiVal_le_one (N k : ℕ) : |chiVal N k| ≤ 1 := by
  unfold chiVal; split_ifs <;> norm_num

lemma sum_coeff_mul_chiVal {N : ℕ} (hN : 1 ≤ N) (i j : ℕ) :
    ∑ k ∈ Finset.range (max i j + 1), coeff i j k * chiVal N k = chiVal N i * chiVal N j := by
  by_cases hij : i = j
  · subst hij
    rw [max_self]
    by_cases hi0 : i = 0
    · subst hi0
      have h0N : 0 < N := by omega
      simp [coeff, chiVal, h0N]
    · by_cases hlt : i < N
      · have hsum : ∑ k ∈ Finset.range (i + 1), coeff i i k * chiVal N k =
            ∑ k ∈ Finset.range (i + 1), coeff i i k := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hki : k < i + 1 := Finset.mem_range.mp hk
          by_cases hkeq : k = i
          · subst hkeq; simp [coeff, hi0]
          · simp [chiVal, show k < N by omega]
        rw [hsum, sum_coeff_diag, chiVal, if_pos hlt, mul_one]
      · by_cases heq : i = N
        · subst heq
          have hsum : ∑ k ∈ Finset.range (i + 1), coeff i i k * chiVal i k =
              ∑ k ∈ Finset.range (i + 1), coeff i i k := by
            refine Finset.sum_congr rfl fun k hk => ?_
            have hki : k < i + 1 := Finset.mem_range.mp hk
            by_cases hkeq : k = i
            · subst hkeq; simp [coeff, hi0]
            · simp [chiVal, show k < i by omega]
          rw [hsum, sum_coeff_diag, chiVal, if_neg (lt_irrefl i), if_pos rfl]; norm_num
        · have hgt : N < i := by omega
          rw [chiVal, if_neg hlt, if_neg heq, mul_zero]
          have hsplit : ∑ k ∈ Finset.range (i + 1), coeff i i k * chiVal N k =
              ∑ k ∈ Finset.range (N + 1), coeff i i k * chiVal N k := by
            refine (Finset.sum_subset (Finset.range_mono (by omega : N + 1 ≤ i + 1)) ?_).symm
            intro k _ hkN
            have hkn : N < k := by rw [Finset.mem_range] at hkN; omega
            simp [chiVal, show ¬ k < N by omega, show k ≠ N by omega]
          rw [hsplit, Finset.sum_range_succ]
          have hlast : coeff i i N * chiVal N N = -((2 : ℝ)⁻¹ ^ (i - N)) := by
            simp [coeff, hi0, show N ≠ 0 by omega, hgt, chiVal]
          rw [hlast]
          have hfirst : ∑ k ∈ Finset.range N, coeff i i k * chiVal N k =
              (2 : ℝ)⁻¹ ^ (i - N) * ∑ k ∈ Finset.range N, coeff N N k := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k hk => ?_
            have hkN : k < N := Finset.mem_range.mp hk
            rw [chiVal, if_pos hkN, mul_one]
            by_cases hk0 : k = 0
            · subst hk0
              simp only [coeff, ne_eq, not_true_eq_false, ↓reduceIte, hi0, show N ≠ 0 by omega]
              rw [← pow_add]; congr 1; omega
            · simp only [coeff, ne_eq, not_true_eq_false, ↓reduceIte, hi0, show N ≠ 0 by omega,
                hk0, hkN, show k < i by omega]
              rw [← pow_add]; congr 1; omega
          have hNsum : ∑ k ∈ Finset.range N, coeff N N k = 1 := by
            have := sum_coeff_diag N
            rw [Finset.sum_range_succ] at this
            have h0 : coeff N N N = 0 := by simp [coeff, show N ≠ 0 by omega]
            rwa [h0, add_zero] at this
          rw [hfirst, hNsum]; ring
  · rw [Finset.sum_eq_single (max i j)]
    · have hcm : coeff i j (max i j) = 1 := by simp [coeff, hij]
      rw [hcm, one_mul]
      by_cases hlt : i < j
      · rw [max_eq_right hlt.le]
        unfold chiVal
        split_ifs <;> first | omega | ring
      · have hgt : j < i := by omega
        rw [max_eq_left hgt.le]
        unfold chiVal
        split_ifs <;> first | omega | ring
    · intro k _ hk; simp [coeff, hij, hk]
    · intro hm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hm

lemma fin_supp_eq_zero_of_chiVal {K : ℕ} {v : ℕ → ℝ}
    (hsupp : ∀ k, K < k → v k = 0)
    (hsum0 : ∑ k ∈ Finset.range (K + 1), v k = 0)
    (hchi : ∀ N, 1 ≤ N → ∑ k ∈ Finset.range (K + 1), v k * chiVal N k = 0) :
    ∀ k, v k = 0 := by
  induction K generalizing v with
  | zero =>
    intro k
    by_cases hk : k = 0
    · subst hk; simpa using hsum0
    · exact hsupp k (by omega)
  | succ K ih =>
    have hK1 : ∑ k ∈ Finset.range (K + 1), v k + v (K + 1) = 0 := by
      rwa [Finset.sum_range_succ] at hsum0
    have hK2 : ∑ k ∈ Finset.range (K + 1), v k - v (K + 1) = 0 := by
      have hc := hchi (K + 1) (by omega)
      rw [Finset.sum_range_succ] at hc
      have h1 : ∑ k ∈ Finset.range (K + 1), v k * chiVal (K + 1) k = ∑ k ∈ Finset.range (K + 1), v k := by
        refine Finset.sum_congr rfl fun k hk => ?_
        simp [chiVal, Finset.mem_range.mp hk]
      have h2 : v (K + 1) * chiVal (K + 1) (K + 1) = -v (K + 1) := by
        simp [chiVal]
      rw [h1, h2] at hc; linarith
    have hvK : v (K + 1) = 0 := by linarith
    refine ih (fun k hk => ?_) (by linarith) (fun N hN => ?_)
    · by_cases heq : k = K + 1
      · subst heq; exact hvK
      · exact hsupp k (by omega)
    · have hc := hchi N hN
      rw [Finset.sum_range_succ, hvK, zero_mul, add_zero] at hc
      exact hc

lemma coeff_assoc (i j l k : ℕ) :
    ∑ m ∈ Finset.range (max i j + 1), coeff i j m * coeff m l k =
    ∑ m ∈ Finset.range (max j l + 1), coeff i m k * coeff j l m := by
  let K := max i (max j l)
  let v : ℕ → ℝ := fun r =>
    (∑ m ∈ Finset.range (max i j + 1), coeff i j m * coeff m l r) -
    (∑ m ∈ Finset.range (max j l + 1), coeff i m r * coeff j l m)
  suffices h : ∀ r, v r = 0 by exact sub_eq_zero.mp (h k)
  refine fin_supp_eq_zero_of_chiVal (K := K) (v := v) ?_ ?_ ?_
  · intro r hr
    have h1 : ∑ m ∈ Finset.range (max i j + 1), coeff i j m * coeff m l r = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      have hm' : m ≤ max i j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [coeff_zero_of_gt (i := m) (j := l) (k := r) (by omega), mul_zero]
    have h2 : ∑ m ∈ Finset.range (max j l + 1), coeff i m r * coeff j l m = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      have hm' : m ≤ max j l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [coeff_zero_of_gt (i := i) (j := m) (k := r) (by omega), zero_mul]
    simp [v, h1, h2]
  · simp only [v, Finset.sum_sub_distrib]
    have h1 : ∑ r ∈ Finset.range (K + 1), ∑ m ∈ Finset.range (max i j + 1), coeff i j m * coeff m l r = 1 := by
      rw [Finset.sum_comm]
      have : ∀ m ∈ Finset.range (max i j + 1),
          ∑ r ∈ Finset.range (K + 1), coeff i j m * coeff m l r = coeff i j m := fun m hm => by
        rw [← Finset.mul_sum]
        have hm' : m ≤ max i j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have hsub : ∑ r ∈ Finset.range (K + 1), coeff m l r = ∑ r ∈ Finset.range (max m l + 1), coeff m l r := by
          refine (Finset.sum_subset (Finset.range_mono (by omega : max m l + 1 ≤ K + 1)) ?_).symm
          intro r _ hr; exact coeff_zero_of_gt (by rw [Finset.mem_range] at hr; omega)
        rw [hsub, sum_coeff, mul_one]
      rw [Finset.sum_congr rfl this, sum_coeff]
    have h2 : ∑ r ∈ Finset.range (K + 1), ∑ m ∈ Finset.range (max j l + 1), coeff i m r * coeff j l m = 1 := by
      rw [Finset.sum_comm]
      have : ∀ m ∈ Finset.range (max j l + 1),
          ∑ r ∈ Finset.range (K + 1), coeff i m r * coeff j l m = coeff j l m := fun m hm => by
        rw [← Finset.sum_mul]
        have hm' : m ≤ max j l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have hsub : ∑ r ∈ Finset.range (K + 1), coeff i m r = ∑ r ∈ Finset.range (max i m + 1), coeff i m r := by
          refine (Finset.sum_subset (Finset.range_mono (by omega : max i m + 1 ≤ K + 1)) ?_).symm
          intro r _ hr; exact coeff_zero_of_gt (by rw [Finset.mem_range] at hr; omega)
        rw [hsub, sum_coeff, one_mul]
      rw [Finset.sum_congr rfl this, sum_coeff]
    rw [h1, h2, sub_self]
  · intro N hN
    simp only [v, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    have h1 : ∑ r ∈ Finset.range (K + 1),
        ∑ m ∈ Finset.range (max i j + 1), coeff i j m * coeff m l r * chiVal N r =
        chiVal N i * chiVal N j * chiVal N l := by
      rw [Finset.sum_comm]
      have hinner : ∀ m ∈ Finset.range (max i j + 1),
          ∑ r ∈ Finset.range (K + 1), coeff i j m * coeff m l r * chiVal N r =
          coeff i j m * chiVal N m * chiVal N l := fun m hm => by
        have hm' : m ≤ max i j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have hfact : ∀ r, coeff i j m * coeff m l r * chiVal N r = coeff i j m * (coeff m l r * chiVal N r) :=
          fun r => by ring
        simp only [hfact, ← Finset.mul_sum]
        have hsub : ∑ r ∈ Finset.range (K + 1), coeff m l r * chiVal N r =
            ∑ r ∈ Finset.range (max m l + 1), coeff m l r * chiVal N r := by
          refine (Finset.sum_subset (Finset.range_mono (by omega : max m l + 1 ≤ K + 1)) ?_).symm
          intro r _ hr; rw [coeff_zero_of_gt (by rw [Finset.mem_range] at hr; omega), zero_mul]
        rw [hsub, sum_coeff_mul_chiVal hN m l]; ring
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, sum_coeff_mul_chiVal hN i j]
    have h2 : ∑ r ∈ Finset.range (K + 1),
        ∑ m ∈ Finset.range (max j l + 1), coeff i m r * coeff j l m * chiVal N r =
        chiVal N i * chiVal N j * chiVal N l := by
      rw [Finset.sum_comm]
      have hinner : ∀ m ∈ Finset.range (max j l + 1),
          ∑ r ∈ Finset.range (K + 1), coeff i m r * coeff j l m * chiVal N r =
          chiVal N i * (coeff j l m * chiVal N m) := fun m hm => by
        have hm' : m ≤ max j l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have hfact : ∀ r, coeff i m r * coeff j l m * chiVal N r = coeff j l m * (coeff i m r * chiVal N r) :=
          fun r => by ring
        simp only [hfact, ← Finset.mul_sum]
        have hsub : ∑ r ∈ Finset.range (K + 1), coeff i m r * chiVal N r =
            ∑ r ∈ Finset.range (max i m + 1), coeff i m r * chiVal N r := by
          refine (Finset.sum_subset (Finset.range_mono (by omega : max i m + 1 ≤ K + 1)) ?_).symm
          intro r _ hr; rw [coeff_zero_of_gt (by rw [Finset.mem_range] at hr; omega), zero_mul]
        rw [hsub, sum_coeff_mul_chiVal hN i m]; ring
      rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, sum_coeff_mul_chiVal hN j l]; ring
    rw [h1, h2, sub_self]

/-! ### `L1 = ℓ¹(ℕ)` and `L12 = ℓ¹(ℕ × ℕ)` -/

abbrev L1 : Type := lp (fun _ : ℕ => ℂ) 1
abbrev L12 : Type := lp (fun _ : ℕ × ℕ => ℂ) 1

lemma L1.norm_eq (a : L1) : ‖a‖ = ∑' k : ℕ, ‖a k‖ := by
  simpa using lp.norm_eq_tsum_rpow (by simp : (0 : ℝ) < (1 : ENNReal).toReal) a

lemma L1.summable_norm (a : L1) : Summable (fun k : ℕ => ‖a k‖) := by
  have h := lp.memℓp a
  rw [memℓp_gen_iff (by simp : (0 : ℝ) < (1 : ENNReal).toReal)] at h
  simpa using h

lemma L12.norm_eq (w : L12) : ‖w‖ = ∑' p : ℕ × ℕ, ‖w p‖ := by
  simpa using lp.norm_eq_tsum_rpow (by simp : (0 : ℝ) < (1 : ENNReal).toReal) w

lemma L12.summable_norm (w : L12) : Summable (fun p : ℕ × ℕ => ‖w p‖) := by
  have h := lp.memℓp w
  rw [memℓp_gen_iff (by simp : (0 : ℝ) < (1 : ENNReal).toReal)] at h
  simpa using h

def L1.mkOfSummable (f : ℕ → ℂ) (hf : Summable (fun k => ‖f k‖)) : L1 :=
  ⟨f, by
    change Memℓp f 1
    rw [memℓp_gen_iff (by simp : (0 : ℝ) < (1 : ENNReal).toReal)]
    simpa using hf⟩

def L12.mkOfSummable (f : ℕ × ℕ → ℂ) (hf : Summable (fun p => ‖f p‖)) : L12 :=
  ⟨f, by
    change Memℓp f 1
    rw [memℓp_gen_iff (by simp : (0 : ℝ) < (1 : ENNReal).toReal)]
    simpa using hf⟩

lemma L1.norm_mkOfSummable (f : ℕ → ℂ) (hf : Summable (fun k => ‖f k‖)) :
    ‖L1.mkOfSummable f hf‖ = ∑' k : ℕ, ‖f k‖ := L1.norm_eq _

lemma L12.norm_mkOfSummable (f : ℕ × ℕ → ℂ) (hf : Summable (fun p => ‖f p‖)) :
    ‖L12.mkOfSummable f hf‖ = ∑' p : ℕ × ℕ, ‖f p‖ := L12.norm_eq _

lemma L1.sum_apply {ι' : Type*} (S : Finset ι') (F : ι' → L1) (m : ℕ) :
    (∑ i ∈ S, F i) m = ∑ i ∈ S, F i m := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a S ha ih => rw [Finset.sum_cons, Finset.sum_cons, lp.coeFn_add, Pi.add_apply, ih]

lemma L12.sum_apply {ι' : Type*} (S : Finset ι') (F : ι' → L12) (p : ℕ × ℕ) :
    (∑ i ∈ S, F i) p = ∑ i ∈ S, F i p := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a S ha ih => rw [Finset.sum_cons, Finset.sum_cons, lp.coeFn_add, Pi.add_apply, ih]

lemma range_eq_Ico_zero (n : ℕ) : Finset.range n = Finset.Ico 0 n := by
  ext x; simp

def eb (k : ℕ) : L1 := lp.single 1 k (1 : ℂ)
def eb2 (i j : ℕ) : L12 := lp.single 1 (i, j) (1 : ℂ)

lemma eb_apply (k m : ℕ) : eb k m = if m = k then 1 else 0 := by
  simp [eb, Pi.single_apply]

lemma eb2_apply (i j r s : ℕ) : eb2 i j (r, s) = if r = i ∧ s = j then 1 else 0 := by
  simp [eb2, Pi.single_apply, Prod.ext_iff]

lemma norm_eb (k : ℕ) : ‖eb k‖ = 1 := by
  simp [eb, lp.norm_single]

lemma norm_eb2 (i j : ℕ) : ‖eb2 i j‖ = 1 := by
  simp [eb2, lp.norm_single]

/-- General Tonelli helper on nonnegative real functions using `ENNReal.tsum_comm`. -/
lemma summable_and_tsum_le_of_nonneg {α β : Type*} (F : α → β → ℝ) (C : ℝ)
    (hF : ∀ a b, 0 ≤ F a b)
    (hinner : ∀ b, HasSum (fun a => F a b) (∑' a, F a b))
    (houter : HasSum (fun b => ∑' a, F a b) C) :
    Summable (fun a => ∑' b, F a b) ∧ (∑' a, ∑' b, F a b) ≤ C := by
  have h1 : ∑' a, ENNReal.ofReal (∑' b, F a b) ≤ ENNReal.ofReal C := by
    have hle_b : ∀ a, ENNReal.ofReal (∑' b, F a b) ≤ ∑' b, ENNReal.ofReal (F a b) := fun a => by
      by_cases hs : Summable (fun b => F a b)
      · rw [ENNReal.ofReal_tsum_of_nonneg (hF a) hs]
      · rw [tsum_eq_zero_of_not_summable hs, ENNReal.ofReal_zero]; exact bot_le
    calc ∑' a, ENNReal.ofReal (∑' b, F a b)
        ≤ ∑' a, ∑' b, ENNReal.ofReal (F a b) := ENNReal.tsum_le_tsum hle_b
      _ = ∑' b, ∑' a, ENNReal.ofReal (F a b) := ENNReal.tsum_comm
      _ = ∑' b, ENNReal.ofReal (∑' a, F a b) := by
          congr 1; ext b; exact (ENNReal.ofReal_tsum_of_nonneg (fun a => hF a b) (hinner b).summable).symm
      _ = ENNReal.ofReal C := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun b => tsum_nonneg fun a => hF a b) houter.summable,
            houter.tsum_eq]
  have hC0 : 0 ≤ C := hasSum_le (fun _ => tsum_nonneg fun _ => hF _ _) hasSum_zero houter
  have hfin : ∀ s : Finset α, ∑ a ∈ s, ∑' b, F a b ≤ C := fun s => by
    rw [← ENNReal.ofReal_le_ofReal_iff hC0,
      ENNReal.ofReal_sum_of_nonneg fun a _ => tsum_nonneg (hF a)]
    exact (ENNReal.sum_le_tsum s).trans h1
  have hs : Summable (fun a => ∑' b, F a b) :=
    summable_of_sum_le (fun a => tsum_nonneg (hF a)) hfin
  exact ⟨hs, hs.tsum_le_of_sum_le hfin⟩

/-- Product of two nonnegative summable families on `α × β`. -/
lemma summable_mul_prod_nonneg {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hf : Summable f) (hg : Summable g) (hf0 : ∀ a, 0 ≤ f a) (hg0 : ∀ b, 0 ≤ g b) :
    Summable (fun p : α × β => f p.1 * g p.2) ∧
    (∑' p : α × β, f p.1 * g p.2) = (∑' a, f a) * (∑' b, g b) := by
  have hs : Summable (fun p : α × β => f p.1 * g p.2) :=
    hf.mul_of_nonneg hg hf0 hg0
  refine ⟨hs, ?_⟩
  have h1 : ENNReal.ofReal (∑' p : α × β, f p.1 * g p.2) =
      ENNReal.ofReal ((∑' a, f a) * (∑' b, g b)) := by
    have hL : ENNReal.ofReal (∑' p : α × β, f p.1 * g p.2) =
        ∑' p : α × β, ENNReal.ofReal (f p.1 * g p.2) :=
      ENNReal.ofReal_tsum_of_nonneg (f := fun p : α × β => f p.1 * g p.2)
        (fun p => mul_nonneg (hf0 p.1) (hg0 p.2)) hs
    rw [hL, ENNReal.tsum_prod']
    have hmul : ∀ a b, ENNReal.ofReal (f a * g b) = ENNReal.ofReal (f a) * ENNReal.ofReal (g b) :=
      fun a b => ENNReal.ofReal_mul (hf0 a)
    simp_rw [hmul, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    rw [ENNReal.ofReal_mul (tsum_nonneg hf0),
      ENNReal.ofReal_tsum_of_nonneg hf0 hf, ENNReal.ofReal_tsum_of_nonneg hg0 hg]
  exact (ENNReal.ofReal_eq_ofReal_iff
    (tsum_nonneg fun p : α × β => mul_nonneg (hf0 p.1) (hg0 p.2))
    (mul_nonneg (tsum_nonneg hf0) (tsum_nonneg hg0))).mp h1

/-- Multiplication map `πL : L12 →L[ℂ] L1`, `(πL w)(k) = ∑_{i,j} w(i,j) coeff(i,j,k)`. -/
lemma summable_piL_term (w : L12) (k : ℕ) :
    Summable (fun p : ℕ × ℕ => w p * (coeff p.1 p.2 k : ℂ)) := by
  refine Summable.of_norm_bounded (L12.summable_norm w) fun p => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (coeff_nonneg _ _ _)]
  exact mul_le_of_le_one_right (norm_nonneg _) (coeff_le_one _ _ _)

lemma summable_piL_norm (w : L12) :
    Summable (fun k : ℕ => ‖∑' p : ℕ × ℕ, w p * (coeff p.1 p.2 k : ℂ)‖) ∧
    (∑' k : ℕ, ‖∑' p : ℕ × ℕ, w p * (coeff p.1 p.2 k : ℂ)‖) ≤ ‖w‖ := by
  have hton := summable_and_tsum_le_of_nonneg (fun (k : ℕ) (p : ℕ × ℕ) => ‖w p‖ * coeff p.1 p.2 k) ‖w‖
    (fun k p => mul_nonneg (norm_nonneg _) (coeff_nonneg _ _ _))
    (fun p => by
      have h := (hasSum_coeff p.1 p.2).mul_left ‖w p‖
      simpa [h.tsum_eq] using h)
    (by
      have heq : (fun p : ℕ × ℕ => ∑' k : ℕ, ‖w p‖ * coeff p.1 p.2 k) = fun p => ‖w p‖ := by
        ext p; rw [tsum_mul_left, tsum_coeff, mul_one]
      rw [heq, L12.norm_eq]
      exact (L12.summable_norm w).hasSum)
  have hle : ∀ k, ‖∑' p : ℕ × ℕ, w p * (coeff p.1 p.2 k : ℂ)‖ ≤
      ∑' p : ℕ × ℕ, ‖w p‖ * coeff p.1 p.2 k := fun k => by
    calc ‖∑' p : ℕ × ℕ, w p * (coeff p.1 p.2 k : ℂ)‖
        ≤ ∑' p : ℕ × ℕ, ‖w p * (coeff p.1 p.2 k : ℂ)‖ :=
          norm_tsum_le_tsum_norm (summable_piL_term w k).norm
      _ = ∑' p : ℕ × ℕ, ‖w p‖ * coeff p.1 p.2 k := by
          congr 1; ext p; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (coeff_nonneg _ _ _)]
  have hs : Summable (fun k => ‖∑' p : ℕ × ℕ, w p * (coeff p.1 p.2 k : ℂ)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hton.1
  exact ⟨hs, (hs.tsum_le_tsum hle hton.1).trans hton.2⟩

def πL : L12 →L[ℂ] L1 :=
  LinearMap.mkContinuous
    { toFun := fun w => L1.mkOfSummable (fun k => ∑' p : ℕ × ℕ, w p * (coeff p.1 p.2 k : ℂ))
        (summable_piL_norm w).1
      map_add' := fun w₁ w₂ => by
        ext k
        change ∑' p : ℕ × ℕ, (w₁ p + w₂ p) * (coeff p.1 p.2 k : ℂ) =
          (∑' p : ℕ × ℕ, w₁ p * (coeff p.1 p.2 k : ℂ)) + ∑' p : ℕ × ℕ, w₂ p * (coeff p.1 p.2 k : ℂ)
        simp_rw [add_mul]
        exact (summable_piL_term w₁ k).tsum_add (summable_piL_term w₂ k)
      map_smul' := fun c w => by
        ext k
        change ∑' p : ℕ × ℕ, (c * w p) * (coeff p.1 p.2 k : ℂ) =
          c * ∑' p : ℕ × ℕ, w p * (coeff p.1 p.2 k : ℂ)
        simp_rw [mul_assoc, tsum_mul_left] }
    1 fun w => by
      rw [one_mul, L1.norm_eq]
      exact (summable_piL_norm w).2

lemma πL_apply (w : L12) (k : ℕ) : πL w k = ∑' p : ℕ × ℕ, w p * (coeff p.1 p.2 k : ℂ) := rfl

lemma opNorm_πL_le : ‖πL‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
    rw [one_mul, L1.norm_eq]; exact (summable_piL_norm w).2

lemma πL_eb2_apply (i j k : ℕ) : πL (eb2 i j) k = (coeff i j k : ℂ) := by
  rw [πL_apply, tsum_eq_single (i, j)]
  · simp [eb2_apply]
  · intro p hp
    rcases p with ⟨r, s⟩
    have : ¬ (r = i ∧ s = j) := fun ⟨hr, hs⟩ => hp (by subst hr; subst hs; rfl)
    simp [eb2_apply, this]

lemma πL_eb2 (i j : ℕ) :
    πL (eb2 i j) = ∑ k ∈ Finset.range (max i j + 1), (coeff i j k : ℂ) • eb k := by
  ext m
  rw [πL_eb2_apply, L1.sum_apply]
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hm : m < max i j + 1
  · rw [Finset.sum_eq_single m]
    · simp [eb_apply]
    · intro k _ hkm; simp [eb_apply, Ne.symm hkm]
    · intro h; exact absurd (Finset.mem_range.mpr hm) h
  · rw [coeff_zero_of_gt (by omega), Complex.ofReal_zero]
    symm
    refine Finset.sum_eq_zero fun k hk => ?_
    have : m ≠ k := by rw [Finset.mem_range] at hk; omega
    simp [eb_apply, this]

/-- Bilinear tensor product `tensor2 : L1 →L[ℂ] (L1 →L[ℂ] L12)`, `(tensor2 a b)(i, j) = a i * b j`. -/
lemma summable_tensor2 (a b : L1) :
    Summable (fun p : ℕ × ℕ => ‖a p.1 * b p.2‖) ∧ (∑' p : ℕ × ℕ, ‖a p.1 * b p.2‖) = ‖a‖ * ‖b‖ := by
  have h := summable_mul_prod_nonneg (L1.summable_norm a) (L1.summable_norm b)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  simp_rw [norm_mul]
  rw [L1.norm_eq, L1.norm_eq]
  exact h

def tensor2Left (a : L1) : L1 →L[ℂ] L12 :=
  LinearMap.mkContinuous
    { toFun := fun b => L12.mkOfSummable (fun p => a p.1 * b p.2) (summable_tensor2 a b).1
      map_add' := fun b₁ b₂ => by ext ⟨i, j⟩; exact mul_add _ _ _
      map_smul' := fun c b => by ext ⟨i, j⟩; change a i * (c * b j) = c * (a i * b j); ring }
    ‖a‖ fun b => by
      rw [L12.norm_eq]
      exact le_of_eq (summable_tensor2 a b).2

def tensor2 : L1 →L[ℂ] (L1 →L[ℂ] L12) :=
  LinearMap.mkContinuous
    { toFun := tensor2Left
      map_add' := fun a₁ a₂ => by ext b ⟨i, j⟩; exact add_mul _ _ _
      map_smul' := fun c a => by ext b ⟨i, j⟩; exact mul_assoc _ _ _ }
    1 fun a => by
      rw [one_mul]
      change ‖tensor2Left a‖ ≤ ‖a‖
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun b => by
        rw [L12.norm_eq]
        exact le_of_eq (summable_tensor2 a b).2

lemma tensor2_apply (a b : L1) (i j : ℕ) : tensor2 a b (i, j) = a i * b j := rfl

lemma norm_tensor2 (a b : L1) : ‖tensor2 a b‖ = ‖a‖ * ‖b‖ := by
  rw [L12.norm_eq]
  exact (summable_tensor2 a b).2

lemma tensor2_eb (i j : ℕ) : tensor2 (eb i) (eb j) = eb2 i j := by
  ext ⟨r, s⟩
  rw [tensor2_apply, eb_apply, eb_apply, eb2_apply]
  split_ifs <;> simp_all

/-- Convolution multiplication `mulL1 : L1 →L[ℂ] (L1 →L[ℂ] L1)`, `mulL1 a b = πL (tensor2 a b)`. -/
def mulL1 : L1 →L[ℂ] (L1 →L[ℂ] L1) :=
  ((ContinuousLinearMap.compL ℂ L1 L12 L1) πL).comp tensor2

lemma mulL1_def (a b : L1) : mulL1 a b = πL (tensor2 a b) := rfl

lemma mulL1_apply (a b : L1) (k : ℕ) :
    mulL1 a b k = ∑' p : ℕ × ℕ, a p.1 * b p.2 * (coeff p.1 p.2 k : ℂ) := rfl

lemma norm_mulL1_le (a b : L1) : ‖mulL1 a b‖ ≤ ‖a‖ * ‖b‖ := by
  calc ‖πL (tensor2 a b)‖ ≤ ‖πL‖ * ‖tensor2 a b‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * (‖a‖ * ‖b‖) := by rw [norm_tensor2]; exact mul_le_mul_of_nonneg_right opNorm_πL_le (by positivity)
    _ = ‖a‖ * ‖b‖ := one_mul _

lemma mulL1_eb (i j : ℕ) :
    mulL1 (eb i) (eb j) = ∑ k ∈ Finset.range (max i j + 1), (coeff i j k : ℂ) • eb k := by
  rw [mulL1_def, tensor2_eb, πL_eb2]

lemma mulL1_eb_zero_left (a : L1) : mulL1 (eb 0) a = a := by
  ext k
  rw [mulL1_apply, tsum_eq_single (0, k)]
  · simp [eb_apply, coeff_zero_left]
  · intro ⟨i, j⟩ hij
    by_cases hi : i = 0
    · subst hi
      have hjk : j ≠ k := fun h => hij (by subst h; rfl)
      simp [eb_apply, coeff_zero_left, Ne.symm hjk]
    · simp [eb_apply, hi]

lemma mulL1_comm (a b : L1) : mulL1 a b = mulL1 b a := by
  ext k
  rw [mulL1_apply, mulL1_apply]
  have heq := (Equiv.prodComm ℕ ℕ).tsum_eq (fun p : ℕ × ℕ => b p.1 * a p.2 * (coeff p.1 p.2 k : ℂ))
  rw [← heq]
  congr 1; ext ⟨i, j⟩; simp [coeff_comm, mul_comm]

lemma mulL1_eb_zero_right (a : L1) : mulL1 a (eb 0) = a := by
  rw [mulL1_comm, mulL1_eb_zero_left]

lemma L1.ext_on_eb {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f g : L1 →L[ℂ] E) (h : ∀ k : ℕ, f (eb k) = g (eb k)) : f = g := by
  ext a
  have hsum : HasSum (fun k : ℕ => a k • eb k) a := by
    have hs := lp.hasSum_single (p := (1 : ENNReal)) (by simp : (1 : ENNReal) ≠ ⊤) a
    refine hs.congr_fun fun k => ?_
    ext m
    simp [eb, lp.coeFn_smul, Pi.single_apply]
  have hf : HasSum (fun k : ℕ => f (a k • eb k)) (f a) := hsum.map f f.continuous
  have hg : HasSum (fun k : ℕ => g (a k • eb k)) (g a) := hsum.map g g.continuous
  have heq : (fun k => f (a k • eb k)) = fun k => g (a k • eb k) := by
    ext k; simp [h k]
  rw [heq] at hf
  exact hf.unique hg

lemma L12.ext_on_eb2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f g : L12 →L[ℂ] E) (h : ∀ i j : ℕ, f (eb2 i j) = g (eb2 i j)) : f = g := by
  ext w
  have hsum : HasSum (fun p : ℕ × ℕ => w p • eb2 p.1 p.2) w := by
    have hs := lp.hasSum_single (p := (1 : ENNReal)) (by simp : (1 : ENNReal) ≠ ⊤) w
    refine hs.congr_fun fun ⟨i, j⟩ => ?_
    ext ⟨r, s⟩
    simp [eb2, lp.coeFn_smul, Pi.single_apply]
  have hf : HasSum (fun p : ℕ × ℕ => f (w p • eb2 p.1 p.2)) (f w) := hsum.map f f.continuous
  have hg : HasSum (fun p : ℕ × ℕ => g (w p • eb2 p.1 p.2)) (g w) := hsum.map g g.continuous
  have heq : (fun p => f (w p • eb2 p.1 p.2)) = fun p => g (w p • eb2 p.1 p.2) := by
    ext ⟨i, j⟩; simp [h i j]
  rw [heq] at hf
  exact hf.unique hg

lemma mulL1_assoc_eb (i j l : ℕ) : mulL1 (mulL1 (eb i) (eb j)) (eb l) = mulL1 (eb i) (mulL1 (eb j) (eb l)) := by
  ext k
  have hL : mulL1 (mulL1 (eb i) (eb j)) (eb l) k =
      ∑ m ∈ Finset.range (max i j + 1), (coeff i j m * coeff m l k : ℂ) := by
    rw [mulL1_eb]
    have hmap : mulL1 (∑ m ∈ Finset.range (max i j + 1), (coeff i j m : ℂ) • eb m) (eb l) =
        ∑ m ∈ Finset.range (max i j + 1), (coeff i j m : ℂ) • mulL1 (eb m) (eb l) := by
      simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply]
    rw [hmap, L1.sum_apply]
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mulL1_def, tensor2_eb, πL_eb2_apply]
  have hR : mulL1 (eb i) (mulL1 (eb j) (eb l)) k =
      ∑ m ∈ Finset.range (max j l + 1), (coeff i m k * coeff j l m : ℂ) := by
    rw [mulL1_eb, map_sum, L1.sum_apply]
    simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mulL1_def, tensor2_eb, πL_eb2_apply]
    ring
  rw [hL, hR]
  exact_mod_cast coeff_assoc i j l k

lemma mulL1_assoc (a b c : L1) : mulL1 (mulL1 a b) c = mulL1 a (mulL1 b c) := by
  have h1 : ∀ i j : ℕ, (mulL1 (mulL1 (eb i) (eb j))) = (mulL1 (eb i)).comp (mulL1 (eb j)) := fun i j =>
    L1.ext_on_eb _ _ fun l => mulL1_assoc_eb i j l
  have h2 : ∀ i : ℕ, ∀ b' c' : L1, mulL1 (mulL1 (eb i) b') c' = mulL1 (eb i) (mulL1 b' c') := by
    intro i b' c'
    have hf : ContinuousLinearMap.comp (mulL1 c') (mulL1 (eb i)) =
        ContinuousLinearMap.comp (mulL1 (eb i)) (mulL1 c') := by
      refine L1.ext_on_eb _ _ fun j => ?_
      simp only [ContinuousLinearMap.comp_apply]
      rw [mulL1_comm c' _, mulL1_comm c' _, ← ContinuousLinearMap.comp_apply (mulL1 (eb i)), ← h1 i j]
    have := congrArg (fun T : L1 →L[ℂ] L1 => T b') hf
    simpa [mulL1_comm c'] using this
  have h3 : ContinuousLinearMap.comp (mulL1 c) (mulL1 b) = mulL1 (mulL1 b c) := by
    refine L1.ext_on_eb _ _ fun i => ?_
    simp only [ContinuousLinearMap.comp_apply]
    rw [mulL1_comm b (eb i), mulL1_comm c _, h2 i b c, mulL1_comm (eb i)]
  have := congrArg (fun T : L1 →L[ℂ] L1 => T a) h3
  simp only [ContinuousLinearMap.comp_apply] at this
  rw [mulL1_comm b a, mulL1_comm c _, mulL1_comm (mulL1 b c) a] at this
  exact this

/-! ### Left and right `L1`-actions on `L12` -/

lemma summable_lmul2_term (a : L1) (w : L12) (i j : ℕ) :
    Summable (fun p : ℕ × ℕ => a p.1 * w (p.2, j) * (coeff p.1 p.2 i : ℂ)) := by
  have hprod : Summable (fun p : ℕ × ℕ => ‖a p.1‖ * ‖w (p.2, j)‖) :=
    (L1.summable_norm a).mul_of_nonneg
      ((L12.summable_norm w).comp_injective fun r s h => (Prod.mk.inj h).1)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  refine Summable.of_norm_bounded hprod fun p => ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (coeff_nonneg _ _ _)]
  exact mul_le_of_le_one_right (by positivity) (coeff_le_one _ _ _)

lemma summable_lmul2_norm (a : L1) (w : L12) :
    Summable (fun q : ℕ × ℕ => ‖∑' p : ℕ × ℕ, a p.1 * w (p.2, q.2) * (coeff p.1 p.2 q.1 : ℂ)‖) ∧
    (∑' q : ℕ × ℕ, ‖∑' p : ℕ × ℕ, a p.1 * w (p.2, q.2) * (coeff p.1 p.2 q.1 : ℂ)‖) ≤ ‖a‖ * ‖w‖ := by
  let F : (ℕ × ℕ) → (ℕ × (ℕ × ℕ)) → ℝ := fun q u =>
    if q.2 = u.2.2 then ‖a u.1‖ * ‖w u.2‖ * coeff u.1 u.2.1 q.1 else 0
  have hF0 : ∀ q u, 0 ≤ F q u := fun q u => by
    dsimp [F]; split_ifs
    · exact mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (coeff_nonneg _ _ _)
    · exact le_rfl
  have hinner : ∀ u : ℕ × (ℕ × ℕ), HasSum (fun q : ℕ × ℕ => F q u) (‖a u.1‖ * ‖w u.2‖) := by
    intro ⟨r, s, j⟩
    have h1 := (hasSum_coeff r s).mul_left (‖a r‖ * ‖w (s, j)‖)
    rw [mul_one] at h1
    have hinj : Function.Injective (fun i : ℕ => (i, j)) := fun i₁ i₂ h => (Prod.mk.inj h).1
    refine (Function.Injective.hasSum_iff hinj (f := fun q : ℕ × ℕ => F q (r, s, j)) ?_).mp ?_
    · intro ⟨i, j'⟩ hmem
      simp only [Set.mem_range, not_exists] at hmem
      have hjne : j' ≠ j := fun h => hmem i (by subst h; rfl)
      simp [F, hjne]
    · simpa [F, Function.comp_def] using h1
  have houter : HasSum (fun u : ℕ × (ℕ × ℕ) => ∑' q : ℕ × ℕ, F q u) (‖a‖ * ‖w‖) := by
    have heq : (fun u : ℕ × (ℕ × ℕ) => ∑' q : ℕ × ℕ, F q u) = fun u => ‖a u.1‖ * ‖w u.2‖ := by
      ext u; exact (hinner u).tsum_eq
    rw [heq]
    have hmp := summable_mul_prod_nonneg (L1.summable_norm a) (L12.summable_norm w)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    rw [L1.norm_eq, L12.norm_eq, ← hmp.2]
    exact hmp.1.hasSum
  have hton := summable_and_tsum_le_of_nonneg F (‖a‖ * ‖w‖) hF0
    (fun u => by rw [(hinner u).tsum_eq]; exact hinner u) houter
  have hsum_F_eq : ∀ q : ℕ × ℕ, ∑' u : ℕ × (ℕ × ℕ), F q u =
      ∑' p : ℕ × ℕ, ‖a p.1‖ * ‖w (p.2, q.2)‖ * coeff p.1 p.2 q.1 := by
    intro ⟨i, j⟩
    let emb : ℕ × ℕ → ℕ × (ℕ × ℕ) := fun p => (p.1, (p.2, j))
    have hinj : Function.Injective emb := fun p₁ p₂ h => by
      simp only [emb, Prod.mk.injEq] at h
      exact Prod.ext h.1 h.2.1
    have hs_p : Summable (fun p : ℕ × ℕ => ‖a p.1‖ * ‖w (p.2, j)‖ * coeff p.1 p.2 i) := by
      have hterm := (summable_lmul2_term a w i j).norm
      refine hterm.congr fun p => ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (coeff_nonneg _ _ _)]
    have hhas : HasSum (fun u : ℕ × (ℕ × ℕ) => F (i, j) u)
        (∑' p : ℕ × ℕ, ‖a p.1‖ * ‖w (p.2, j)‖ * coeff p.1 p.2 i) := by
      refine (Function.Injective.hasSum_iff hinj (f := fun u => F (i, j) u) ?_).mp ?_
      · intro ⟨r, s, j'⟩ hmem
        have hjne : j ≠ j' := fun h => hmem ⟨(r, s), by subst h; rfl⟩
        dsimp only [F]; rw [if_neg hjne]
      · simpa [F, emb, Function.comp_def] using hs_p.hasSum
    exact hhas.tsum_eq
  have hle : ∀ q : ℕ × ℕ, ‖∑' p : ℕ × ℕ, a p.1 * w (p.2, q.2) * (coeff p.1 p.2 q.1 : ℂ)‖ ≤
      ∑' u : ℕ × (ℕ × ℕ), F q u := fun ⟨i, j⟩ => by
    rw [hsum_F_eq (i, j)]
    calc ‖∑' p : ℕ × ℕ, a p.1 * w (p.2, j) * (coeff p.1 p.2 i : ℂ)‖
        ≤ ∑' p : ℕ × ℕ, ‖a p.1 * w (p.2, j) * (coeff p.1 p.2 i : ℂ)‖ :=
          norm_tsum_le_tsum_norm (summable_lmul2_term a w i j).norm
      _ = ∑' p : ℕ × ℕ, ‖a p.1‖ * ‖w (p.2, j)‖ * coeff p.1 p.2 i := by
          congr 1; ext p; rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (coeff_nonneg _ _ _)]
  have hs : Summable (fun q : ℕ × ℕ => ‖∑' p : ℕ × ℕ, a p.1 * w (p.2, q.2) * (coeff p.1 p.2 q.1 : ℂ)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hton.1
  exact ⟨hs, (hs.tsum_le_tsum hle hton.1).trans hton.2⟩

def lmul2Left (a : L1) : L12 →L[ℂ] L12 :=
  LinearMap.mkContinuous
    { toFun := fun w => L12.mkOfSummable
        (fun q => ∑' p : ℕ × ℕ, a p.1 * w (p.2, q.2) * (coeff p.1 p.2 q.1 : ℂ))
        (summable_lmul2_norm a w).1
      map_add' := fun w₁ w₂ => by
        ext ⟨i, j⟩
        change ∑' p : ℕ × ℕ, a p.1 * (w₁ (p.2, j) + w₂ (p.2, j)) * (coeff p.1 p.2 i : ℂ) =
          (∑' p : ℕ × ℕ, a p.1 * w₁ (p.2, j) * (coeff p.1 p.2 i : ℂ)) +
          ∑' p : ℕ × ℕ, a p.1 * w₂ (p.2, j) * (coeff p.1 p.2 i : ℂ)
        have hrew : (fun p : ℕ × ℕ => a p.1 * (w₁ (p.2, j) + w₂ (p.2, j)) * (coeff p.1 p.2 i : ℂ)) =
            fun p => a p.1 * w₁ (p.2, j) * (coeff p.1 p.2 i : ℂ) +
              a p.1 * w₂ (p.2, j) * (coeff p.1 p.2 i : ℂ) := by ext p; ring
        rw [hrew]
        exact (summable_lmul2_term a w₁ i j).tsum_add (summable_lmul2_term a w₂ i j)
      map_smul' := fun c w => by
        ext ⟨i, j⟩
        change ∑' p : ℕ × ℕ, a p.1 * (c * w (p.2, j)) * (coeff p.1 p.2 i : ℂ) =
          c * ∑' p : ℕ × ℕ, a p.1 * w (p.2, j) * (coeff p.1 p.2 i : ℂ)
        have hrew : (fun p : ℕ × ℕ => a p.1 * (c * w (p.2, j)) * (coeff p.1 p.2 i : ℂ)) =
            fun p => c * (a p.1 * w (p.2, j) * (coeff p.1 p.2 i : ℂ)) := by ext p; ring
        rw [hrew, tsum_mul_left] }
    ‖a‖ fun w => by
      rw [L12.norm_eq]
      exact (summable_lmul2_norm a w).2

def lmul2 : L1 →L[ℂ] (L12 →L[ℂ] L12) :=
  LinearMap.mkContinuous
    { toFun := lmul2Left
      map_add' := fun a₁ a₂ => by
        ext w ⟨i, j⟩
        change ∑' p : ℕ × ℕ, (a₁ p.1 + a₂ p.1) * w (p.2, j) * (coeff p.1 p.2 i : ℂ) =
          (∑' p : ℕ × ℕ, a₁ p.1 * w (p.2, j) * (coeff p.1 p.2 i : ℂ)) +
          ∑' p : ℕ × ℕ, a₂ p.1 * w (p.2, j) * (coeff p.1 p.2 i : ℂ)
        have hrew : (fun p : ℕ × ℕ => (a₁ p.1 + a₂ p.1) * w (p.2, j) * (coeff p.1 p.2 i : ℂ)) =
            fun p => a₁ p.1 * w (p.2, j) * (coeff p.1 p.2 i : ℂ) +
              a₂ p.1 * w (p.2, j) * (coeff p.1 p.2 i : ℂ) := by ext p; ring
        rw [hrew]
        exact (summable_lmul2_term a₁ w i j).tsum_add (summable_lmul2_term a₂ w i j)
      map_smul' := fun c a => by
        ext w ⟨i, j⟩
        change ∑' p : ℕ × ℕ, (c * a p.1) * w (p.2, j) * (coeff p.1 p.2 i : ℂ) =
          c * ∑' p : ℕ × ℕ, a p.1 * w (p.2, j) * (coeff p.1 p.2 i : ℂ)
        have hrew : (fun p : ℕ × ℕ => (c * a p.1) * w (p.2, j) * (coeff p.1 p.2 i : ℂ)) =
            fun p => c * (a p.1 * w (p.2, j) * (coeff p.1 p.2 i : ℂ)) := by ext p; ring
        rw [hrew, tsum_mul_left] }
    1 fun a => by
      rw [one_mul]
      change ‖lmul2Left a‖ ≤ ‖a‖
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun w => by
        rw [L12.norm_eq]; exact (summable_lmul2_norm a w).2

/-- Swap automorphism `swapL12 : L12 →L[ℂ] L12` sending `w(i, j)` to `w(j, i)`. -/
def swapL12 : L12 →L[ℂ] L12 :=
  LinearMap.mkContinuous
    { toFun := fun w => L12.mkOfSummable (fun p => w p.swap)
        ((Equiv.prodComm ℕ ℕ).summable_iff.mpr (L12.summable_norm w))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 fun w => by
      rw [one_mul, L12.norm_eq, L12.norm_eq]
      exact le_of_eq ((Equiv.prodComm ℕ ℕ).tsum_eq (fun p : ℕ × ℕ => ‖w p‖))

lemma swapL12_swapL12 (w : L12) : swapL12 (swapL12 w) = w := by
  ext ⟨i, j⟩; rfl

lemma swapL12_eb2 (i j : ℕ) : swapL12 (eb2 i j) = eb2 j i := by
  ext ⟨r, s⟩; simp [swapL12, L12.mkOfSummable, eb2_apply, and_comm]

lemma norm_swapL12_le : ‖swapL12‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
    rw [one_mul, L12.norm_eq, L12.norm_eq]
    exact le_of_eq ((Equiv.prodComm ℕ ℕ).tsum_eq (fun p : ℕ × ℕ => ‖w p‖))

/-- Right action `rmul2 a w = swap (lmul2 a (swap w))` (using commutativity of `L1`!). -/
def rmul2 : L1 →L[ℂ] (L12 →L[ℂ] L12) :=
  ((ContinuousLinearMap.compL ℂ L12 L12 L12).flip swapL12).comp
    (((ContinuousLinearMap.compL ℂ L12 L12 L12) swapL12).comp lmul2)

lemma rmul2_def (a : L1) (w : L12) : rmul2 a w = swapL12 (lmul2 a (swapL12 w)) := rfl

lemma norm_lmul2_le (a : L1) (w : L12) : ‖lmul2 a w‖ ≤ ‖a‖ * ‖w‖ := by
  rw [L12.norm_eq]; exact (summable_lmul2_norm a w).2

lemma norm_rmul2_le (a : L1) (w : L12) : ‖rmul2 a w‖ ≤ ‖a‖ * ‖w‖ := by
  rw [rmul2_def]
  calc ‖swapL12 (lmul2 a (swapL12 w))‖
      ≤ ‖swapL12‖ * ‖lmul2 a (swapL12 w)‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * (‖a‖ * ‖swapL12 w‖) :=
        mul_le_mul norm_swapL12_le (norm_lmul2_le a _) (norm_nonneg _) zero_le_one
    _ ≤ 1 * (‖a‖ * (‖swapL12‖ * ‖w‖)) := by
        gcongr; exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * (‖a‖ * (1 * ‖w‖)) := by gcongr; exact norm_swapL12_le
    _ = ‖a‖ * ‖w‖ := by ring

lemma lmul2_eb_eb2 (r i j : ℕ) :
    lmul2 (eb r) (eb2 i j) = ∑ k ∈ Finset.range (max r i + 1), (coeff r i k : ℂ) • eb2 k j := by
  ext ⟨a, b⟩
  change ∑' p : ℕ × ℕ, eb r p.1 * eb2 i j (p.2, b) * (coeff p.1 p.2 a : ℂ) =
    (∑ k ∈ Finset.range (max r i + 1), (coeff r i k : ℂ) • eb2 k j) (a, b)
  rw [L12.sum_apply]
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hb : b = j
  · subst hb
    rw [tsum_eq_single (r, i)]
    · simp only [eb_apply, ↓reduceIte, eb2_apply, and_self, one_mul]
      by_cases ha : a < max r i + 1
      · rw [Finset.sum_eq_single a]
        · simp
        · intro k _ hka; simp [Ne.symm hka]
        · intro h; exact absurd (Finset.mem_range.mpr ha) h
      · rw [coeff_zero_of_gt (by omega), Complex.ofReal_zero]
        symm
        refine Finset.sum_eq_zero fun k hk => ?_
        have : a ≠ k := by rw [Finset.mem_range] at hk; omega
        simp [this]
    · intro ⟨p1, p2⟩ hp
      by_cases h1 : p1 = r
      · subst h1
        have h2 : p2 ≠ i := fun h => hp (by subst h; rfl)
        simp [eb2_apply, h2]
      · simp [eb_apply, h1]
  · have hL : ∑' p : ℕ × ℕ, eb r p.1 * eb2 i j (p.2, b) * (coeff p.1 p.2 a : ℂ) = 0 := by
      have hz : (fun p : ℕ × ℕ => eb r p.1 * eb2 i j (p.2, b) * (coeff p.1 p.2 a : ℂ)) = fun _ => 0 := by
        ext p; simp [eb2_apply, hb]
      rw [hz, tsum_zero]
    rw [hL]; symm
    exact Finset.sum_eq_zero fun k _ => by simp [eb2_apply, hb]

lemma rmul2_eb_eb2 (r i j : ℕ) :
    rmul2 (eb r) (eb2 i j) = ∑ k ∈ Finset.range (max r j + 1), (coeff r j k : ℂ) • eb2 i k := by
  rw [rmul2_def, swapL12_eb2, lmul2_eb_eb2, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, swapL12_eb2]

lemma lmul2_tensor2 (a x y : L1) : lmul2 a (tensor2 x y) = tensor2 (mulL1 a x) y := by
  have h1 : ∀ r i j : ℕ, lmul2 (eb r) (tensor2 (eb i) (eb j)) = tensor2 (mulL1 (eb r) (eb i)) (eb j) := by
    intro r i j
    rw [tensor2_eb, lmul2_eb_eb2, mulL1_eb]
    have hmap : tensor2 (∑ k ∈ Finset.range (max r i + 1), (coeff r i k : ℂ) • eb k) (eb j) =
        ∑ k ∈ Finset.range (max r i + 1), (coeff r i k : ℂ) • tensor2 (eb k) (eb j) := by
      simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply]
    rw [hmap]
    refine Finset.sum_congr rfl fun k _ => by rw [tensor2_eb]
  have h2 : ∀ r i : ℕ, (lmul2 (eb r)).comp (tensor2 (eb i)) = tensor2 (mulL1 (eb r) (eb i)) := fun r i =>
    L1.ext_on_eb _ _ fun j => h1 r i j
  have h3 : ∀ r : ℕ, ∀ x' : L1, lmul2 (eb r) (tensor2 x' y) = tensor2 (mulL1 (eb r) x') y := by
    intro r x'
    have hclm : ((lmul2 (eb r)).comp (ContinuousLinearMap.flip tensor2 y)) =
        (ContinuousLinearMap.flip tensor2 y).comp (mulL1 (eb r)) := by
      refine L1.ext_on_eb _ _ fun i => ?_
      exact congrArg (fun T : L1 →L[ℂ] L12 => T y) (h2 r i)
    exact congrArg (fun T : L1 →L[ℂ] L12 => T x') hclm
  have hclm2 : ContinuousLinearMap.flip lmul2 (tensor2 x y) =
      (ContinuousLinearMap.flip tensor2 y).comp (ContinuousLinearMap.flip mulL1 x) :=
    L1.ext_on_eb _ _ fun r => h3 r x
  exact congrArg (fun T : L1 →L[ℂ] L12 => T a) hclm2

lemma swapL12_tensor2 (x y : L1) : swapL12 (tensor2 x y) = tensor2 y x := by
  ext ⟨i, j⟩; exact mul_comm _ _

lemma rmul2_tensor2 (a x y : L1) : rmul2 a (tensor2 x y) = tensor2 x (mulL1 y a) := by
  rw [rmul2_def, swapL12_tensor2, lmul2_tensor2, swapL12_tensor2, mulL1_comm]

lemma lmul2_mul (a b : L1) (w : L12) : lmul2 (mulL1 a b) w = lmul2 a (lmul2 b w) := by
  have h_eb : ∀ i j r s : ℕ,
      lmul2 (mulL1 (eb i) (eb j)) (eb2 r s) = lmul2 (eb i) (lmul2 (eb j) (eb2 r s)) := by
    intro i j r s
    rw [← tensor2_eb, lmul2_tensor2, lmul2_tensor2, lmul2_tensor2, mulL1_assoc]
  have h1 : ∀ i j : ℕ, lmul2 (mulL1 (eb i) (eb j)) = (lmul2 (eb i)).comp (lmul2 (eb j)) := fun i j =>
    L12.ext_on_eb2 _ _ fun r s => h_eb i j r s
  have h2 : ∀ i : ℕ, ∀ b' : L1, lmul2 (mulL1 (eb i) b') w = lmul2 (eb i) (lmul2 b' w) := by
    intro i b'
    have hf : (ContinuousLinearMap.flip lmul2 w).comp (mulL1 (eb i)) =
        (lmul2 (eb i)).comp (ContinuousLinearMap.flip lmul2 w) :=
      L1.ext_on_eb _ _ fun j => congrArg (fun T : L12 →L[ℂ] L12 => T w) (h1 i j)
    exact congrArg (fun T : L1 →L[ℂ] L12 => T b') hf
  have h3 : (ContinuousLinearMap.flip lmul2 w).comp (mulL1 b) =
      ContinuousLinearMap.flip lmul2 (lmul2 b w) := by
    refine L1.ext_on_eb _ _ fun i => ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
    rw [mulL1_comm b (eb i), h2 i b]
  have := congrArg (fun T : L1 →L[ℂ] L12 => T a) h3
  simpa [mulL1_comm b a] using this

lemma rmul2_mul (a b : L1) (w : L12) : rmul2 (mulL1 a b) w = rmul2 b (rmul2 a w) := by
  rw [rmul2_def, rmul2_def, rmul2_def, swapL12_swapL12, mulL1_comm a b, lmul2_mul]

lemma lmul2_rmul2 (a b : L1) (w : L12) : lmul2 a (rmul2 b w) = rmul2 b (lmul2 a w) := by
  have h_eb : ∀ i j r s : ℕ,
      lmul2 (eb i) (rmul2 (eb j) (eb2 r s)) = rmul2 (eb j) (lmul2 (eb i) (eb2 r s)) := by
    intro i j r s
    rw [← tensor2_eb, rmul2_tensor2, lmul2_tensor2, lmul2_tensor2, rmul2_tensor2]
  have h1 : ∀ i j : ℕ, (lmul2 (eb i)).comp (rmul2 (eb j)) = (rmul2 (eb j)).comp (lmul2 (eb i)) := fun i j =>
    L12.ext_on_eb2 _ _ fun r s => h_eb i j r s
  have h2 : ∀ i : ℕ, (lmul2 (eb i)).comp (ContinuousLinearMap.flip rmul2 w) =
      ContinuousLinearMap.flip rmul2 (lmul2 (eb i) w) := fun i =>
    L1.ext_on_eb _ _ fun j => congrArg (fun T : L12 →L[ℂ] L12 => T w) (h1 i j)
  have h3 : ContinuousLinearMap.flip lmul2 (rmul2 b w) =
      (rmul2 b).comp (ContinuousLinearMap.flip lmul2 w) :=
    L1.ext_on_eb _ _ fun i => congrArg (fun T : L1 →L[ℂ] L12 => T b) (h2 i)
  exact congrArg (fun T : L1 →L[ℂ] L12 => T a) h3

lemma πL_swapL12 (w : L12) : πL (swapL12 w) = πL w := by
  have h : πL.comp swapL12 = πL := L12.ext_on_eb2 _ _ fun i j => by
    rw [ContinuousLinearMap.comp_apply, swapL12_eb2, ← tensor2_eb, ← tensor2_eb]
    exact mulL1_comm (eb j) (eb i)
  exact congrArg (fun T : L12 →L[ℂ] L1 => T w) h

lemma πL_lmul2 (a : L1) (w : L12) : πL (lmul2 a w) = mulL1 a (πL w) := by
  have h1 : ∀ r : ℕ, πL.comp (lmul2 (eb r)) = (mulL1 (eb r)).comp πL := fun r =>
    L12.ext_on_eb2 _ _ fun i j => by
      simp only [ContinuousLinearMap.comp_apply, ← tensor2_eb, lmul2_tensor2]
      exact mulL1_assoc (eb r) (eb i) (eb j)
  have h2 : πL.comp (ContinuousLinearMap.flip lmul2 w) = ContinuousLinearMap.flip mulL1 (πL w) :=
    L1.ext_on_eb _ _ fun r => congrArg (fun T : L12 →L[ℂ] L1 => T w) (h1 r)
  exact congrArg (fun T : L1 →L[ℂ] L1 => T a) h2

lemma πL_rmul2 (a : L1) (w : L12) : πL (rmul2 a w) = mulL1 (πL w) a := by
  rw [rmul2_def, πL_swapL12, πL_lmul2, πL_swapL12, mulL1_comm]

/-! ### The kernel `kerPi = ker πL`, its dual `X_L1 = kerPi*`, and the non-inner derivation `D_L1` -/

/-- The closed submodule `K = ker πL ⊆ L12`. -/
def kerPi : Submodule ℂ L12 := LinearMap.ker πL.toLinearMap

lemma isClosed_kerPi : IsClosed (kerPi : Set L12) :=
  isClosed_eq πL.continuous continuous_const

instance : CompleteSpace kerPi := isClosed_kerPi.completeSpace_coe

def lmulKLeft (a : L1) : kerPi →L[ℂ] kerPi :=
  LinearMap.mkContinuous
    { toFun := fun w => ⟨lmul2 a w.1, by
        change πL (lmul2 a w.1) = 0
        rw [πL_lmul2, show πL w.1 = 0 from w.2, map_zero]⟩
      map_add' := fun w₁ w₂ => Subtype.ext (map_add (lmul2 a) w₁.1 w₂.1)
      map_smul' := fun c w => Subtype.ext (map_smul (lmul2 a) c w.1) }
    ‖a‖ fun w => norm_lmul2_le a w.1

def rmulKLeft (a : L1) : kerPi →L[ℂ] kerPi :=
  LinearMap.mkContinuous
    { toFun := fun w => ⟨rmul2 a w.1, by
        change πL (rmul2 a w.1) = 0
        rw [πL_rmul2, show πL w.1 = 0 from w.2, mulL1_comm, map_zero]⟩
      map_add' := fun w₁ w₂ => Subtype.ext (map_add (rmul2 a) w₁.1 w₂.1)
      map_smul' := fun c w => Subtype.ext (map_smul (rmul2 a) c w.1) }
    ‖a‖ fun w => norm_rmul2_le a w.1

def lmulK : L1 →L[ℂ] (kerPi →L[ℂ] kerPi) :=
  LinearMap.mkContinuous
    { toFun := lmulKLeft
      map_add' := fun a₁ a₂ => by ext w; exact congrArg (fun z : L12 => z _) (by simp : lmul2 (a₁ + a₂) w.1 = lmul2 a₁ w.1 + lmul2 a₂ w.1)
      map_smul' := fun c a => by ext w; exact congrArg (fun z : L12 => z _) (by simp : lmul2 (c • a) w.1 = c • lmul2 a w.1) }
    1 fun a => by
      rw [one_mul]
      change ‖lmulKLeft a‖ ≤ ‖a‖
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun w => norm_lmul2_le a w.1

def rmulK : L1 →L[ℂ] (kerPi →L[ℂ] kerPi) :=
  LinearMap.mkContinuous
    { toFun := rmulKLeft
      map_add' := fun a₁ a₂ => by ext w; exact congrArg (fun z : L12 => z _) (by simp : rmul2 (a₁ + a₂) w.1 = rmul2 a₁ w.1 + rmul2 a₂ w.1)
      map_smul' := fun c a => by ext w; exact congrArg (fun z : L12 => z _) (by simp : rmul2 (c • a) w.1 = c • rmul2 a w.1) }
    1 fun a => by
      rw [one_mul]
      change ‖rmulKLeft a‖ ≤ ‖a‖
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun w => norm_rmul2_le a w.1

/-- The Banach space `X_L1 = (ker πL)*`, wrapped opaquely to avoid `StrongDual` topology diamonds. -/
def X_L1 : Type := StrongDual ℂ kerPi

instance : NormedAddCommGroup X_L1 := inferInstanceAs (NormedAddCommGroup (StrongDual ℂ kerPi))
instance : NormedSpace ℂ X_L1 := inferInstanceAs (NormedSpace ℂ (StrongDual ℂ kerPi))
instance : CompleteSpace X_L1 := inferInstanceAs (CompleteSpace (StrongDual ℂ kerPi))

def X_L1.toDual (φ : X_L1) : StrongDual ℂ kerPi := φ
def X_L1.ofDual (φ : StrongDual ℂ kerPi) : X_L1 := φ

lemma X_L1.norm_ofDual (φ : StrongDual ℂ kerPi) : ‖X_L1.ofDual φ‖ = ‖φ‖ := rfl

lemma X_L1.ext {φ ψ : X_L1} (h : ∀ w : kerPi, φ.toDual w = ψ.toDual w) : φ = ψ :=
  ContinuousLinearMap.ext h

def lmulXLeft (a : L1) : X_L1 →L[ℂ] X_L1 :=
  LinearMap.mkContinuous
    { toFun := fun φ => X_L1.ofDual (φ.toDual.comp (rmulK a))
      map_add' := fun φ₁ φ₂ => X_L1.ext fun w => rfl
      map_smul' := fun c φ => X_L1.ext fun w => rfl }
    ‖a‖ fun φ => by
      change ‖φ.toDual.comp (rmulK a)‖ ≤ ‖a‖ * ‖φ.toDual‖
      calc ‖φ.toDual.comp (rmulK a)‖ ≤ ‖φ.toDual‖ * ‖rmulK a‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖φ.toDual‖ * ‖a‖ := mul_le_mul_of_nonneg_left
            (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun w => norm_rmul2_le a w.1)
            (ContinuousLinearMap.opNorm_nonneg φ.toDual)
        _ = ‖a‖ * ‖φ.toDual‖ := mul_comm _ _

def rmulXLeft (a : L1) : X_L1 →L[ℂ] X_L1 :=
  LinearMap.mkContinuous
    { toFun := fun φ => X_L1.ofDual (φ.toDual.comp (lmulK a))
      map_add' := fun φ₁ φ₂ => X_L1.ext fun w => rfl
      map_smul' := fun c φ => X_L1.ext fun w => rfl }
    ‖a‖ fun φ => by
      change ‖φ.toDual.comp (lmulK a)‖ ≤ ‖a‖ * ‖φ.toDual‖
      calc ‖φ.toDual.comp (lmulK a)‖ ≤ ‖φ.toDual‖ * ‖lmulK a‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖φ.toDual‖ * ‖a‖ := mul_le_mul_of_nonneg_left
            (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun w => norm_lmul2_le a w.1)
            (ContinuousLinearMap.opNorm_nonneg φ.toDual)
        _ = ‖a‖ * ‖φ.toDual‖ := mul_comm _ _

def lmulX : L1 →L[ℂ] (X_L1 →L[ℂ] X_L1) :=
  LinearMap.mkContinuous
    { toFun := lmulXLeft
      map_add' := fun a₁ a₂ => by
        ext φ
        refine X_L1.ext fun w => ?_
        change φ.toDual (rmulK (a₁ + a₂) w) = φ.toDual (rmulK a₁ w) + φ.toDual (rmulK a₂ w)
        rw [← map_add]; congr 1; apply Subtype.ext; change rmul2 (a₁ + a₂) w.1 = rmul2 a₁ w.1 + rmul2 a₂ w.1; simp
      map_smul' := fun c a => by
        ext φ
        refine X_L1.ext fun w => ?_
        change φ.toDual (rmulK (c • a) w) = c * φ.toDual (rmulK a w)
        rw [← smul_eq_mul, ← map_smul]; congr 1; apply Subtype.ext; change rmul2 (c • a) w.1 = c • rmul2 a w.1; simp }
    1 fun a => by
      rw [one_mul]
      change ‖lmulXLeft a‖ ≤ ‖a‖
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun φ => by
        change ‖φ.toDual.comp (rmulK a)‖ ≤ ‖a‖ * ‖φ.toDual‖
        calc ‖φ.toDual.comp (rmulK a)‖ ≤ ‖φ.toDual‖ * ‖rmulK a‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ‖φ.toDual‖ * ‖a‖ := mul_le_mul_of_nonneg_left
              (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun w => norm_rmul2_le a w.1)
              (ContinuousLinearMap.opNorm_nonneg φ.toDual)
          _ = ‖a‖ * ‖φ.toDual‖ := mul_comm _ _

def rmulX : L1 →L[ℂ] (X_L1 →L[ℂ] X_L1) :=
  LinearMap.mkContinuous
    { toFun := rmulXLeft
      map_add' := fun a₁ a₂ => by
        ext φ
        refine X_L1.ext fun w => ?_
        change φ.toDual (lmulK (a₁ + a₂) w) = φ.toDual (lmulK a₁ w) + φ.toDual (lmulK a₂ w)
        rw [← map_add]; congr 1; apply Subtype.ext; change lmul2 (a₁ + a₂) w.1 = lmul2 a₁ w.1 + lmul2 a₂ w.1; simp
      map_smul' := fun c a => by
        ext φ
        refine X_L1.ext fun w => ?_
        change φ.toDual (lmulK (c • a) w) = c * φ.toDual (lmulK a w)
        rw [← smul_eq_mul, ← map_smul]; congr 1; apply Subtype.ext; change lmul2 (c • a) w.1 = c • lmul2 a w.1; simp }
    1 fun a => by
      rw [one_mul]
      change ‖rmulXLeft a‖ ≤ ‖a‖
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun φ => by
        change ‖φ.toDual.comp (lmulK a)‖ ≤ ‖a‖ * ‖φ.toDual‖
        calc ‖φ.toDual.comp (lmulK a)‖ ≤ ‖φ.toDual‖ * ‖lmulK a‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ‖φ.toDual‖ * ‖a‖ := mul_le_mul_of_nonneg_left
              (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun w => norm_lmul2_le a w.1)
              (ContinuousLinearMap.opNorm_nonneg φ.toDual)
          _ = ‖a‖ * ‖φ.toDual‖ := mul_comm _ _

lemma lmulX_apply (a : L1) (φ : X_L1) (w : kerPi) : (lmulX a φ).toDual w = φ.toDual (rmulK a w) := rfl
lemma rmulX_apply (a : L1) (φ : X_L1) (w : kerPi) : (rmulX a φ).toDual w = φ.toDual (lmulK a w) := rfl

lemma lmulX_mul (a b : L1) (φ : X_L1) : lmulX (mulL1 a b) φ = lmulX a (lmulX b φ) :=
  X_L1.ext fun w => by simp only [lmulX_apply]; congr 1; exact Subtype.ext (rmul2_mul a b w.1)

lemma rmulX_mul (a b : L1) (φ : X_L1) : rmulX (mulL1 a b) φ = rmulX b (rmulX a φ) :=
  X_L1.ext fun w => by simp only [rmulX_apply]; congr 1; exact Subtype.ext (lmul2_mul a b w.1)

lemma lmulX_rmulX (a b : L1) (φ : X_L1) : lmulX a (rmulX b φ) = rmulX b (lmulX a φ) :=
  X_L1.ext fun w => by simp only [lmulX_apply, rmulX_apply]; congr 1; exact Subtype.ext (lmul2_rmul2 b a w.1)

/-- The canonical derivation `δK : L1 →L[ℂ] kerPi`, `a ↦ a ⊗ e₀ - e₀ ⊗ a`. -/
def δK : L1 →L[ℂ] kerPi :=
  LinearMap.mkContinuous
    { toFun := fun a => ⟨lmul2 a (eb2 0 0) - rmul2 a (eb2 0 0), by
        change πL (lmul2 a (eb2 0 0) - rmul2 a (eb2 0 0)) = 0
        rw [map_sub, πL_lmul2, πL_rmul2, ← tensor2_eb, show πL (tensor2 (eb 0) (eb 0)) = eb 0 from
          mulL1_eb_zero_left (eb 0), mulL1_eb_zero_right, mulL1_eb_zero_left, sub_self]⟩
      map_add' := fun a₁ a₂ => Subtype.ext (by simp; abel)
      map_smul' := fun c a => Subtype.ext (by simp [smul_sub]) }
    2 fun a => by
      change ‖lmul2 a (eb2 0 0) - rmul2 a (eb2 0 0)‖ ≤ 2 * ‖a‖
      calc ‖lmul2 a (eb2 0 0) - rmul2 a (eb2 0 0)‖
          ≤ ‖lmul2 a (eb2 0 0)‖ + ‖rmul2 a (eb2 0 0)‖ := norm_sub_le _ _
        _ ≤ ‖a‖ * ‖eb2 0 0‖ + ‖a‖ * ‖eb2 0 0‖ := add_le_add (norm_lmul2_le _ _) (norm_rmul2_le _ _)
        _ = 2 * ‖a‖ := by rw [norm_eb2]; ring

/-- Evaluation of `w : kerPi` on `X_L1` as a `StrongDual ℂ X_L1`. -/
def evalX (w : kerPi) : StrongDual ℂ X_L1 :=
  LinearMap.mkContinuous
    { toFun := fun φ => φ.toDual w
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    ‖w‖ fun φ => by
      change ‖φ.toDual w‖ ≤ ‖w‖ * ‖φ.toDual‖
      rw [mul_comm]; exact ContinuousLinearMap.le_opNorm _ _

/-- The canonical bounded derivation `D_L1 : L1 →L[ℂ] StrongDual ℂ X_L1`. -/
def D_L1 : L1 →L[ℂ] StrongDual ℂ X_L1 :=
  LinearMap.mkContinuous
    { toFun := fun a => evalX (δK a)
      map_add' := fun a₁ a₂ => by ext φ; change φ.toDual (δK (a₁ + a₂)) = φ.toDual (δK a₁) + φ.toDual (δK a₂); rw [map_add, map_add]
      map_smul' := fun c a => by ext φ; change φ.toDual (δK (c • a)) = c * φ.toDual (δK a); rw [map_smul, map_smul, smul_eq_mul] }
    2 fun a => by
      change ‖evalX (δK a)‖ ≤ 2 * ‖a‖
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun φ => ?_
      change ‖φ.toDual (δK a)‖ ≤ (2 * ‖a‖) * ‖φ.toDual‖
      have hδ : ‖δK a‖ ≤ 2 * ‖a‖ := by
        change ‖lmul2 a (eb2 0 0) - rmul2 a (eb2 0 0)‖ ≤ 2 * ‖a‖
        calc ‖lmul2 a (eb2 0 0) - rmul2 a (eb2 0 0)‖
            ≤ ‖lmul2 a (eb2 0 0)‖ + ‖rmul2 a (eb2 0 0)‖ := norm_sub_le _ _
          _ ≤ ‖a‖ * ‖eb2 0 0‖ + ‖a‖ * ‖eb2 0 0‖ := add_le_add (norm_lmul2_le _ _) (norm_rmul2_le _ _)
          _ = 2 * ‖a‖ := by rw [norm_eb2]; ring
      calc ‖φ.toDual (δK a)‖ ≤ ‖φ.toDual‖ * ‖δK a‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖φ.toDual‖ * (2 * ‖a‖) := mul_le_mul_of_nonneg_left hδ (ContinuousLinearMap.opNorm_nonneg φ.toDual)
        _ = (2 * ‖a‖) * ‖φ.toDual‖ := mul_comm _ _

lemma D_L1_apply (a : L1) (φ : X_L1) : D_L1 a φ = φ.toDual (δK a) := rfl

lemma D_L1_deriv (a b : L1) :
    D_L1 (mulL1 a b) = (D_L1 b).comp (rmulX a) + (D_L1 a).comp (lmulX b) := by
  ext φ
  simp only [D_L1_apply, add_apply, ContinuousLinearMap.comp_apply,
    rmulX_apply, lmulX_apply]
  rw [← map_add]
  congr 1
  apply Subtype.ext
  change lmul2 (mulL1 a b) (eb2 0 0) - rmul2 (mulL1 a b) (eb2 0 0) =
    lmul2 a (lmul2 b (eb2 0 0) - rmul2 b (eb2 0 0)) + rmul2 b (lmul2 a (eb2 0 0) - rmul2 a (eb2 0 0))
  rw [map_sub, map_sub, ← lmul2_mul, ← rmul2_mul, lmul2_rmul2]
  abel

/-! ### Minimal idempotents `pIdem`, characters `χL1`, and the contradiction `no_inner_L1` -/

/-- The minimal idempotent `p_N` (`N ≥ 1`): `2^{-N} e_0 + ∑_{r=1}^{N-1} 2^{r-1-N} e_r - 2^{-1} e_N`. -/
def pIdem (N : ℕ) : L1 :=
  ((2 : ℝ)⁻¹ ^ N : ℂ) • eb 0 +
    (∑ r ∈ Finset.Ico 1 N, ((2 : ℝ)⁻¹ ^ (N + 1 - r) : ℂ) • eb r) -
    ((2 : ℝ)⁻¹ : ℂ) • eb N

lemma pIdem_apply {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    pIdem N k =
      if k = 0 then ((2 : ℝ)⁻¹ ^ N : ℂ)
      else if k < N then ((2 : ℝ)⁻¹ ^ (N + 1 - k) : ℂ)
      else if k = N then -((2 : ℝ)⁻¹ : ℂ)
      else 0 := by
  unfold pIdem
  rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, lp.coeFn_smul,
    Pi.smul_apply, Pi.smul_apply, L1.sum_apply]
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, eb_apply]
  by_cases hk0 : k = 0
  · subst hk0
    simp [show 0 ≠ N by omega]
  · by_cases hkN : k < N
    · have hmem : k ∈ Finset.Ico 1 N := Finset.mem_Ico.mpr ⟨by omega, hkN⟩
      have hsum : ∑ r ∈ Finset.Ico 1 N, ((2 : ℝ)⁻¹ ^ (N + 1 - r) : ℂ) * (if k = r then 1 else 0) =
          ((2 : ℝ)⁻¹ ^ (N + 1 - k) : ℂ) := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro r _ hrk; simp [Ne.symm hrk]
        · intro h; exact absurd hmem h
      rw [hsum]; simp [hk0, hkN, show k ≠ N by omega]
    · have hsum0 : ∑ r ∈ Finset.Ico 1 N, ((2 : ℝ)⁻¹ ^ (N + 1 - r) : ℂ) * (if k = r then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun r hr => by
          have := (Finset.mem_Ico.mp hr).2
          simp [show k ≠ r by omega]
      rw [hsum0]
      by_cases hkeq : k = N
      · subst hkeq; simp [hk0]
      · simp [hk0, hkN, hkeq]

/-- Character functional `χL1 N : StrongDual ℂ L1` for `N ≥ 1`. -/
lemma summable_chiL1 (N : ℕ) (a : L1) :
    Summable (fun k : ℕ => a k * (chiVal N k : ℂ)) := by
  refine Summable.of_norm_bounded (L1.summable_norm a) fun k => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (norm_nonneg _) (abs_chiVal_le_one N k)

def χL1 (N : ℕ) : StrongDual ℂ L1 :=
  LinearMap.mkContinuous
    { toFun := fun a => ∑' k : ℕ, a k * (chiVal N k : ℂ)
      map_add' := fun a₁ a₂ => by
        simp only [lp.coeFn_add, Pi.add_apply, add_mul]
        exact (summable_chiL1 N a₁).tsum_add (summable_chiL1 N a₂)
      map_smul' := fun c a => by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left,
          RingHom.id_apply] }
    1 fun a => by
      rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk, L1.norm_eq]
      calc ‖∑' k : ℕ, a k * (chiVal N k : ℂ)‖
          ≤ ∑' k : ℕ, ‖a k * (chiVal N k : ℂ)‖ := norm_tsum_le_tsum_norm (summable_chiL1 N a).norm
        _ ≤ ∑' k : ℕ, ‖a k‖ := (summable_chiL1 N a).norm.tsum_le_tsum (fun k => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_of_le_one_right (norm_nonneg _) (abs_chiVal_le_one N k))
            (L1.summable_norm a)

lemma χL1_eb (N k : ℕ) : χL1 N (eb k) = (chiVal N k : ℂ) := by
  change ∑' m : ℕ, eb k m * (chiVal N m : ℂ) = _
  rw [tsum_eq_single k]
  · simp [eb_apply]
  · intro m hm; simp [eb_apply, hm]

lemma χL1_mul {N : ℕ} (hN : 1 ≤ N) (a b : L1) : χL1 N (mulL1 a b) = χL1 N a * χL1 N b := by
  have h1 : ∀ i : ℕ, (χL1 N).comp (mulL1 (eb i)) = (χL1 N (eb i)) • χL1 N := fun i =>
    L1.ext_on_eb _ _ fun j => by
      simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul,
        mulL1_eb, map_sum, map_smul, χL1_eb]
      exact_mod_cast sum_coeff_mul_chiVal hN i j
  have h2 : (χL1 N).comp (ContinuousLinearMap.flip mulL1 b) = (χL1 N b) • χL1 N :=
    L1.ext_on_eb _ _ fun i => by
      have := congrArg (fun φ : StrongDual ℂ L1 => φ b) (h1 i)
      simpa [mul_comm] using this
  have := congrArg (fun φ : StrongDual ℂ L1 => φ a) h2
  simpa [mul_comm] using this

lemma χL1_pIdem {N j : ℕ} (hN : 1 ≤ N) (hj : 1 ≤ j) :
    χL1 N (pIdem j) = if j = N then 1 else 0 := by
  unfold pIdem
  simp only [map_sub, map_add, map_smul, map_sum, χL1_eb, smul_eq_mul]
  suffices hR : (2 : ℝ)⁻¹ ^ j * chiVal N 0 +
      (∑ r ∈ Finset.Ico 1 j, (2 : ℝ)⁻¹ ^ (j + 1 - r) * chiVal N r) -
      (2 : ℝ)⁻¹ * chiVal N j = if j = N then 1 else 0 by
    have hc := congrArg (fun x : ℝ => (x : ℂ)) hR
    simpa [apply_ite] using hc
  have h0 : chiVal N 0 = 1 := by simp [chiVal, show 0 < N by omega]
  rw [h0, mul_one]
  by_cases hlt : j < N
  · have hsum : ∑ r ∈ Finset.Ico 1 j, (2 : ℝ)⁻¹ ^ (j + 1 - r) * chiVal N r =
        (2 : ℝ)⁻¹ * (1 - (2 : ℝ)⁻¹ ^ (j - 1)) := by
      have hchi1 : ∑ r ∈ Finset.Ico 1 j, (2 : ℝ)⁻¹ ^ (j + 1 - r) * chiVal N r =
          (2 : ℝ)⁻¹ * ∑ r ∈ Finset.Ico 1 j, coeff j j r := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hr1 := (Finset.mem_Ico.mp hr).1
        have hr2 := (Finset.mem_Ico.mp hr).2
        rw [chiVal, if_pos (by omega), mul_one]
        simp only [coeff, ne_eq, not_true_eq_false, ↓reduceIte, show j ≠ 0 by omega,
          show r ≠ 0 by omega, hr2]
        have hsub : j + 1 - r = (j - r) + 1 := by omega
        rw [hsub, pow_succ']
      rw [hchi1]
      have htot := sum_coeff_diag j
      rw [Finset.sum_range_succ, show coeff j j j = 0 by simp [coeff, show j ≠ 0 by omega],
        add_zero] at htot
      have hsplit : ∑ r ∈ Finset.range j, coeff j j r =
          coeff j j 0 + ∑ r ∈ Finset.Ico 1 j, coeff j j r := by
        rw [range_eq_Ico_zero, Finset.sum_eq_sum_Ico_succ_bot hj]
      rw [hsplit] at htot
      have hc0 : coeff j j 0 = (2 : ℝ)⁻¹ ^ (j - 1) := by simp [coeff, show j ≠ 0 by omega]
      rw [hc0] at htot
      linarith
    have hpow : (2 : ℝ)⁻¹ ^ j = (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ (j - 1) := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ']
    rw [hsum, chiVal, if_pos hlt, mul_one, hpow, if_neg (by omega)]; ring
  · by_cases heq : j = N
    · subst heq
      have hsum : ∑ r ∈ Finset.Ico 1 j, (2 : ℝ)⁻¹ ^ (j + 1 - r) * chiVal j r =
          (2 : ℝ)⁻¹ * (1 - (2 : ℝ)⁻¹ ^ (j - 1)) := by
        have hchi1 : ∑ r ∈ Finset.Ico 1 j, (2 : ℝ)⁻¹ ^ (j + 1 - r) * chiVal j r =
            (2 : ℝ)⁻¹ * ∑ r ∈ Finset.Ico 1 j, coeff j j r := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r hr => ?_
          have hr1 := (Finset.mem_Ico.mp hr).1
          have hr2 := (Finset.mem_Ico.mp hr).2
          rw [chiVal, if_pos hr2, mul_one]
          simp only [coeff, ne_eq, not_true_eq_false, ↓reduceIte, show j ≠ 0 by omega,
            show r ≠ 0 by omega, hr2]
          have hsub : j + 1 - r = (j - r) + 1 := by omega
          rw [hsub, pow_succ']
        rw [hchi1]
        have htot := sum_coeff_diag j
        rw [Finset.sum_range_succ, show coeff j j j = 0 by simp [coeff, show j ≠ 0 by omega],
          add_zero] at htot
        have hsplit : ∑ r ∈ Finset.range j, coeff j j r =
            coeff j j 0 + ∑ r ∈ Finset.Ico 1 j, coeff j j r := by
          rw [range_eq_Ico_zero, Finset.sum_eq_sum_Ico_succ_bot hj]
        rw [hsplit] at htot
        have hc0 : coeff j j 0 = (2 : ℝ)⁻¹ ^ (j - 1) := by simp [coeff, show j ≠ 0 by omega]
        rw [hc0] at htot
        linarith
      have hpow : (2 : ℝ)⁻¹ ^ j = (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ (j - 1) := by
        conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ']
      rw [hsum, chiVal, if_neg (lt_irrefl j), if_pos rfl, hpow, if_pos rfl]; ring
    · have hgt : N < j := by omega
      rw [chiVal, if_neg hlt, if_neg heq, mul_zero, sub_zero, if_neg (by omega)]
      have hsplit : ∑ r ∈ Finset.Ico 1 j, (2 : ℝ)⁻¹ ^ (j + 1 - r) * chiVal N r =
          ∑ r ∈ Finset.Ico 1 (N + 1), (2 : ℝ)⁻¹ ^ (j + 1 - r) * chiVal N r := by
        refine (Finset.sum_subset (Finset.Ico_subset_Ico_right (by omega : N + 1 ≤ j)) ?_).symm
        intro r hr1 hr2
        have hrg : N < r := by
          rw [Finset.mem_Ico] at hr1 hr2; omega
        simp [chiVal, show ¬ r < N by omega, show r ≠ N by omega]
      rw [hsplit, Finset.sum_Ico_succ_top hN]
      have hlast : (2 : ℝ)⁻¹ ^ (j + 1 - N) * chiVal N N = -((2 : ℝ)⁻¹ ^ (j + 1 - N)) := by
        simp [chiVal]
      rw [hlast]
      have hscale : ∑ r ∈ Finset.Ico 1 N, (2 : ℝ)⁻¹ ^ (j + 1 - r) * chiVal N r =
          (2 : ℝ)⁻¹ ^ (j + 1 - N) * ∑ r ∈ Finset.Ico 1 N, coeff N N r := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hr1 := (Finset.mem_Ico.mp hr).1
        have hr2 := (Finset.mem_Ico.mp hr).2
        rw [chiVal, if_pos hr2, mul_one]
        simp only [coeff, ne_eq, not_true_eq_false, ↓reduceIte, show N ≠ 0 by omega,
          show r ≠ 0 by omega, hr2]
        rw [← pow_add]; congr 1; omega
      have htot := sum_coeff_diag N
      rw [Finset.sum_range_succ, show coeff N N N = 0 by simp [coeff, show N ≠ 0 by omega],
        add_zero] at htot
      have hsplitN : ∑ r ∈ Finset.range N, coeff N N r =
          coeff N N 0 + ∑ r ∈ Finset.Ico 1 N, coeff N N r := by
        rw [range_eq_Ico_zero, Finset.sum_eq_sum_Ico_succ_bot hN]
      rw [hsplitN, show coeff N N 0 = (2 : ℝ)⁻¹ ^ (N - 1) by simp [coeff, show N ≠ 0 by omega]] at htot
      have hIco : ∑ r ∈ Finset.Ico 1 N, coeff N N r = 1 - (2 : ℝ)⁻¹ ^ (N - 1) := by linarith
      have hpow : (2 : ℝ)⁻¹ ^ (j + 1 - N) * (2 : ℝ)⁻¹ ^ (N - 1) = (2 : ℝ)⁻¹ ^ j := by
        rw [← pow_add]; congr 1; omega
      rw [hscale, hIco]; linear_combination -hpow

lemma mulL1_pIdem {j : ℕ} (hj : 1 ≤ j) (a : L1) : mulL1 (pIdem j) a = χL1 j a • pIdem j := by
  refine congrArg (fun T : L1 →L[ℂ] L1 => T a) (L1.ext_on_eb (mulL1 (pIdem j))
    ((χL1 j).smulRight (pIdem j)) fun k => ?_)
  simp only [ContinuousLinearMap.smulRight_apply]
  ext m
  let K := max j k
  have hmul_eval : ∀ r : ℕ, mulL1 (pIdem j) (eb k) r =
      ((2 : ℝ)⁻¹ ^ j : ℂ) * (coeff 0 k r : ℂ) +
      (∑ t ∈ Finset.Ico 1 j, ((2 : ℝ)⁻¹ ^ (j + 1 - t) : ℂ) * (coeff t k r : ℂ)) -
      ((2 : ℝ)⁻¹ : ℂ) * (coeff j k r : ℂ) := by
    intro r
    have h1 : mulL1 (pIdem j) (eb k) =
        ((2 : ℝ)⁻¹ ^ j : ℂ) • mulL1 (eb 0) (eb k) +
        (∑ t ∈ Finset.Ico 1 j, ((2 : ℝ)⁻¹ ^ (j + 1 - t) : ℂ) • mulL1 (eb t) (eb k)) -
        ((2 : ℝ)⁻¹ : ℂ) • mulL1 (eb j) (eb k) := by
      unfold pIdem; simp [map_sub, map_add, map_smul, map_sum]
    rw [h1, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, lp.coeFn_smul,
      Pi.smul_apply, Pi.smul_apply, L1.sum_apply]
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mulL1_def, tensor2_eb, πL_eb2_apply]
  have hreal : ∀ r : ℕ, ∃ x : ℝ, (mulL1 (pIdem j) (eb k) - χL1 j (eb k) • pIdem j) r = (x : ℂ) := by
    intro r
    have h1 : ∃ x : ℝ, mulL1 (pIdem j) (eb k) r = (x : ℂ) := by
      rw [hmul_eval r]
      refine ⟨(2 : ℝ)⁻¹ ^ j * coeff 0 k r +
        (∑ t ∈ Finset.Ico 1 j, (2 : ℝ)⁻¹ ^ (j + 1 - t) * coeff t k r) -
        (2 : ℝ)⁻¹ * coeff j k r, ?_⟩
      push_cast; rfl
    have h2 : ∃ y : ℝ, (χL1 j (eb k) • pIdem j) r = (y : ℂ) := by
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, χL1_eb, pIdem_apply hj]
      split_ifs
      · exact ⟨chiVal j k * (2 : ℝ)⁻¹ ^ j, by push_cast; rfl⟩
      · exact ⟨chiVal j k * (2 : ℝ)⁻¹ ^ (j + 1 - r), by push_cast; rfl⟩
      · exact ⟨chiVal j k * -(2 : ℝ)⁻¹, by push_cast; rfl⟩
      · exact ⟨0, by simp⟩
    rcases h1 with ⟨x, hx⟩
    rcases h2 with ⟨y, hy⟩
    refine ⟨x - y, ?_⟩
    rw [lp.coeFn_sub, Pi.sub_apply, hx, hy]
    push_cast; rfl
  have him : ∀ r, (mulL1 (pIdem j) (eb k) - χL1 j (eb k) • pIdem j) r =
      (((mulL1 (pIdem j) (eb k) - χL1 j (eb k) • pIdem j) r).re : ℂ) := fun r => by
    rcases hreal r with ⟨x, hx⟩; rw [hx, Complex.ofReal_re]
  suffices hre : ∀ r, ((mulL1 (pIdem j) (eb k) - χL1 j (eb k) • pIdem j) r).re = 0 by
    have hm := him m; rw [hre m, Complex.ofReal_zero] at hm
    exact sub_eq_zero.mp hm
  have hsupp : ∀ r, K < r → (mulL1 (pIdem j) (eb k) - χL1 j (eb k) • pIdem j) r = 0 := by
    intro r hr
    have h1 : mulL1 (pIdem j) (eb k) r = 0 := by
      rw [hmul_eval r]
      have hc0 : coeff 0 k r = 0 := coeff_zero_of_gt (by omega)
      have hcj : coeff j k r = 0 := coeff_zero_of_gt (by omega)
      have hcs : ∑ t ∈ Finset.Ico 1 j, ((2 : ℝ)⁻¹ ^ (j + 1 - t) : ℂ) * (coeff t k r : ℂ) = 0 :=
        Finset.sum_eq_zero fun t ht => by
          have := (Finset.mem_Ico.mp ht).2
          rw [coeff_zero_of_gt (by omega), Complex.ofReal_zero, mul_zero]
      rw [hc0, hcj, hcs]; simp
    have h2 : (χL1 j (eb k) • pIdem j) r = 0 := by
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, pIdem_apply hj]
      simp [show r ≠ 0 by omega, show ¬ r < j by omega, show r ≠ j by omega]
    rw [lp.coeFn_sub, Pi.sub_apply, h1, h2, sub_self]
  have hsum_pIdem : ∑ r ∈ Finset.range (K + 1), (pIdem j r) = 0 := by
    have hsub : ∑ r ∈ Finset.range (K + 1), pIdem j r = ∑ r ∈ Finset.range (j + 1), pIdem j r := by
      refine (Finset.sum_subset (Finset.range_mono (by omega : j + 1 ≤ K + 1)) ?_).symm
      intro r _ hr
      rw [Finset.mem_range] at hr
      rw [pIdem_apply hj]; simp [show r ≠ 0 by omega, show ¬ r < j by omega, show r ≠ j by omega]
    rw [hsub]
    have h1 := χL1_pIdem (N := j + 1) (by omega) hj
    rw [if_neg (by omega)] at h1
    have h2 : χL1 (j + 1) (pIdem j) = ∑ r ∈ Finset.range (j + 1), pIdem j r := by
      change ∑' r : ℕ, pIdem j r * (chiVal (j + 1) r : ℂ) = _
      rw [tsum_eq_sum (s := Finset.range (j + 1))]
      · refine Finset.sum_congr rfl fun r hr => ?_
        have hr' := Finset.mem_range.mp hr
        simp [chiVal, hr']
      · intro r hr
        rw [Finset.mem_range] at hr
        rw [pIdem_apply hj]; simp [show r ≠ 0 by omega, show ¬ r < j by omega, show r ≠ j by omega]
    rw [← h2, h1]
  have hsum_mul : ∑ r ∈ Finset.range (K + 1), mulL1 (pIdem j) (eb k) r = 0 := by
    have h1 := χL1_mul (N := K + 1) (by omega) (pIdem j) (eb k)
    rw [χL1_pIdem (by omega) hj, if_neg (by omega), zero_mul] at h1
    have h2 : χL1 (K + 1) (mulL1 (pIdem j) (eb k)) =
        ∑ r ∈ Finset.range (K + 1), mulL1 (pIdem j) (eb k) r := by
      change ∑' r : ℕ, mulL1 (pIdem j) (eb k) r * (chiVal (K + 1) r : ℂ) = _
      rw [tsum_eq_sum (s := Finset.range (K + 1))]
      · refine Finset.sum_congr rfl fun r hr => ?_
        simp [chiVal, Finset.mem_range.mp hr]
      · intro r hr
        have hgt : K < r := by rw [Finset.mem_range] at hr; omega
        have hz := hsupp r hgt
        have h2' : (χL1 j (eb k) • pIdem j) r = 0 := by
          rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, pIdem_apply hj]
          simp [show r ≠ 0 by omega, show ¬ r < j by omega, show r ≠ j by omega]
        simp only [lp.coeFn_sub, Pi.sub_apply, h2', sub_zero] at hz
        rw [hz, zero_mul]
    rw [← h2, h1]
  refine fin_supp_eq_zero_of_chiVal (K := K)
    (v := fun r => ((mulL1 (pIdem j) (eb k) - χL1 j (eb k) • pIdem j) r).re) ?_ ?_ ?_
  · intro r hr; rw [hsupp r hr, Complex.zero_re]
  · have hc : ∑ r ∈ Finset.range (K + 1), (mulL1 (pIdem j) (eb k) - χL1 j (eb k) • pIdem j) r = 0 := by
      simp only [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_mul, hsum_pIdem, mul_zero, sub_self]
    have hre_sum := congrArg Complex.re hc
    rw [Complex.re_sum, Complex.zero_re] at hre_sum
    exact hre_sum
  · intro N hN
    have hc : χL1 N (mulL1 (pIdem j) (eb k) - χL1 j (eb k) • pIdem j) = 0 := by
      rw [map_sub, map_smul, χL1_mul hN, χL1_pIdem hN hj, smul_eq_mul]
      split_ifs with heq
      · subst heq; ring
      · ring
    have hts : χL1 N (mulL1 (pIdem j) (eb k) - χL1 j (eb k) • pIdem j) =
        ∑ r ∈ Finset.range (K + 1), (mulL1 (pIdem j) (eb k) - χL1 j (eb k) • pIdem j) r * (chiVal N r : ℂ) := by
      change ∑' r : ℕ, _ = _
      rw [tsum_eq_sum (s := Finset.range (K + 1))]
      intro r hr; rw [hsupp r (by rw [Finset.mem_range] at hr; omega), zero_mul]
    rw [hts] at hc
    have hre_sum := congrArg Complex.re hc
    rw [Complex.re_sum, Complex.zero_re] at hre_sum
    simpa [Complex.mul_re] using hre_sum

/-- The partial sum `uSum M = ∑_{j=1}^M p_j` has norm `≤ 2`. -/
def uSum (M : ℕ) : L1 := ∑ j ∈ Finset.Icc 1 M, pIdem j

lemma norm_uSum_le (M : ℕ) : ‖uSum M‖ ≤ 2 := by
  let w : L1 := ((2 : ℝ)⁻¹ ^ M : ℂ) • eb 0 +
    ∑ r ∈ Finset.Icc 1 M, ((2 : ℝ)⁻¹ ^ (M + 1 - r) : ℂ) • eb r
  have heq : uSum M = eb 0 - w := by
    induction M with
    | zero =>
      ext k; simp [uSum, w]
    | succ M ih =>
      have hu : uSum (M + 1) = uSum M + pIdem (M + 1) := by
        unfold uSum
        rw [show Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) by
          ext x; simp [Finset.mem_Icc]; omega]
        rw [Finset.sum_insert (by simp)]
        rw [add_comm]
      rw [hu, ih]
      suffices hstep : ((((2 : ℝ)⁻¹ ^ (M + 1) : ℂ) • eb 0 +
          ∑ r ∈ Finset.Icc 1 (M + 1), ((2 : ℝ)⁻¹ ^ (M + 2 - r) : ℂ) • eb r) + pIdem (M + 1)) =
          ((2 : ℝ)⁻¹ ^ M : ℂ) • eb 0 +
          ∑ r ∈ Finset.Icc 1 M, ((2 : ℝ)⁻¹ ^ (M + 1 - r) : ℂ) • eb r by
        dsimp only [w] at *
        have : eb 0 - (((2 : ℝ)⁻¹ ^ M : ℂ) • eb 0 +
            ∑ r ∈ Finset.Icc 1 M, ((2 : ℝ)⁻¹ ^ (M + 1 - r) : ℂ) • eb r) + pIdem (M + 1) =
            eb 0 - (((2 : ℝ)⁻¹ ^ (M + 1) : ℂ) • eb 0 +
            ∑ r ∈ Finset.Icc 1 (M + 1), ((2 : ℝ)⁻¹ ^ (M + 2 - r) : ℂ) • eb r) := by
          rw [← hstep]; abel
        exact this
      ext k
      unfold pIdem
      simp only [lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, L1.sum_apply, smul_eq_mul]
      have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
        ext x; simp [Finset.mem_Icc]; omega
      have hIco : Finset.Ico 1 (M + 1) = Finset.Icc 1 M := by
        ext x; simp [Finset.mem_Ico, Finset.mem_Icc]
      rw [hIcc, hIco, Finset.sum_insert (by simp)]
      have hpow0 : ((2 : ℝ)⁻¹ ^ (M + 1) : ℂ) + ((2 : ℝ)⁻¹ ^ (M + 1) : ℂ) = ((2 : ℝ)⁻¹ ^ M : ℂ) := by
        norm_cast; rw [pow_succ]; ring
      have hsum : (∑ x ∈ Finset.Icc 1 M, ((2 : ℝ)⁻¹ ^ (M + 2 - x) : ℂ) * eb x k) +
          (∑ x ∈ Finset.Icc 1 M, ((2 : ℝ)⁻¹ ^ (M + 1 + 1 - x) : ℂ) * eb x k) =
          ∑ x ∈ Finset.Icc 1 M, ((2 : ℝ)⁻¹ ^ (M + 1 - x) : ℂ) * eb x k := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hx2 := (Finset.mem_Icc.mp hx).2
        have hsub : M + 2 - x = (M + 1 - x) + 1 := by omega
        have h2 : ((2 : ℝ)⁻¹ ^ ((M + 1 - x) + 1) : ℂ) + ((2 : ℝ)⁻¹ ^ ((M + 1 - x) + 1) : ℂ) =
            ((2 : ℝ)⁻¹ ^ (M + 1 - x) : ℂ) := by norm_cast; rw [pow_succ]; ring
        rw [show M + 1 + 1 - x = M + 2 - x by omega, hsub, ← add_mul, h2]
      have htop : ((2 : ℝ)⁻¹ ^ (M + 2 - (M + 1)) : ℂ) = ((2 : ℝ)⁻¹ : ℂ) := by simp
      rw [htop]
      calc ((2 : ℝ)⁻¹ ^ (M + 1) : ℂ) * eb 0 k +
            (((2 : ℝ)⁻¹ : ℂ) * eb (M + 1) k + ∑ x ∈ Finset.Icc 1 M, ((2 : ℝ)⁻¹ ^ (M + 2 - x) : ℂ) * eb x k) +
            (((2 : ℝ)⁻¹ ^ (M + 1) : ℂ) * eb 0 k +
              (∑ x ∈ Finset.Icc 1 M, ((2 : ℝ)⁻¹ ^ (M + 1 + 1 - x) : ℂ) * eb x k) -
              ((2 : ℝ)⁻¹ : ℂ) * eb (M + 1) k)
          = (((2 : ℝ)⁻¹ ^ (M + 1) : ℂ) + ((2 : ℝ)⁻¹ ^ (M + 1) : ℂ)) * eb 0 k +
            ((∑ x ∈ Finset.Icc 1 M, ((2 : ℝ)⁻¹ ^ (M + 2 - x) : ℂ) * eb x k) +
              (∑ x ∈ Finset.Icc 1 M, ((2 : ℝ)⁻¹ ^ (M + 1 + 1 - x) : ℂ) * eb x k)) := by ring
        _ = ((2 : ℝ)⁻¹ ^ M : ℂ) * eb 0 k +
            ∑ x ∈ Finset.Icc 1 M, ((2 : ℝ)⁻¹ ^ (M + 1 - x) : ℂ) * eb x k := by rw [hpow0, hsum]
  have hw : ‖w‖ ≤ 1 := by
    have hnorm_half : ∀ n : ℕ, ‖(((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ)‖ = (2 : ℝ)⁻¹ ^ n := fun n => by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc ‖w‖ ≤ ‖((2 : ℝ)⁻¹ ^ M : ℂ) • eb 0‖ +
            ‖∑ r ∈ Finset.Icc 1 M, ((2 : ℝ)⁻¹ ^ (M + 1 - r) : ℂ) • eb r‖ := norm_add_le _ _
      _ ≤ (2 : ℝ)⁻¹ ^ M + ∑ r ∈ Finset.Icc 1 M, (2 : ℝ)⁻¹ ^ (M + 1 - r) := by
          refine add_le_add ?_ ?_
          · rw [norm_smul, norm_eb, mul_one]; exact le_of_eq (by simp)
          · calc ‖∑ r ∈ Finset.Icc 1 M, ((2 : ℝ)⁻¹ ^ (M + 1 - r) : ℂ) • eb r‖
                ≤ ∑ r ∈ Finset.Icc 1 M, ‖((2 : ℝ)⁻¹ ^ (M + 1 - r) : ℂ) • eb r‖ := norm_sum_le _ _
              _ = ∑ r ∈ Finset.Icc 1 M, (2 : ℝ)⁻¹ ^ (M + 1 - r) := by
                  refine Finset.sum_congr rfl fun r _ => ?_
                  rw [norm_smul, norm_eb, mul_one]; simp
      _ = 1 := by
          have htot := sum_coeff_diag (M + 1)
          rw [Finset.sum_range_succ, show coeff (M + 1) (M + 1) (M + 1) = 0 by simp [coeff],
            add_zero] at htot
          have hsplit : ∑ r ∈ Finset.range (M + 1), coeff (M + 1) (M + 1) r =
              coeff (M + 1) (M + 1) 0 + ∑ r ∈ Finset.Icc 1 M, coeff (M + 1) (M + 1) r := by
            rw [range_eq_Ico_zero, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos M)]
            rfl
          rw [hsplit] at htot
          have hc0 : coeff (M + 1) (M + 1) 0 = (2 : ℝ)⁻¹ ^ M := by simp [coeff]
          have hcr : ∀ r ∈ Finset.Icc 1 M, coeff (M + 1) (M + 1) r = (2 : ℝ)⁻¹ ^ (M + 1 - r) := fun r hr => by
            have hr1 := (Finset.mem_Icc.mp hr).1
            have hr2 := (Finset.mem_Icc.mp hr).2
            simp [coeff, show r ≠ 0 by omega, show r < M + 1 by omega]
          rw [hc0, Finset.sum_congr rfl hcr] at htot
          exact htot
  rw [heq]
  calc ‖eb 0 - w‖ ≤ ‖eb 0‖ + ‖w‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := add_le_add (le_of_eq (norm_eb 0)) hw
    _ = 2 := by norm_num

/-- Rank-1 functional `φJK j k : StrongDual ℂ L12` sending `w` to `∑ w(r,s) χ_j(r) χ_k(s)`. -/
lemma summable_phiJK (j k : ℕ) (w : L12) :
    Summable (fun p : ℕ × ℕ => w p * ((chiVal j p.1 * chiVal k p.2 : ℝ) : ℂ)) := by
  refine Summable.of_norm_bounded (L12.summable_norm w) fun p => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  calc ‖w p‖ * (|chiVal j p.1| * |chiVal k p.2|)
      ≤ ‖w p‖ * (1 * 1) := by
        gcongr
        · exact abs_chiVal_le_one j p.1
        · exact abs_chiVal_le_one k p.2
    _ = ‖w p‖ := by ring

def φJK (j k : ℕ) : StrongDual ℂ L12 :=
  LinearMap.mkContinuous
    { toFun := fun w => ∑' p : ℕ × ℕ, w p * ((chiVal j p.1 * chiVal k p.2 : ℝ) : ℂ)
      map_add' := fun w₁ w₂ => by
        simp only [lp.coeFn_add, Pi.add_apply, add_mul]
        exact (summable_phiJK j k w₁).tsum_add (summable_phiJK j k w₂)
      map_smul' := fun c w => by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left,
          RingHom.id_apply] }
    1 fun w => by
      rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk, L12.norm_eq]
      calc ‖∑' p : ℕ × ℕ, w p * ((chiVal j p.1 * chiVal k p.2 : ℝ) : ℂ)‖
          ≤ ∑' p : ℕ × ℕ, ‖w p * ((chiVal j p.1 * chiVal k p.2 : ℝ) : ℂ)‖ :=
            norm_tsum_le_tsum_norm (summable_phiJK j k w).norm
        _ ≤ ∑' p : ℕ × ℕ, ‖w p‖ := (summable_phiJK j k w).norm.tsum_le_tsum (fun p => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
            calc ‖w p‖ * (|chiVal j p.1| * |chiVal k p.2|)
                ≤ ‖w p‖ * (1 * 1) := by
                  gcongr
                  · exact abs_chiVal_le_one j p.1
                  · exact abs_chiVal_le_one k p.2
              _ = ‖w p‖ := by ring) (L12.summable_norm w)

lemma φJK_eb2 (j k r s : ℕ) : φJK j k (eb2 r s) = (chiVal j r : ℂ) * (chiVal k s : ℂ) := by
  change ∑' p : ℕ × ℕ, eb2 r s p * ((chiVal j p.1 * chiVal k p.2 : ℝ) : ℂ) = _
  rw [tsum_eq_single (r, s)]
  · simp [eb2_apply]
  · intro ⟨a, b⟩ hab
    have : ¬ (a = r ∧ b = s) := fun ⟨h1, h2⟩ => hab (by subst h1; subst h2; rfl)
    simp [eb2_apply, this]

lemma φJK_comp_lmul2 {j k : ℕ} (hj : 1 ≤ j) (a : L1) :
    (φJK j k).comp (lmul2 a) = χL1 j a • φJK j k := by
  refine L12.ext_on_eb2 _ _ fun r s => ?_
  have h1 : ∀ t : ℕ, ((φJK j k).comp (lmul2 (eb t))) (eb2 r s) = (χL1 j (eb t) • φJK j k) (eb2 r s) := by
    intro t
    simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul,
      lmul2_eb_eb2, map_sum, map_smul, φJK_eb2, χL1_eb]
    have hfact : ∑ m ∈ Finset.range (max t r + 1), (coeff t r m : ℂ) * ((chiVal j m : ℂ) * (chiVal k s : ℂ)) =
        (∑ m ∈ Finset.range (max t r + 1), (coeff t r m : ℂ) * (chiVal j m : ℂ)) * (chiVal k s : ℂ) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => by ring
    rw [hfact]
    have hsum : (∑ m ∈ Finset.range (max t r + 1), (coeff t r m : ℂ) * (chiVal j m : ℂ)) =
        (chiVal j t : ℂ) * (chiVal j r : ℂ) := by
      exact_mod_cast sum_coeff_mul_chiVal hj t r
    rw [hsum]; ring
  have h2 : (φJK j k).comp (ContinuousLinearMap.flip lmul2 (eb2 r s)) =
      (φJK j k (eb2 r s)) • χL1 j := L1.ext_on_eb _ _ fun t => by
    have := h1 t; simpa [mul_comm] using this
  have := congrArg (fun φ : StrongDual ℂ L1 => φ a) h2
  simpa [mul_comm] using this

lemma φJK_comp_rmul2 {j k : ℕ} (hk : 1 ≤ k) (a : L1) :
    (φJK j k).comp (rmul2 a) = χL1 k a • φJK j k := by
  refine L12.ext_on_eb2 _ _ fun r s => ?_
  have h1 : ∀ t : ℕ, ((φJK j k).comp (rmul2 (eb t))) (eb2 r s) = (χL1 k (eb t) • φJK j k) (eb2 r s) := by
    intro t
    simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul,
      rmul2_eb_eb2, map_sum, map_smul, φJK_eb2, χL1_eb]
    have hfact : ∑ m ∈ Finset.range (max t s + 1), (coeff t s m : ℂ) * ((chiVal j r : ℂ) * (chiVal k m : ℂ)) =
        (chiVal j r : ℂ) * ∑ m ∈ Finset.range (max t s + 1), (coeff t s m : ℂ) * (chiVal k m : ℂ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
    rw [hfact]
    have hsum : (∑ m ∈ Finset.range (max t s + 1), (coeff t s m : ℂ) * (chiVal k m : ℂ)) =
        (chiVal k t : ℂ) * (chiVal k s : ℂ) := by
      exact_mod_cast sum_coeff_mul_chiVal hk t s
    rw [hsum]; ring
  have h2 : (φJK j k).comp (ContinuousLinearMap.flip rmul2 (eb2 r s)) =
      (φJK j k (eb2 r s)) • χL1 k := L1.ext_on_eb _ _ fun t => by
    have := h1 t; simpa [mul_comm] using this
  have := congrArg (fun φ : StrongDual ℂ L1 => φ a) h2
  simpa [mul_comm] using this

lemma φJK_diag_eq_comp_πL {j : ℕ} (hj : 1 ≤ j) : φJK j j = (χL1 j).comp πL := by
  refine L12.ext_on_eb2 _ _ fun r s => ?_
  rw [ContinuousLinearMap.comp_apply, φJK_eb2, ← tensor2_eb]
  change (chiVal j r : ℂ) * (chiVal j s : ℂ) = χL1 j (mulL1 (eb r) (eb s))
  rw [χL1_mul hj, χL1_eb, χL1_eb]

/-- Diagonal functional `fDiag M : StrongDual ℂ L12`, `fDiag M w = ∑_{r=1}^M w(r, r)`, norm `≤ 1`. -/
def fDiag (M : ℕ) : StrongDual ℂ L12 :=
  LinearMap.mkContinuous
    { toFun := fun w => ∑ r ∈ Finset.Icc 1 M, w (r, r)
      map_add' := fun w₁ w₂ => by simp [Finset.sum_add_distrib]
      map_smul' := fun c w => by simp [Finset.mul_sum] }
    1 fun w => by
      rw [one_mul, L12.norm_eq]
      change ‖∑ r ∈ Finset.Icc 1 M, w (r, r)‖ ≤ ∑' p : ℕ × ℕ, ‖w p‖
      calc ‖∑ r ∈ Finset.Icc 1 M, w (r, r)‖
          ≤ ∑ r ∈ Finset.Icc 1 M, ‖w (r, r)‖ := norm_sum_le _ _
        _ = ∑ p ∈ (Finset.Icc 1 M).image (fun r => (r, r)), ‖w p‖ := by
            rw [Finset.sum_image]; intro a _ b _ h; exact (Prod.mk.inj h).1
        _ ≤ ∑' p : ℕ × ℕ, ‖w p‖ :=
            Summable.sum_le_tsum _ (fun _ _ => norm_nonneg _) (L12.summable_norm w)

lemma opNorm_fDiag_le (M : ℕ) : ‖fDiag M‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
    rw [one_mul, L12.norm_eq]
    calc ‖∑ r ∈ Finset.Icc 1 M, w (r, r)‖
        ≤ ∑ r ∈ Finset.Icc 1 M, ‖w (r, r)‖ := norm_sum_le _ _
      _ = ∑ p ∈ (Finset.Icc 1 M).image (fun r => (r, r)), ‖w p‖ := by
          rw [Finset.sum_image]; intro a _ b _ h; exact (Prod.mk.inj h).1
      _ ≤ ∑' p : ℕ × ℕ, ‖w p‖ :=
          Summable.sum_le_tsum _ (fun _ _ => norm_nonneg _) (L12.summable_norm w)

lemma fDiag_pIdem_re_ge {M j : ℕ} (hj1 : 1 ≤ j) (hjM : j ≤ M) :
    (1 / 4 : ℝ) ≤ (fDiag M (tensor2 (pIdem j) (pIdem j))).re := by
  change (1 / 4 : ℝ) ≤ (∑ r ∈ Finset.Icc 1 M, pIdem j r * pIdem j r).re
  rw [Complex.re_sum]
  have hnonneg : ∀ r ∈ Finset.Icc 1 M, 0 ≤ (pIdem j r * pIdem j r).re := fun r _ => by
    have hsq : ∀ x : ℝ, 0 ≤ ((x : ℂ) * (x : ℂ)).re := fun x => by
      rw [← Complex.ofReal_mul, Complex.ofReal_re]; exact mul_self_nonneg x
    rw [pIdem_apply hj1]
    split_ifs
    · have := hsq ((2 : ℝ)⁻¹ ^ j); simpa using this
    · have := hsq ((2 : ℝ)⁻¹ ^ (j + 1 - r)); simpa using this
    · simp [Complex.mul_re]
    · simp
  have hjmem : j ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨hj1, hjM⟩
  have hsingle := Finset.single_le_sum hnonneg hjmem
  have hjval : (pIdem j j * pIdem j j).re = 1 / 4 := by
    rw [pIdem_apply hj1]
    simp [show j ≠ 0 by omega]
    norm_num
  linarith

/-- Core non-amenability theorem: no `Φ : StrongDual ℂ X_L1` implements `D_L1` on all `pIdem j`. -/
theorem no_inner_L1 :
    ¬ ∃ Φ : StrongDual ℂ X_L1, ∀ j : ℕ, 1 ≤ j →
      D_L1 (pIdem j) = Φ.comp (rmulX (pIdem j)) - Φ.comp (lmulX (pIdem j)) := by
  rintro ⟨Φ, hΦ⟩
  let Mtilde : StrongDual ℂ L12 → ℂ := fun f => f (eb2 0 0) - Φ (X_L1.ofDual (f.comp kerPi.subtypeL))
  have hM_apply : ∀ f : StrongDual ℂ L12, Mtilde f = f (eb2 0 0) - Φ (X_L1.ofDual (f.comp kerPi.subtypeL)) :=
    fun _ => rfl
  have hM_zero : Mtilde 0 = 0 := by
    have h0 : X_L1.ofDual ((0 : StrongDual ℂ L12).comp kerPi.subtypeL) = 0 := X_L1.ext fun _ => rfl
    simp only [Mtilde, zero_apply, h0, map_zero, sub_self]
  have hM_add : ∀ f g : StrongDual ℂ L12, Mtilde (f + g) = Mtilde f + Mtilde g := fun f g => by
    have hcomp : X_L1.ofDual ((f + g).comp kerPi.subtypeL) =
        X_L1.ofDual (f.comp kerPi.subtypeL) + X_L1.ofDual (g.comp kerPi.subtypeL) :=
      X_L1.ext fun _ => rfl
    simp only [Mtilde, add_apply, hcomp, map_add]
    ring
  have hM_smul : ∀ (c : ℂ) (f : StrongDual ℂ L12), Mtilde (c • f) = c * Mtilde f := fun c f => by
    have hcomp : X_L1.ofDual ((c • f).comp kerPi.subtypeL) =
        c • X_L1.ofDual (f.comp kerPi.subtypeL) :=
      X_L1.ext fun _ => rfl
    simp only [Mtilde, smul_apply, smul_eq_mul, hcomp, map_smul]
    ring
  have hM_sum : ∀ (S : Finset ℕ) (F : ℕ → StrongDual ℂ L12),
      Mtilde (∑ i ∈ S, F i) = ∑ i ∈ S, Mtilde (F i) := by
    intro S F
    induction S using Finset.cons_induction with
    | empty => simpa using hM_zero
    | cons a S ha ih => rw [Finset.sum_cons, Finset.sum_cons, hM_add, ih]
  have hM_bound : ∀ f : StrongDual ℂ L12, ‖Mtilde f‖ ≤ (1 + ‖Φ‖) * ‖f‖ := fun f => by
    have hres : ‖X_L1.ofDual (f.comp kerPi.subtypeL)‖ ≤ ‖f‖ := by
      rw [X_L1.norm_ofDual]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun w => ContinuousLinearMap.le_opNorm f w.1
    calc ‖f (eb2 0 0) - Φ (X_L1.ofDual (f.comp kerPi.subtypeL))‖
        ≤ ‖f (eb2 0 0)‖ + ‖Φ (X_L1.ofDual (f.comp kerPi.subtypeL))‖ := norm_sub_le _ _
      _ ≤ ‖f‖ * ‖eb2 0 0‖ + ‖Φ‖ * ‖X_L1.ofDual (f.comp kerPi.subtypeL)‖ :=
          add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
      _ ≤ ‖f‖ * 1 + ‖Φ‖ * ‖f‖ := by
          rw [norm_eb2]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hres (norm_nonneg _))
      _ = (1 + ‖Φ‖) * ‖f‖ := by ring
  have hM_comm : ∀ j : ℕ, 1 ≤ j → ∀ f : StrongDual ℂ L12,
      Mtilde (f.comp (lmul2 (pIdem j))) = Mtilde (f.comp (rmul2 (pIdem j))) := by
    intro j hj f
    have h1 := congrArg (fun ψ : StrongDual ℂ X_L1 => ψ (X_L1.ofDual (f.comp kerPi.subtypeL))) (hΦ j hj)
    simp only [D_L1_apply, sub_apply, ContinuousLinearMap.comp_apply] at h1
    have hL : rmulX (pIdem j) (X_L1.ofDual (f.comp kerPi.subtypeL)) =
        X_L1.ofDual ((f.comp (lmul2 (pIdem j))).comp kerPi.subtypeL) :=
      X_L1.ext fun _ => rfl
    have hR : lmulX (pIdem j) (X_L1.ofDual (f.comp kerPi.subtypeL)) =
        X_L1.ofDual ((f.comp (rmul2 (pIdem j))).comp kerPi.subtypeL) :=
      X_L1.ext fun _ => rfl
    rw [hL, hR] at h1
    have hδ : (X_L1.ofDual (f.comp kerPi.subtypeL)).toDual (δK (pIdem j)) =
        f (lmul2 (pIdem j) (eb2 0 0)) - f (rmul2 (pIdem j) (eb2 0 0)) := by
      change f (lmul2 (pIdem j) (eb2 0 0) - rmul2 (pIdem j) (eb2 0 0)) = _
      exact map_sub f _ _
    rw [hδ] at h1
    rw [hM_apply, hM_apply]
    simp only [ContinuousLinearMap.comp_apply]
    linear_combination h1
  have hM_pi : ∀ g : StrongDual ℂ L1, Mtilde (g.comp πL) = g (eb 0) := by
    intro g
    rw [hM_apply]
    have hzero : X_L1.ofDual ((g.comp πL).comp kerPi.subtypeL) = 0 :=
      X_L1.ext fun w => by
        change g (πL w.1) = 0
        rw [show πL w.1 = 0 from w.2, map_zero]
    rw [hzero, map_zero, sub_zero, ContinuousLinearMap.comp_apply, ← tensor2_eb]
    change g (mulL1 (eb 0) (eb 0)) = g (eb 0)
    rw [mulL1_eb_zero_left]
  have hM_phi : ∀ j k : ℕ, 1 ≤ j → 1 ≤ k → Mtilde (φJK j k) = if j = k then 1 else 0 := by
    intro j k hj hk
    by_cases hjk : j = k
    · subst hjk
      rw [if_pos rfl, φJK_diag_eq_comp_πL hj, hM_pi, χL1_eb]
      simp [chiVal, show 0 < j by omega]
    · rw [if_neg hjk]
      have hc := hM_comm j hj (φJK j k)
      rw [φJK_comp_lmul2 hj, φJK_comp_rmul2 hk, χL1_pIdem hj hj, χL1_pIdem hk hj,
        if_pos rfl, if_neg hjk, one_smul, hM_smul, zero_mul] at hc
      exact hc
  let C : ℝ := 1 + ‖Φ‖
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (16 * C)
  let hM : StrongDual ℂ L12 := ((fDiag M).comp (lmul2 (uSum M))).comp (rmul2 (uSum M))
  have hM_eq : hM = ∑ j ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 M,
      fDiag M (tensor2 (pIdem j) (pIdem k)) • φJK j k := by
    refine L12.ext_on_eb2 _ _ fun r s => ?_
    simp only [hM, ContinuousLinearMap.comp_apply, FunLike.coe_sum,
      Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, φJK_eb2]
    rw [← tensor2_eb, rmul2_tensor2, lmul2_tensor2]
    have hL : mulL1 (uSum M) (eb r) = ∑ j ∈ Finset.Icc 1 M, (chiVal j r : ℂ) • pIdem j := by
      unfold uSum
      simp only [map_sum, FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj1 := (Finset.mem_Icc.mp hj).1
      rw [mulL1_pIdem hj1, χL1_eb]
    have hR : mulL1 (eb s) (uSum M) = ∑ k ∈ Finset.Icc 1 M, (chiVal k s : ℂ) • pIdem k := by
      rw [mulL1_comm]
      unfold uSum
      simp only [map_sum, FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk1 := (Finset.mem_Icc.mp hk).1
      rw [mulL1_pIdem hk1, χL1_eb]
    rw [hL, hR]
    simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hM_val : Mtilde hM = ∑ j ∈ Finset.Icc 1 M, fDiag M (tensor2 (pIdem j) (pIdem j)) := by
    rw [hM_eq, hM_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj1 := (Finset.mem_Icc.mp hj).1
    rw [hM_sum]
    rw [Finset.sum_eq_single j]
    · rw [hM_smul, hM_phi j j hj1 hj1, if_pos rfl, mul_one]
    · intro k hk hkj
      have hk1 := (Finset.mem_Icc.mp hk).1
      rw [hM_smul, hM_phi j k hj1 hk1, if_neg (Ne.symm hkj), mul_zero]
    · intro h; exact absurd hj h
  have hlower : (M : ℝ) / 4 ≤ ‖Mtilde hM‖ := by
    have hre : (M : ℝ) / 4 ≤ (Mtilde hM).re := by
      rw [hM_val, Complex.re_sum]
      calc (M : ℝ) / 4 = ∑ _j ∈ Finset.Icc 1 M, (1 / 4 : ℝ) := by
            simp [Finset.sum_const, Nat.card_Icc]; ring
        _ ≤ ∑ j ∈ Finset.Icc 1 M, (fDiag M (tensor2 (pIdem j) (pIdem j))).re :=
            Finset.sum_le_sum fun j hj =>
              fDiag_pIdem_re_ge (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2
    exact hre.trans (Complex.re_le_norm _)
  have hnorm_hM : ‖hM‖ ≤ 4 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w => ?_
    change ‖fDiag M (lmul2 (uSum M) (rmul2 (uSum M) w))‖ ≤ 4 * ‖w‖
    calc ‖fDiag M (lmul2 (uSum M) (rmul2 (uSum M) w))‖
        ≤ ‖fDiag M‖ * ‖lmul2 (uSum M) (rmul2 (uSum M) w)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * (‖uSum M‖ * ‖rmul2 (uSum M) w‖) :=
          mul_le_mul (opNorm_fDiag_le M) (norm_lmul2_le _ _) (norm_nonneg _) zero_le_one
      _ ≤ 1 * (2 * (2 * ‖w‖)) := by
          have h1 : ‖rmul2 (uSum M) w‖ ≤ 2 * ‖w‖ :=
            (norm_rmul2_le (uSum M) w).trans (mul_le_mul_of_nonneg_right (norm_uSum_le M) (norm_nonneg _))
          have h2 : ‖uSum M‖ * ‖rmul2 (uSum M) w‖ ≤ 2 * (2 * ‖w‖) :=
            mul_le_mul (norm_uSum_le M) h1 (norm_nonneg _) (by norm_num)
          linarith
      _ = 4 * ‖w‖ := by ring
  have hupper : ‖Mtilde hM‖ ≤ 4 * C := by
    have hC0 : 0 ≤ C := by dsimp only [C]; positivity
    calc ‖Mtilde hM‖ ≤ C * ‖hM‖ := hM_bound hM
      _ ≤ C * 4 := mul_le_mul_of_nonneg_left hnorm_hM hC0
      _ = 4 * C := mul_comm _ _
  linarith


/-! ### Section 7: Corner homomorphism `θB : cornerSubalgebra A pA →L[ℂ] L1` and `OMA.disproof` -/

/-- The idempotent `pA = δ_1 ∈ Alg 0 ⊆ A`. -/
def pA : A := δA 0 1

lemma pA_mul_pA : pA * pA = pA := by
  unfold pA
  rw [δA_mul, mul_one]

/-- Level-`n` representative of `pA` inside `Alg n`. -/
def pAlg (n : ℕ) : Alg n := lift (Nat.zero_le n) (Alg.δ 0 1)

lemma ι_pAlg (n : ℕ) : ι n (pAlg n) = pA :=
  ι_lift (Nat.zero_le n) (Alg.δ 0 1)

lemma unit_modPow_zero (u : (ZMod (modPow 0))ˣ) : u = 1 := by
  apply Units.ext
  apply ZMod.val_injective
  have hodd : (u : ZMod (modPow 0)).val % 2 = 1 := unit_val_odd u
  have hlt : (u : ZMod (modPow 0)).val < 2 := (u : ZMod (modPow 0)).val_lt
  change (u : ZMod (modPow 0)).val = (1 : ZMod (modPow 0)).val
  have hone : (1 : ZMod (modPow 0)).val = 1 := rfl
  omega

lemma pAlg_apply (n : ℕ) (g : Γ n) :
    (pAlg n).toFun g = if g.x = 0 then (2 : ℂ)⁻¹ ^ n else 0 := by
  induction n with
  | zero =>
    change (lift (le_refl 0) (Alg.δ 0 1)).toFun g = if g.x = 0 then (2 : ℂ)⁻¹ ^ 0 else 0
    rw [lift_refl, Alg.δ_apply, pow_zero]
    have heq : g = 1 ↔ g.x = 0 := by
      constructor
      · intro h; subst h; rfl
      · intro hx; apply Γ.ext; exact hx; exact unit_modPow_zero g.u
    by_cases hx : g.x = 0
    · simp [heq.mpr hx]
    · simp [hx, show g ≠ 1 from fun h => hx (heq.mp h)]
  | succ n ih =>
    have hstep : pAlg (n + 1) = step n (pAlg n) := lift_succ_right (Nat.zero_le n) (Alg.δ 0 1)
    rw [hstep, step_apply]
    by_cases hg : isEvenX g
    · rw [if_pos hg, ih (πΓ n g)]
      have hlt : g.x.val < 2 * modPow n := by rw [← modPow_succ]; exact g.x.val_lt
      have hdiv_lt : g.x.val / 2 < modPow n := by omega
      have hval : (πΓ n g).x.val = g.x.val / 2 := by
        change ((g.x.val / 2 : ℕ) : ZMod (modPow n)).val = g.x.val / 2
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hdiv_lt]
      have hx0 : (πΓ n g).x = 0 ↔ g.x = 0 := by
        constructor
        · intro h
          apply ZMod.val_injective
          have h1 : g.x.val / 2 = 0 := by rw [← hval, h, ZMod.val_zero]
          have h2 : g.x.val % 2 = 0 := hg
          rw [ZMod.val_zero]
          omega
        · intro h
          apply ZMod.val_injective
          rw [hval, h, ZMod.val_zero, ZMod.val_zero]
      by_cases hgx : g.x = 0
      · rw [if_pos (hx0.mpr hgx), if_pos hgx, pow_succ']
      · rw [if_neg (fun h => hgx (hx0.mp h)), if_neg hgx, mul_zero]
    · rw [if_neg hg]
      have hgx : g.x ≠ 0 := by
        intro h
        apply hg
        change g.x.val % 2 = 0
        rw [h, ZMod.val_zero]
      rw [if_neg hgx]

/-- The 2-adic level `ord2 n x ∈ {0, ..., n + 1}` of `x : ZMod (modPow n)`. -/
def ord2 (n : ℕ) (x : ZMod (modPow n)) : ℕ :=
  if x.val = 0 then 0 else (n + 1) - x.val.factorization 2

lemma ord2_le (n : ℕ) (x : ZMod (modPow n)) : ord2 n x ≤ n + 1 := by
  unfold ord2; split_ifs <;> omega

lemma ord2_le_iff {n k : ℕ} (hk : k ≤ n + 1) (x : ZMod (modPow n)) :
    ord2 n x ≤ k ↔ 2 ^ (n + 1 - k) ∣ x.val := by
  by_cases hx : x.val = 0
  · simp [ord2, hx]
  · have hlt : x.val.factorization 2 < n + 1 := by
      by_contra hge
      push Not at hge
      have hdvd : 2 ^ (n + 1) ∣ x.val :=
        (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hx).mpr hge
      have hle : modPow n ≤ x.val := Nat.le_of_dvd (Nat.pos_of_ne_zero hx) hdvd
      exact absurd x.val_lt (not_lt.mpr hle)
    rw [ord2, if_neg hx, Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hx]
    omega

lemma ord2_eq_zero_iff {n : ℕ} (x : ZMod (modPow n)) : ord2 n x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hdvd : 2 ^ (n + 1) ∣ x.val := by
      simpa using (ord2_le_iff (Nat.zero_le (n + 1)) x).mp (by omega)
    apply ZMod.val_injective
    rw [ZMod.val_zero]
    by_contra hne
    have hle : modPow n ≤ x.val := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd
    exact absurd x.val_lt (not_lt.mpr hle)
  · intro h; subst h; simp [ord2]

lemma ord2_eq_iff {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ n + 1) (x : ZMod (modPow n)) :
    ord2 n x = k ↔ 2 ^ (n + 1 - k) ∣ x.val ∧ ¬ 2 ^ (n + 2 - k) ∣ x.val := by
  have h1 : ord2 n x = k ↔ ord2 n x ≤ k ∧ ¬ ord2 n x ≤ k - 1 := by omega
  rw [h1, ord2_le_iff hk2, ord2_le_iff (by omega : k - 1 ≤ n + 1)]
  have hsub : n + 1 - (k - 1) = n + 2 - k := by omega
  rw [hsub]

lemma ord2_πΓ {n : ℕ} {g : Γ (n + 1)} (hg : isEvenX g) :
    ord2 n (πΓ n g).x = ord2 (n + 1) g.x := by
  have hlt : g.x.val < 2 * modPow n := by rw [← modPow_succ]; exact g.x.val_lt
  have hdiv_lt : g.x.val / 2 < modPow n := by omega
  have hval : (πΓ n g).x.val = g.x.val / 2 := by
    change ((g.x.val / 2 : ℕ) : ZMod (modPow n)).val = g.x.val / 2
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hdiv_lt]
  have hgx : g.x.val = 2 * (πΓ n g).x.val := by
    have hev : g.x.val % 2 = 0 := hg
    omega
  have hle_n1 : ord2 (n + 1) g.x ≤ n + 1 := by
    rw [ord2_le_iff (n := n + 1) (k := n + 1) (by omega)]
    have hsub : n + 1 + 1 - (n + 1) = 1 := by omega
    rw [hsub, pow_one, hgx]
    exact dvd_mul_right 2 _
  have hiff : ∀ k ≤ n + 1, ord2 n (πΓ n g).x ≤ k ↔ ord2 (n + 1) g.x ≤ k := by
    intro k hk
    rw [ord2_le_iff hk, ord2_le_iff (n := n + 1) (by omega : k ≤ n + 1 + 1)]
    have hsub : n + 1 + 1 - k = (n + 1 - k) + 1 := by omega
    rw [hsub, pow_succ', hgx]
    exact (mul_dvd_mul_iff_left (by decide : 2 ≠ 0)).symm
  exact le_antisymm
    ((hiff (ord2 (n + 1) g.x) hle_n1).mpr le_rfl)
    ((hiff (ord2 n (πΓ n g).x) (ord2_le n _)).mp le_rfl)

lemma ord2_mul_le {n : ℕ} (a x : ZMod (modPow n)) : ord2 n (a * x) ≤ ord2 n x := by
  have hk : ord2 n x ≤ n + 1 := ord2_le n x
  rw [ord2_le_iff hk]
  have hdvd_x : 2 ^ (n + 1 - ord2 n x) ∣ x.val := (ord2_le_iff hk x).mp le_rfl
  have hdvd_mod : 2 ^ (n + 1 - ord2 n x) ∣ modPow n := pow_dvd_pow 2 (by omega)
  rw [ZMod.val_mul, Nat.dvd_mod_iff hdvd_mod]
  exact dvd_mul_of_dvd_right hdvd_x _

lemma ord2_unit_mul {n : ℕ} (u : (ZMod (modPow n))ˣ) (x : ZMod (modPow n)) :
    ord2 n ((u : ZMod (modPow n)) * x) = ord2 n x := by
  refine le_antisymm (ord2_mul_le _ _) ?_
  have h := ord2_mul_le ((u⁻¹ : (ZMod (modPow n))ˣ) : ZMod (modPow n)) ((u : ZMod (modPow n)) * x)
  have hmul : ((u⁻¹ : (ZMod (modPow n))ˣ) : ZMod (modPow n)) * ((u : ZMod (modPow n)) * x) = x := by
    rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  rwa [hmul] at h

lemma ord2_neg {n : ℕ} (x : ZMod (modPow n)) : ord2 n (-x) = ord2 n x := by
  refine le_antisymm ?_ ?_
  · simpa using ord2_mul_le (-1 : ZMod (modPow n)) x
  · have := ord2_mul_le (-1 : ZMod (modPow n)) (-x)
    simpa using this

lemma ord2_add_le {n : ℕ} (x y : ZMod (modPow n)) :
    ord2 n (x + y) ≤ max (ord2 n x) (ord2 n y) := by
  set k := max (ord2 n x) (ord2 n y)
  have hk : k ≤ n + 1 := max_le (ord2_le n x) (ord2_le n y)
  rw [ord2_le_iff hk]
  have hx : 2 ^ (n + 1 - k) ∣ x.val := (ord2_le_iff hk x).mp (le_max_left _ _)
  have hy : 2 ^ (n + 1 - k) ∣ y.val := (ord2_le_iff hk y).mp (le_max_right _ _)
  have hmod : 2 ^ (n + 1 - k) ∣ modPow n := pow_dvd_pow 2 (by omega)
  rw [ZMod.val_add, Nat.dvd_mod_iff hmod]
  exact dvd_add hx hy

lemma ord2_add_of_lt {n : ℕ} {x y : ZMod (modPow n)} (h : ord2 n x < ord2 n y) :
    ord2 n (x + y) = ord2 n y := by
  refine le_antisymm ((ord2_add_le x y).trans (max_le h.le le_rfl)) ?_
  have h1 : ord2 n y = ord2 n ((x + y) + (-x)) := by congr 1; ring
  have h2 := (h1 ▸ ord2_add_le (x + y) (-x))
  rw [ord2_neg] at h2
  exact le_of_not_gt fun hlt => not_lt_of_ge h2 (max_lt hlt h)

lemma ord2_add_lt_of_eq {n : ℕ} {x y : ZMod (modPow n)}
    (h1 : 1 ≤ ord2 n x) (heq : ord2 n x = ord2 n y) :
    ord2 n (x + y) < ord2 n x := by
  set k := ord2 n x
  have hk2 : k ≤ n + 1 := ord2_le n x
  obtain ⟨hdx, hndx⟩ := (ord2_eq_iff h1 hk2 x).mp rfl
  obtain ⟨hdy, hndy⟩ := (ord2_eq_iff h1 hk2 y).mp heq.symm
  rcases hdx with ⟨a, ha⟩
  rcases hdy with ⟨b, hb⟩
  have hpow : 2 ^ (n + 2 - k) = 2 ^ (n + 1 - k) * 2 := by
    have hsub : n + 2 - k = (n + 1 - k) + 1 := by omega
    rw [hsub, pow_succ]
  have ha_odd : a % 2 = 1 := by
    by_contra hne
    have h2 : 2 ∣ a := Nat.dvd_of_mod_eq_zero (by omega)
    rcases h2 with ⟨a', rfl⟩
    apply hndx
    refine ⟨a', ?_⟩
    rw [ha, hpow]; ring
  have hb_odd : b % 2 = 1 := by
    by_contra hne
    have h2 : 2 ∣ b := Nat.dvd_of_mod_eq_zero (by omega)
    rcases h2 with ⟨b', rfl⟩
    apply hndy
    refine ⟨b', ?_⟩
    rw [hb, hpow]; ring
  have hab_even : 2 ∣ a + b := Nat.dvd_of_mod_eq_zero (by omega)
  rcases hab_even with ⟨c, hc⟩
  have hsum_dvd : 2 ^ (n + 2 - k) ∣ x.val + y.val := by
    refine ⟨c, ?_⟩
    rw [ha, hb, ← mul_add, hc, hpow]; ring
  have hmod : 2 ^ (n + 2 - k) ∣ modPow n := pow_dvd_pow 2 (by omega)
  have hle : ord2 n (x + y) ≤ k - 1 := by
    rw [ord2_le_iff (by omega : k - 1 ≤ n + 1)]
    have hsub : n + 1 - (k - 1) = n + 2 - k := by omega
    rw [hsub, ZMod.val_add, Nat.dvd_mod_iff hmod]
    exact hsum_dvd
  omega

/-- The subgroup `subX n k = { x : ZMod (modPow n) | ord2 n x ≤ k }`. -/
def subX (n k : ℕ) : Finset (ZMod (modPow n)) :=
  Finset.univ.filter (fun x => ord2 n x ≤ k)

/-- The unit orbit `orbX n k = { x : ZMod (modPow n) | ord2 n x = k }`. -/
def orbX (n k : ℕ) : Finset (ZMod (modPow n)) :=
  Finset.univ.filter (fun x => ord2 n x = k)

lemma mem_subX {n k : ℕ} {x : ZMod (modPow n)} : x ∈ subX n k ↔ ord2 n x ≤ k := by
  simp [subX]

lemma mem_orbX {n k : ℕ} {x : ZMod (modPow n)} : x ∈ orbX n k ↔ ord2 n x = k := by
  simp [orbX]

lemma card_subX {n k : ℕ} (hk : k ≤ n + 1) : (subX n k).card = 2 ^ k := by
  have heq : subX n k = (Finset.range (2 ^ k)).image
      (fun t : ℕ => ((2 ^ (n + 1 - k) * t : ℕ) : ZMod (modPow n))) := by
    ext x
    simp only [mem_subX, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hx
      obtain ⟨t, ht⟩ := (ord2_le_iff hk x).mp hx
      have ht_lt : t < 2 ^ k := by
        have h1 : 2 ^ (n + 1 - k) * t < 2 ^ (n + 1 - k) * 2 ^ k := by
          rw [← pow_add, show n + 1 - k + k = n + 1 by omega, ← ht]
          exact x.val_lt
        exact lt_of_mul_lt_mul_left h1 (Nat.zero_le _)
      refine ⟨t, ht_lt, ?_⟩
      rw [← ht, ZMod.natCast_zmod_val]
    · rintro ⟨t, ht, rfl⟩
      rw [ord2_le_iff hk]
      have hlt : 2 ^ (n + 1 - k) * t < modPow n := by
        calc 2 ^ (n + 1 - k) * t < 2 ^ (n + 1 - k) * 2 ^ k :=
              Nat.mul_lt_mul_of_pos_left ht (pow_pos (by decide) _)
          _ = modPow n := by rw [← pow_add]; congr 1; omega
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      exact dvd_mul_right _ _
  rw [heq, Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb hab
  have ha' : 2 ^ (n + 1 - k) * a < modPow n := by
    calc 2 ^ (n + 1 - k) * a < 2 ^ (n + 1 - k) * 2 ^ k :=
          Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp ha) (pow_pos (by decide) _)
      _ = modPow n := by rw [← pow_add]; congr 1; omega
  have hb' : 2 ^ (n + 1 - k) * b < modPow n := by
    calc 2 ^ (n + 1 - k) * b < 2 ^ (n + 1 - k) * 2 ^ k :=
          Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hb) (pow_pos (by decide) _)
      _ = modPow n := by rw [← pow_add]; congr 1; omega
  have hval := congrArg ZMod.val hab
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at hval
  exact Nat.mul_left_cancel (pow_pos (by decide) _) hval

lemma card_orbX_zero (n : ℕ) : (orbX n 0).card = 1 := by
  have heq : orbX n 0 = subX n 0 := by ext x; simp [mem_orbX, mem_subX]
  rw [heq, card_subX (Nat.zero_le _), pow_zero]

lemma card_orbX_pos {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ n + 1) : (orbX n k).card = 2 ^ (k - 1) := by
  have hdisj : Disjoint (orbX n k) (subX n (k - 1)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [mem_orbX] at hx1; rw [mem_subX] at hx2; omega
  have hunion : orbX n k ∪ subX n (k - 1) = subX n k := by
    ext x; simp only [Finset.mem_union, mem_orbX, mem_subX]; omega
  have hcard : (orbX n k).card + (subX n (k - 1)).card = (subX n k).card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  rw [card_subX (by omega), card_subX hk2] at hcard
  have hpow : 2 ^ k = 2 ^ (k - 1) * 2 := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
  omega

lemma card_orbX_ne_zero {n k : ℕ} (hk : k ≤ n + 1) : (orbX n k).card ≠ 0 := by
  by_cases hk0 : k = 0
  · subst hk0; rw [card_orbX_zero]; decide
  · rw [card_orbX_pos (by omega) hk]; exact pow_ne_zero _ (by decide)

lemma card_units_modPow (n : ℕ) : Fintype.card (ZMod (modPow n))ˣ = 2 ^ n := by
  rw [ZMod.card_units_eq_totient, modPow, Nat.totient_prime_pow Nat.prime_two (Nat.succ_pos n)]
  simp

lemma exists_unit_mul_eq {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ n + 1)
    {x y : ZMod (modPow n)} (hx : ord2 n x = k) (hy : ord2 n y = k) :
    ∃ w : (ZMod (modPow n))ˣ, (w : ZMod (modPow n)) * x = y := by
  have hrep : ∀ z : ZMod (modPow n), ord2 n z = k →
      ∃ u : (ZMod (modPow n))ˣ, (u : ZMod (modPow n)) * ((2 ^ (n + 1 - k) : ℕ) : ZMod (modPow n)) = z := by
    intro z hz
    obtain ⟨⟨a, ha⟩, hnd⟩ := (ord2_eq_iff hk1 hk2 z).mp hz
    have hpow : 2 ^ (n + 2 - k) = 2 ^ (n + 1 - k) * 2 := by
      have hsub : n + 2 - k = (n + 1 - k) + 1 := by omega
      rw [hsub, pow_succ]
    have ha_odd : a % 2 = 1 := by
      by_contra hne
      have h2 : 2 ∣ a := Nat.dvd_of_mod_eq_zero (by omega)
      rcases h2 with ⟨a', rfl⟩
      apply hnd; refine ⟨a', ?_⟩; rw [ha, hpow]; ring
    have hcop2 : Nat.Coprime a 2 := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]; omega
    have hcop : Nat.Coprime a (modPow n) := hcop2.pow_right (n + 1)
    refine ⟨ZMod.unitOfCoprime a hcop, ?_⟩
    rw [ZMod.coe_unitOfCoprime, ← Nat.cast_mul, mul_comm, ← ha, ZMod.natCast_zmod_val]
  obtain ⟨ux, hux⟩ := hrep x hx
  obtain ⟨uy, huy⟩ := hrep y hy
  refine ⟨uy * ux⁻¹, ?_⟩
  rw [← hux, ← mul_assoc, ← Units.val_mul, mul_assoc, inv_mul_cancel, mul_one, huy]

lemma card_units_mul_eq {n k : ℕ} (hk : k ≤ n + 1) {x y : ZMod (modPow n)}
    (hx : ord2 n x = k) (hy : ord2 n y = k) :
    (Finset.univ.filter (fun v : (ZMod (modPow n))ˣ => (v : ZMod (modPow n)) * x = y)).card *
      (orbX n k).card = 2 ^ n := by
  by_cases hk0 : k = 0
  · subst hk0
    have hx0 : x = 0 := (ord2_eq_zero_iff x).mp hx
    have hy0 : y = 0 := (ord2_eq_zero_iff y).mp hy
    subst hx0; subst hy0
    rw [card_orbX_zero, mul_one, Finset.filter_true_of_mem (fun _ _ => mul_zero _),
      Finset.card_univ, card_units_modPow]
  · have hk1 : 1 ≤ k := by omega
    have hconst : ∀ z ∈ orbX n k,
        (Finset.univ.filter (fun v : (ZMod (modPow n))ˣ => (v : ZMod (modPow n)) * x = z)).card =
        (Finset.univ.filter (fun v : (ZMod (modPow n))ˣ => (v : ZMod (modPow n)) * x = y)).card := by
      intro z hz
      obtain ⟨w, hw⟩ := exists_unit_mul_eq hk1 hk hy (mem_orbX.mp hz)
      symm
      refine Finset.card_bij (fun v _ => w * v) ?_ ?_ ?_
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        rw [Units.val_mul, mul_assoc, hv, hw]
      · intro v1 _ v2 _ h; exact mul_left_cancel h
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        refine ⟨w⁻¹ * v, ?_, mul_inv_cancel_left w v⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Units.val_mul, mul_assoc, hv, ← hw, ← mul_assoc, ← Units.val_mul,
          inv_mul_cancel, Units.val_one, one_mul]
    have hmaps : ∀ v ∈ (Finset.univ : Finset (ZMod (modPow n))ˣ),
        (v : ZMod (modPow n)) * x ∈ orbX n k := fun v _ => by
      rw [mem_orbX, ord2_unit_mul, hx]
    have htot : (Finset.univ : Finset (ZMod (modPow n))ˣ).card =
        ∑ z ∈ orbX n k, (Finset.univ.filter (fun v : (ZMod (modPow n))ˣ =>
          (v : ZMod (modPow n)) * x = z)).card :=
      Finset.card_eq_sum_card_fiberwise hmaps
    rw [Finset.card_univ, card_units_modPow] at htot
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm] at htot
    exact htot.symm

/-- Level-`n` map `θAlg n : Alg n → L1` summing over 2-adic orbits. -/
def θAlg (n : ℕ) (f : Alg n) : L1 :=
  L1.mkOfSummable
    (fun k => ∑ g ∈ Finset.univ.filter (fun g : Γ n => ord2 n g.x = k), f.toFun g)
    (summable_of_ne_finset_zero (s := Finset.range (n + 2)) fun k hk => by
      have hgt : n + 1 < k := by rw [Finset.mem_range] at hk; omega
      have hempty : Finset.univ.filter (fun g : Γ n => ord2 n g.x = k) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro g _; have := ord2_le n g.x; omega
      rw [hempty, Finset.sum_empty, norm_zero])

lemma θAlg_apply (n : ℕ) (f : Alg n) (k : ℕ) :
    θAlg n f k = ∑ g ∈ Finset.univ.filter (fun g : Γ n => ord2 n g.x = k), f.toFun g := rfl

lemma θAlg_apply_of_gt (n : ℕ) (f : Alg n) {k : ℕ} (hk : n + 1 < k) : θAlg n f k = 0 := by
  rw [θAlg_apply]
  refine Finset.sum_eq_zero fun g hg => ?_
  have := (Finset.mem_filter.mp hg).2
  have := ord2_le n g.x
  omega

lemma θAlg_zero (n : ℕ) : θAlg n 0 = 0 := by
  ext k; simp [θAlg_apply]

lemma θAlg_add (n : ℕ) (f h : Alg n) : θAlg n (f + h) = θAlg n f + θAlg n h := by
  ext k; simp [θAlg_apply, Finset.sum_add_distrib]

lemma θAlg_smul (n : ℕ) (c : ℂ) (f : Alg n) : θAlg n (c • f) = c • θAlg n f := by
  ext k; simp [θAlg_apply, Finset.mul_sum]

lemma θAlg_eq_sum_eb (n : ℕ) (f : Alg n) :
    θAlg n f = ∑ k ∈ Finset.range (n + 2), θAlg n f k • eb k := by
  ext m
  rw [L1.sum_apply]
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, eb_apply]
  by_cases hm : m < n + 2
  · rw [Finset.sum_eq_single m]
    · simp
    · intro k _ hkm; simp [Ne.symm hkm]
    · intro h; exact absurd (Finset.mem_range.mpr hm) h
  · rw [θAlg_apply_of_gt n f (by omega)]
    symm
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    simp [show m ≠ k by omega]

lemma norm_θAlg_le (n : ℕ) (f : Alg n) : ‖θAlg n f‖ ≤ ‖f‖ := by
  rw [L1.norm_eq, Alg.norm_def]
  rw [tsum_eq_sum (s := Finset.range (n + 2)) fun k hk => by
    rw [θAlg_apply_of_gt n f (by rw [Finset.mem_range] at hk; omega), norm_zero]]
  calc ∑ k ∈ Finset.range (n + 2), ‖θAlg n f k‖
      ≤ ∑ k ∈ Finset.range (n + 2),
          ∑ g ∈ Finset.univ.filter (fun g : Γ n => ord2 n g.x = k), ‖f.toFun g‖ :=
        Finset.sum_le_sum fun k _ => norm_sum_le _ _
    _ = ∑ g : Γ n, ‖f.toFun g‖ :=
        Finset.sum_fiberwise_of_maps_to (fun g _ => Finset.mem_range.mpr (by have := ord2_le n g.x; omega)) _

lemma θAlg_step (n : ℕ) (f : Alg n) : θAlg (n + 1) (step n f) = θAlg n f := by
  ext k
  rw [θAlg_apply, θAlg_apply]
  have h1 : ∑ g ∈ Finset.univ.filter (fun g : Γ (n + 1) => ord2 (n + 1) g.x = k), (step n f).toFun g =
      ∑ g : { g : Γ (n + 1) // isEvenX g },
        if ord2 n (πΓ n g.1).x = k then (2 : ℂ)⁻¹ * f.toFun (πΓ n g.1) else 0 := by
    rw [Finset.sum_filter]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun g : Γ (n + 1) => isEvenX g)]
    have hzero : ∑ g ∈ Finset.univ.filter (fun g : Γ (n + 1) => ¬ isEvenX g),
        (if ord2 (n + 1) g.x = k then (step n f).toFun g else 0) = 0 := by
      refine Finset.sum_eq_zero fun g hg => ?_
      simp [step_apply, (Finset.mem_filter.mp hg).2]
    rw [hzero, add_zero]
    rw [Finset.sum_subtype (p := fun g : Γ (n + 1) => isEvenX g)
      (Finset.univ.filter (fun g : Γ (n + 1) => isEvenX g)) (fun _ => by simp)]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [step_apply, if_pos g.2, ord2_πΓ g.2]
  rw [h1]
  have h2 : (∑ g : { g : Γ (n + 1) // isEvenX g },
        if ord2 n (πΓ n g.1).x = k then (2 : ℂ)⁻¹ * f.toFun (πΓ n g.1) else 0) =
      ∑ p : Γ n × Bool, if ord2 n p.1.x = k then (2 : ℂ)⁻¹ * f.toFun p.1 else 0 :=
    Fintype.sum_equiv (evenEquiv n) _ _ fun _ => rfl
  rw [h2]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Finset.sum_filter]
  refine Finset.sum_congr rfl fun g _ => ?_
  split_ifs <;> ring

lemma θAlg_lift {n m : ℕ} (h : n ≤ m) (f : Alg n) : θAlg m (lift h f) = θAlg n f := by
  induction m with
  | zero =>
    obtain rfl : n = 0 := Nat.eq_zero_of_le_zero h
    rw [lift_refl]
  | succ m ih =>
    by_cases heq : n = m + 1
    · subst heq; rw [lift_refl]
    · have h' : n ≤ m := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h heq)
      rw [lift_succ_right h', θAlg_step, ih h']

/-- The continuous linear map `θPre : PreA →L[ℂ] L1`. -/
def θPreFun : PreA → L1 :=
  Quotient.lift (fun a : RawA => θAlg a.1 a.2) fun a b h => by
    rw [rawEquiv_iff] at h
    rcases h with ⟨k, h1, h2, heq⟩
    rw [← θAlg_lift h1, heq, θAlg_lift h2]

def θPre : PreA →L[ℂ] L1 :=
  LinearMap.mkContinuous
    { toFun := θPreFun
      map_add' := fun x y => by
        rcases PreA.exists_common2 x y with ⟨n, a, b, rfl, rfl⟩
        rw [← PreA.ofAlg_add]
        exact θAlg_add n a b
      map_smul' := fun c x => by
        refine Quotient.inductionOn x fun ⟨n, a⟩ => ?_
        exact θAlg_smul n c a }
    1 fun x => by
      refine Quotient.inductionOn x fun ⟨n, a⟩ => ?_
      rw [one_mul]
      exact norm_θAlg_le n a

/-- Extension `θA : A →L[ℂ] L1` of `θPre`. -/
def θA : A →L[ℂ] L1 := extendA θPre

lemma θA_ι (n : ℕ) (f : Alg n) : θA (ι n f) = θAlg n f :=
  extendA_toA θPre (PreA.ofAlg f)

/-- Orbit-indicator basis element `eAlg n k ∈ Alg n` (normalized to have `θAlg n (eAlg n k) = eb k`). -/
def eAlg (n k : ℕ) : Alg n :=
  ⟨fun g => if ord2 n g.x = k then (((orbX n k).card * 2 ^ n : ℕ) : ℂ)⁻¹ else 0⟩

lemma eAlg_apply (n k : ℕ) (g : Γ n) :
    (eAlg n k).toFun g = if ord2 n g.x = k then (((orbX n k).card * 2 ^ n : ℕ) : ℂ)⁻¹ else 0 := rfl

lemma card_filter_ord2 (n k : ℕ) :
    (Finset.univ.filter (fun g : Γ n => ord2 n g.x = k)).card = (orbX n k).card * 2 ^ n := by
  have h1 : (Finset.univ.filter (fun g : Γ n => ord2 n g.x = k)).card =
      ((orbX n k) ×ˢ (Finset.univ : Finset (ZMod (modPow n))ˣ)).card := by
    refine Finset.card_bij (fun g _ => (g.x, g.u)) ?_ ?_ ?_
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      simp [Finset.mem_product, mem_orbX, hg]
    · intro g1 _ g2 _ h
      exact Γ.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2
    · intro p hp
      simp only [Finset.mem_product, mem_orbX, Finset.mem_univ, and_true] at hp
      exact ⟨⟨p.1, p.2⟩, by simp [hp], rfl⟩
  rw [h1, Finset.card_product, Finset.card_univ, card_units_modPow]

lemma θAlg_eAlg {n k : ℕ} (hk : k ≤ n + 1) : θAlg n (eAlg n k) = eb k := by
  ext m
  rw [θAlg_apply, eb_apply]
  by_cases hmk : m = k
  · subst hmk
    rw [if_pos rfl]
    have hconst : ∀ g ∈ Finset.univ.filter (fun g : Γ n => ord2 n g.x = m),
        (eAlg n m).toFun g = (((orbX n m).card * 2 ^ n : ℕ) : ℂ)⁻¹ := fun g hg => by
      simp [eAlg_apply, (Finset.mem_filter.mp hg).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, card_filter_ord2]
    have hne : (((orbX n m).card * 2 ^ n : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (mul_ne_zero (card_orbX_ne_zero hk) (pow_ne_zero n (by decide)))
    exact mul_inv_cancel₀ hne
  · rw [if_neg hmk]
    refine Finset.sum_eq_zero fun g hg => ?_
    have hgm := (Finset.mem_filter.mp hg).2
    simp [eAlg_apply, show ord2 n g.x ≠ k by omega]

lemma sum_Γ_eq {n : ℕ} {M : Type*} [AddCommMonoid M] (F : Γ n → M) :
    ∑ g : Γ n, F g = ∑ x : ZMod (modPow n), ∑ u : (ZMod (modPow n))ˣ, F ⟨x, u⟩ := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Γ.equivProd n) F (fun p => F ⟨p.1, p.2⟩) fun _ => rfl

lemma pAlg_mul_eAlg (n k : ℕ) : pAlg n * eAlg n k = eAlg n k := Alg.ext fun g => by
  rw [Alg.mul_apply]
  have h1 : ∑ s : Γ n, (pAlg n).toFun s * (eAlg n k).toFun (s⁻¹ * g) =
      ∑ v : (ZMod (modPow n))ˣ, (2 : ℂ)⁻¹ ^ n * (eAlg n k).toFun (⟨0, v⟩⁻¹ * g) := by
    rw [sum_Γ_eq, Finset.sum_eq_single (0 : ZMod (modPow n))]
    · refine Finset.sum_congr rfl fun v _ => ?_
      simp [pAlg_apply]
    · intro x _ hx
      refine Finset.sum_eq_zero fun v _ => ?_
      simp [pAlg_apply, hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1]
  have hconst : ∀ v : (ZMod (modPow n))ˣ,
      (eAlg n k).toFun (⟨0, v⟩⁻¹ * g) = (eAlg n k).toFun g := fun v => by
    simp only [eAlg_apply, Γ.mul_x, Γ.inv_x, Γ.inv_u, mul_zero, zero_add, ord2_unit_mul]
  simp only [hconst, Finset.sum_const, Finset.card_univ, card_units_modPow, nsmul_eq_mul]
  have hinv : ((2 ^ n : ℕ) : ℂ) * (2 : ℂ)⁻¹ ^ n = 1 := by
    push_cast; rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
  linear_combination (eAlg n k).toFun g * hinv

lemma eAlg_mul_pAlg (n k : ℕ) : eAlg n k * pAlg n = eAlg n k := Alg.ext fun g => by
  rw [Alg.mul_apply]
  have hchg : ∑ s : Γ n, (eAlg n k).toFun s * (pAlg n).toFun (s⁻¹ * g) =
      ∑ t : Γ n, (eAlg n k).toFun (g * t⁻¹) * (pAlg n).toFun t := by
    refine Fintype.sum_equiv
      { toFun := fun s => s⁻¹ * g
        invFun := fun t => g * t⁻¹
        left_inv := fun s => by simp
        right_inv := fun t => by simp } _ _ fun s => ?_
    simp
  rw [hchg]
  have h1 : ∑ t : Γ n, (eAlg n k).toFun (g * t⁻¹) * (pAlg n).toFun t =
      ∑ w : (ZMod (modPow n))ˣ, (eAlg n k).toFun (g * ⟨0, w⟩⁻¹) * (2 : ℂ)⁻¹ ^ n := by
    rw [sum_Γ_eq, Finset.sum_eq_single (0 : ZMod (modPow n))]
    · refine Finset.sum_congr rfl fun w _ => ?_
      simp [pAlg_apply]
    · intro x _ hx
      refine Finset.sum_eq_zero fun w _ => ?_
      simp [pAlg_apply, hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1]
  have hconst : ∀ w : (ZMod (modPow n))ˣ,
      (eAlg n k).toFun (g * ⟨0, w⟩⁻¹) = (eAlg n k).toFun g := fun w => by
    simp [eAlg_apply]
  simp only [hconst, Finset.sum_const, Finset.card_univ, card_units_modPow, nsmul_eq_mul]
  have hinv : ((2 ^ n : ℕ) : ℂ) * (2 : ℂ)⁻¹ ^ n = 1 := by
    push_cast; rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
  linear_combination (eAlg n k).toFun g * hinv

lemma pAlg_mul_f_mul_pAlg (n : ℕ) (f : Alg n) :
    pAlg n * f * pAlg n = ∑ k ∈ Finset.range (n + 2), θAlg n f k • eAlg n k := Alg.ext fun g => by
  rw [Alg.sum_apply]
  set k := ord2 n g.x
  have hk : k ≤ n + 1 := ord2_le n g.x
  have hRHS : (∑ r ∈ Finset.range (n + 2), (θAlg n f r • eAlg n r).toFun g) =
      θAlg n f k * (((orbX n k).card * 2 ^ n : ℕ) : ℂ)⁻¹ := by
    rw [Finset.sum_eq_single k]
    · simp [eAlg_apply, k]
    · intro r _ hrk; simp [eAlg_apply, k, Ne.symm hrk]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  rw [hRHS]
  have hstep1 : ∀ h : Alg n, ∀ s : Γ n,
      (pAlg n * h).toFun s = (2 : ℂ)⁻¹ ^ n * ∑ v : (ZMod (modPow n))ˣ, h.toFun (⟨0, v⟩⁻¹ * s) := by
    intro h s
    rw [Alg.mul_apply, sum_Γ_eq, Finset.sum_eq_single (0 : ZMod (modPow n))]
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by simp [pAlg_apply]
    · intro x _ hx; refine Finset.sum_eq_zero fun v _ => by simp [pAlg_apply, hx]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  have hstep2 : ∀ h : Alg n, ∀ s : Γ n,
      (h * pAlg n).toFun s = (2 : ℂ)⁻¹ ^ n * ∑ w : (ZMod (modPow n))ˣ, h.toFun (s * ⟨0, w⟩⁻¹) := by
    intro h s
    rw [Alg.mul_apply]
    have hchg : ∑ t : Γ n, h.toFun t * (pAlg n).toFun (t⁻¹ * s) =
        ∑ t : Γ n, h.toFun (s * t⁻¹) * (pAlg n).toFun t := by
      refine Fintype.sum_equiv
        { toFun := fun t => t⁻¹ * s
          invFun := fun t => s * t⁻¹
          left_inv := fun t => by simp
          right_inv := fun t => by simp } _ _ fun t => by simp
    rw [hchg, sum_Γ_eq, Finset.sum_eq_single (0 : ZMod (modPow n))]
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => by simp [pAlg_apply, mul_comm]
    · intro x _ hx; refine Finset.sum_eq_zero fun w _ => by simp [pAlg_apply, hx]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  rw [hstep2 (pAlg n * f) g]
  simp only [hstep1 f]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ v : (ZMod (modPow n))ˣ,
      ∑ w : (ZMod (modPow n))ˣ, f.toFun (⟨0, v⟩⁻¹ * (g * ⟨0, w⟩⁻¹)) =
      ∑ w' : (ZMod (modPow n))ˣ, f.toFun ⟨((v⁻¹ : (ZMod (modPow n))ˣ) : ZMod (modPow n)) * g.x, w'⟩ := by
    intro v
    refine Fintype.sum_equiv
      { toFun := fun w => v⁻¹ * (g.u * w⁻¹)
        invFun := fun w' => w'⁻¹ * (v⁻¹ * g.u)
        left_inv := fun w => by group
        right_inv := fun w' => by group } _ _ fun w => ?_
    congr 1
    apply Γ.ext
    · simp
    · simp
  simp only [hinner]
  let F : ZMod (modPow n) → ℂ := fun y => ∑ w' : (ZMod (modPow n))ˣ, f.toFun ⟨y, w'⟩
  have hsum_v : ∑ v : (ZMod (modPow n))ˣ, F (((v⁻¹ : (ZMod (modPow n))ˣ) : ZMod (modPow n)) * g.x) =
      ∑ v : (ZMod (modPow n))ˣ, F ((v : ZMod (modPow n)) * g.x) :=
    Fintype.sum_equiv (Equiv.inv _) _ _ fun _ => rfl
  change (2 : ℂ)⁻¹ ^ n * ((2 : ℂ)⁻¹ ^ n *
      ∑ v : (ZMod (modPow n))ˣ, F (((v⁻¹ : (ZMod (modPow n))ˣ) : ZMod (modPow n)) * g.x)) = _
  rw [hsum_v]
  have hmaps : ∀ v ∈ (Finset.univ : Finset (ZMod (modPow n))ˣ),
      (v : ZMod (modPow n)) * g.x ∈ orbX n k := fun v _ => by
    rw [mem_orbX, ord2_unit_mul]
  have hfib : ∑ v : (ZMod (modPow n))ˣ, F ((v : ZMod (modPow n)) * g.x) =
      ∑ y ∈ orbX n k,
        ((Finset.univ.filter (fun v : (ZMod (modPow n))ˣ => (v : ZMod (modPow n)) * g.x = y)).card : ℂ) *
          F y := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hcongr : ∀ v ∈ Finset.univ.filter (fun v : (ZMod (modPow n))ˣ =>
        (v : ZMod (modPow n)) * g.x = y), F ((v : ZMod (modPow n)) * g.x) = F y := fun v hv => by
      rw [(Finset.mem_filter.mp hv).2]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
  have hθ : θAlg n f k = ∑ y ∈ orbX n k, F y := by
    rw [θAlg_apply, Finset.sum_filter, sum_Γ_eq]
    simp only [orbX, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : ord2 n y = k
    · simp [hy, F]
    · simp [hy]
  have hcard_mul : ∀ y ∈ orbX n k,
      ((Finset.univ.filter (fun v : (ZMod (modPow n))ˣ => (v : ZMod (modPow n)) * g.x = y)).card : ℂ) *
        ((orbX n k).card : ℂ) = (2 : ℂ) ^ n := fun y hy => by
    have hnat := card_units_mul_eq hk rfl (mem_orbX.mp hy)
    exact_mod_cast hnat
  have horb_ne : ((orbX n k).card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (card_orbX_ne_zero hk)
  have hfib2 : ∑ v : (ZMod (modPow n))ˣ, F ((v : ZMod (modPow n)) * g.x) =
      (2 : ℂ) ^ n * ((orbX n k).card : ℂ)⁻¹ * θAlg n f k := by
    rw [hfib, hθ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    have h1 := hcard_mul y hy
    have h2 : ((Finset.univ.filter (fun v : (ZMod (modPow n))ˣ =>
        (v : ZMod (modPow n)) * g.x = y)).card : ℂ) = (2 : ℂ) ^ n * ((orbX n k).card : ℂ)⁻¹ := by
      rw [← h1, mul_inv_cancel_right₀ horb_ne]
    rw [h2]
  rw [hfib2]
  have h2pow : (2 : ℂ)⁻¹ ^ n * (2 : ℂ) ^ n = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
  have hcast : (((orbX n k).card * 2 ^ n : ℕ) : ℂ)⁻¹ = ((orbX n k).card : ℂ)⁻¹ * (2 : ℂ)⁻¹ ^ n := by
    push_cast
    rw [mul_inv, inv_pow]
  rw [hcast]
  linear_combination (2 : ℂ)⁻¹ ^ n * ((orbX n k).card : ℂ)⁻¹ * θAlg n f k * h2pow

lemma θAlg_pAlg_mul_pAlg (n : ℕ) (f : Alg n) : θAlg n (pAlg n * f * pAlg n) = θAlg n f := by
  rw [pAlg_mul_f_mul_pAlg]
  have hsum : ∀ (S : Finset ℕ) (F : ℕ → Alg n), θAlg n (∑ k ∈ S, F k) = ∑ k ∈ S, θAlg n (F k) := by
    intro S F
    induction S using Finset.cons_induction with
    | empty => simp [θAlg_zero]
    | cons a S ha ih => rw [Finset.sum_cons, Finset.sum_cons, θAlg_add, ih]
  rw [hsum]
  have hcongr : ∑ k ∈ Finset.range (n + 2), θAlg n (θAlg n f k • eAlg n k) =
      ∑ k ∈ Finset.range (n + 2), θAlg n f k • eb k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [θAlg_smul, θAlg_eAlg (by have := Finset.mem_range.mp hk; omega)]
  rw [hcongr, ← θAlg_eq_sum_eb]

lemma card_orbX_add_eq {n i j k : ℕ} (hi : i ≤ n + 1) (hj : j ≤ n + 1) :
    (((orbX n i ×ˢ orbX n j).filter (fun p => ord2 n (p.1 + p.2) = k)).card : ℝ) =
      coeff i j k * ((orbX n i).card : ℝ) * ((orbX n j).card : ℝ) := by
  by_cases hlt : i < j
  · have hfilt : (orbX n i ×ˢ orbX n j).filter (fun p => ord2 n (p.1 + p.2) = k) =
        if k = j then orbX n i ×ˢ orbX n j else ∅ := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_product, mem_orbX]
      split_ifs with hkj
      · subst hkj
        simp only [Finset.mem_product, mem_orbX, and_iff_left_iff_imp]
        rintro ⟨hp1, hp2⟩
        rw [ord2_add_of_lt (by omega), hp2]
      · simp only [Finset.notMem_empty, iff_false, not_and]
        rintro ⟨hp1, hp2⟩ h
        have := ord2_add_of_lt (x := p.1) (y := p.2) (by omega)
        omega
    rw [hfilt]
    by_cases hkj : k = j
    · subst hkj
      rw [if_pos rfl, Finset.card_product, Nat.cast_mul]
      simp [coeff, show i ≠ k by omega, max_eq_right hlt.le]
    · rw [if_neg hkj, Finset.card_empty, Nat.cast_zero]
      simp [coeff, show i ≠ j by omega, max_eq_right hlt.le, hkj]
  · by_cases hgt : j < i
    · have hfilt : (orbX n i ×ˢ orbX n j).filter (fun p => ord2 n (p.1 + p.2) = k) =
          if k = i then orbX n i ×ˢ orbX n j else ∅ := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_product, mem_orbX]
        split_ifs with hki
        · subst hki
          simp only [Finset.mem_product, mem_orbX, and_iff_left_iff_imp]
          rintro ⟨hp1, hp2⟩
          rw [add_comm, ord2_add_of_lt (by omega), hp1]
        · simp only [Finset.notMem_empty, iff_false, not_and]
          rintro ⟨hp1, hp2⟩ h
          have := ord2_add_of_lt (x := p.2) (y := p.1) (by omega)
          rw [add_comm] at this
          omega
      rw [hfilt]
      by_cases hki : k = i
      · subst hki
        rw [if_pos rfl, Finset.card_product, Nat.cast_mul]
        simp [coeff, show k ≠ j by omega, max_eq_left hgt.le]
      · rw [if_neg hki, Finset.card_empty, Nat.cast_zero]
        simp [coeff, show i ≠ j by omega, max_eq_left hgt.le, hki]
    · have hij : i = j := by omega
      subst hij
      by_cases hi0 : i = 0
      · subst hi0
        have hfilt : (orbX n 0 ×ˢ orbX n 0).filter (fun p => ord2 n (p.1 + p.2) = k) =
            if k = 0 then orbX n 0 ×ˢ orbX n 0 else ∅ := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_product, mem_orbX]
          split_ifs with hk0
          · subst hk0
            simp only [Finset.mem_product, mem_orbX, and_iff_left_iff_imp]
            rintro ⟨hp1, hp2⟩
            rw [(ord2_eq_zero_iff p.1).mp hp1, (ord2_eq_zero_iff p.2).mp hp2, add_zero]
            exact (ord2_eq_zero_iff 0).mpr rfl
          · simp only [Finset.notMem_empty, iff_false, not_and]
            rintro ⟨hp1, hp2⟩ h
            rw [(ord2_eq_zero_iff p.1).mp hp1, (ord2_eq_zero_iff p.2).mp hp2, add_zero,
              (ord2_eq_zero_iff 0).mpr rfl] at h
            exact hk0 h.symm
        rw [hfilt]
        by_cases hk0 : k = 0
        · subst hk0; simp [coeff, card_orbX_zero]
        · simp [coeff, hk0]
      · have hi1 : 1 ≤ i := by omega
        have hsum_card : ((orbX n i ×ˢ orbX n i).filter (fun p => ord2 n (p.1 + p.2) = k)).card =
            ∑ x ∈ orbX n i, ((orbX n i).filter (fun y => ord2 n (x + y) = k)).card := by
          simp only [Finset.card_filter, Finset.sum_product]
        have hinner : ∀ x ∈ orbX n i,
            ((orbX n i).filter (fun y => ord2 n (x + y) = k)).card =
            if k < i then (orbX n k).card else 0 := by
          intro x hx
          have hox : ord2 n x = i := mem_orbX.mp hx
          by_cases hki : k < i
          · rw [if_pos hki]
            refine Finset.card_bij (fun y _ => x + y) ?_ ?_ ?_
            · intro y hy
              rw [mem_orbX]; exact (Finset.mem_filter.mp hy).2
            · intro y1 _ y2 _ h; exact add_left_cancel h
            · intro z hz
              have hoz : ord2 n z = k := mem_orbX.mp hz
              refine ⟨z - x, ?_, by ring⟩
              rw [Finset.mem_filter, mem_orbX]
              refine ⟨?_, by rw [show x + (z - x) = z by ring]; exact hoz⟩
              rw [sub_eq_add_neg, ord2_add_of_lt (by rw [ord2_neg, hox, hoz]; omega), ord2_neg, hox]
          · rw [if_neg hki, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro y hy hord
            have hoy : ord2 n y = i := mem_orbX.mp hy
            have hlt' := ord2_add_lt_of_eq (x := x) (y := y) (by omega) (by omega)
            omega
        rw [hsum_card, Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, Nat.cast_mul]
        rw [card_orbX_pos hi1 hi]
        by_cases hki : k < i
        · rw [if_pos hki]
          by_cases hk0 : k = 0
          · subst hk0
            rw [card_orbX_zero, coeff, if_neg (not_not.mpr rfl), if_neg hi0, if_pos rfl]
            push_cast
            have hinv : (2 : ℝ)⁻¹ ^ (i - 1) * (2 : ℝ) ^ (i - 1) = 1 := by
              rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
            linear_combination -(2 : ℝ) ^ (i - 1) * hinv
          · rw [card_orbX_pos (by omega) (by omega)]
            rw [coeff, if_neg (not_not.mpr rfl), if_neg hi0, if_neg hk0, if_pos hki]
            push_cast
            have hpow : (2 : ℝ)⁻¹ ^ (i - k) * (2 : ℝ) ^ (i - 1) = (2 : ℝ) ^ (k - 1) := by
              have hsplit : (2 : ℝ) ^ (i - 1) = (2 : ℝ) ^ (i - k) * (2 : ℝ) ^ (k - 1) := by
                rw [← pow_add]; congr 1; omega
              rw [hsplit, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow, one_mul]
            linear_combination -(2 : ℝ) ^ (i - 1) * hpow
        · rw [if_neg hki, Nat.cast_zero, mul_zero]
          have hcz : coeff i i k = 0 := by
            simp [coeff, hi0, show ¬ k < i from hki, show k ≠ 0 by omega]
          rw [hcz, zero_mul, zero_mul]

lemma θAlg_eAlg_mul_eAlg {n i j : ℕ} (hi : i ≤ n + 1) (hj : j ≤ n + 1) :
    θAlg n (eAlg n i * eAlg n j) = mulL1 (eb i) (eb j) := by
  ext k
  rw [θAlg_apply, mulL1_def, tensor2_eb, πL_eb2_apply]
  have h1 : ∑ g ∈ Finset.univ.filter (fun g : Γ n => ord2 n g.x = k), (eAlg n i * eAlg n j).toFun g =
      ∑ s : Γ n, ∑ t : Γ n,
        if ord2 n (s * t).x = k then (eAlg n i).toFun s * (eAlg n j).toFun t else 0 := by
    rw [Finset.sum_filter]
    simp only [Alg.mul_apply]
    have hsplit : ∀ g : Γ n,
        (if ord2 n g.x = k then ∑ s : Γ n, (eAlg n i).toFun s * (eAlg n j).toFun (s⁻¹ * g) else 0) =
        ∑ s : Γ n, if ord2 n g.x = k then (eAlg n i).toFun s * (eAlg n j).toFun (s⁻¹ * g) else 0 := by
      intro g; split_ifs <;> simp
    simp only [hsplit]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    refine Fintype.sum_equiv (Equiv.mulLeft s⁻¹) _ _ fun g => ?_
    simp
  rw [h1]
  let ci : ℂ := (((orbX n i).card * 2 ^ n : ℕ) : ℂ)⁻¹
  let cj : ℂ := (((orbX n j).card * 2 ^ n : ℕ) : ℂ)⁻¹
  have h2 : (∑ s : Γ n, ∑ t : Γ n,
        if ord2 n (s * t).x = k then (eAlg n i).toFun s * (eAlg n j).toFun t else 0) =
      ci * cj * ∑ s : Γ n, ∑ t : Γ n,
        if ord2 n s.x = i ∧ ord2 n t.x = j ∧ ord2 n (s * t).x = k then (1 : ℂ) else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [eAlg_apply]
    by_cases hs : ord2 n s.x = i <;> by_cases ht : ord2 n t.x = j <;>
      by_cases hst : ord2 n (s * t).x = k <;> simp [hs, ht, ci, cj]
  rw [h2]
  have h3 : (∑ s : Γ n, ∑ t : Γ n,
        if ord2 n s.x = i ∧ ord2 n t.x = j ∧ ord2 n (s * t).x = k then (1 : ℂ) else 0) =
      (2 : ℂ) ^ n * (2 : ℂ) ^ n *
        (((orbX n i ×ˢ orbX n j).filter (fun p => ord2 n (p.1 + p.2) = k)).card : ℂ) := by
    have hprod : (∑ s : Γ n, ∑ t : Γ n,
          if ord2 n s.x = i ∧ ord2 n t.x = j ∧ ord2 n (s * t).x = k then (1 : ℂ) else 0) =
        ∑ x : ZMod (modPow n), ∑ u : (ZMod (modPow n))ˣ,
          ∑ y : ZMod (modPow n), ∑ _w : (ZMod (modPow n))ˣ,
            if ord2 n x = i ∧ ord2 n y = j ∧ ord2 n (x + (u : ZMod (modPow n)) * y) = k then (1 : ℂ) else 0 := by
      rw [sum_Γ_eq]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ => ?_
      rw [sum_Γ_eq]
      rfl
    rw [hprod]
    have hinner_w : ∀ (x y : ZMod (modPow n)) (u : (ZMod (modPow n))ˣ),
        (∑ _w : (ZMod (modPow n))ˣ,
          if ord2 n x = i ∧ ord2 n y = j ∧ ord2 n (x + (u : ZMod (modPow n)) * y) = k then (1 : ℂ) else 0) =
        (2 : ℂ) ^ n * (if ord2 n x = i ∧ ord2 n y = j ∧ ord2 n (x + (u : ZMod (modPow n)) * y) = k then 1 else 0) := by
      intro x y u
      rw [Finset.sum_const, Finset.card_univ, card_units_modPow, nsmul_eq_mul]
      push_cast; rfl
    simp only [hinner_w, ← Finset.mul_sum]
    have hinner_y : ∀ (x : ZMod (modPow n)) (u : (ZMod (modPow n))ˣ),
        (∑ y : ZMod (modPow n),
          if ord2 n x = i ∧ ord2 n y = j ∧ ord2 n (x + (u : ZMod (modPow n)) * y) = k then (1 : ℂ) else 0) =
        ∑ y' : ZMod (modPow n),
          if ord2 n x = i ∧ ord2 n y' = j ∧ ord2 n (x + y') = k then (1 : ℂ) else 0 := by
      intro x u
      refine Fintype.sum_equiv
        { toFun := fun y => (u : ZMod (modPow n)) * y
          invFun := fun y' => ((u⁻¹ : (ZMod (modPow n))ˣ) : ZMod (modPow n)) * y'
          left_inv := fun y => by
            dsimp only
            rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
          right_inv := fun y' => by
            dsimp only
            rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul] }
        _ _ fun y => ?_
      simp [ord2_unit_mul]
    simp only [hinner_y]
    have hinner_u : ∀ x : ZMod (modPow n),
        (∑ _u : (ZMod (modPow n))ˣ,
          ∑ y' : ZMod (modPow n), if ord2 n x = i ∧ ord2 n y' = j ∧ ord2 n (x + y') = k then (1 : ℂ) else 0) =
        (2 : ℂ) ^ n *
          ∑ y' : ZMod (modPow n), if ord2 n x = i ∧ ord2 n y' = j ∧ ord2 n (x + y') = k then (1 : ℂ) else 0 := by
      intro x
      rw [Finset.sum_const, Finset.card_univ, card_units_modPow, nsmul_eq_mul]
      push_cast; rfl
    simp only [hinner_u, ← Finset.mul_sum, ← mul_assoc]
    congr 1
    rw [← Fintype.sum_prod_type']
    have hcard : (∑ p : ZMod (modPow n) × ZMod (modPow n),
          if ord2 n p.1 = i ∧ ord2 n p.2 = j ∧ ord2 n (p.1 + p.2) = k then (1 : ℂ) else 0) =
        (((orbX n i ×ˢ orbX n j).filter (fun p => ord2 n (p.1 + p.2) = k)).card : ℂ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, mem_orbX, and_assoc]
    exact hcard
  rw [h3]
  have hcount : (((orbX n i ×ˢ orbX n j).filter (fun p => ord2 n (p.1 + p.2) = k)).card : ℂ) =
      (coeff i j k : ℂ) * ((orbX n i).card : ℂ) * ((orbX n j).card : ℂ) := by
    exact_mod_cast card_orbX_add_eq hi hj
  rw [hcount]
  have hne_i : ((orbX n i).card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (card_orbX_ne_zero hi)
  have hne_j : ((orbX n j).card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (card_orbX_ne_zero hj)
  have hne_2 : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hci : ci * (((orbX n i).card : ℂ) * (2 : ℂ) ^ n) = 1 := by
    dsimp only [ci]; push_cast
    exact inv_mul_cancel₀ (mul_ne_zero hne_i hne_2)
  have hcj : cj * (((orbX n j).card : ℂ) * (2 : ℂ) ^ n) = 1 := by
    dsimp only [cj]; push_cast
    exact inv_mul_cancel₀ (mul_ne_zero hne_j hne_2)
  have hprod_id : (ci * (((orbX n i).card : ℂ) * (2 : ℂ) ^ n)) *
      (cj * (((orbX n j).card : ℂ) * (2 : ℂ) ^ n)) = 1 := by
    rw [hci, hcj, mul_one]
  linear_combination (coeff i j k : ℂ) * hprod_id

lemma θAlg_corner_mul (n : ℕ) (f h : Alg n) :
    θAlg n ((pAlg n * f * pAlg n) * (pAlg n * h * pAlg n)) = mulL1 (θAlg n f) (θAlg n h) := by
  have hθ_sum : ∀ (S : Finset ℕ) (F : ℕ → Alg n),
      θAlg n (∑ k ∈ S, F k) = ∑ k ∈ S, θAlg n (F k) := by
    intro S F
    induction S using Finset.cons_induction with
    | empty => simp [θAlg_zero]
    | cons a S ha ih => rw [Finset.sum_cons, Finset.sum_cons, θAlg_add, ih]
  rw [pAlg_mul_f_mul_pAlg n f, pAlg_mul_f_mul_pAlg n h]
  rw [Finset.sum_mul, hθ_sum]
  conv_rhs =>
    rw [θAlg_eq_sum_eb n f, map_sum, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mul_sum, hθ_sum]
  conv_rhs =>
    rw [θAlg_eq_sum_eb n h, map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [smul_mul_assoc, mul_smul_comm, θAlg_smul, θAlg_smul,
    θAlg_eAlg_mul_eAlg (by have := Finset.mem_range.mp hi; omega)
      (by have := Finset.mem_range.mp hj; omega)]
  simp [map_smul, smul_smul, mul_comm]

lemma θA_corner_mul (a b : A) :
    θA ((pA * a * pA) * (pA * b * pA)) = mulL1 (θA (pA * a * pA)) (θA (pA * b * pA)) := by
  have hcont_b1 : ∀ x : A, Continuous (fun y : A => θA ((pA * x * pA) * (pA * y * pA))) := fun x =>
    θA.continuous.comp ((continuous_const.mul ((continuous_const.mul continuous_id).mul continuous_const)))
  have hcont_b2 : ∀ x : A, Continuous (fun y : A => mulL1 (θA (pA * x * pA)) (θA (pA * y * pA))) := fun x =>
    (mulL1 (θA (pA * x * pA))).continuous.comp
      (θA.continuous.comp ((continuous_const.mul continuous_id).mul continuous_const))
  refine denseRange_toA.induction_on b (isClosed_eq (hcont_b1 a) (hcont_b2 a)) fun y => ?_
  have hcont_a1 : Continuous (fun x : A => θA ((pA * x * pA) * (pA * toA y * pA))) :=
    θA.continuous.comp (((continuous_const.mul continuous_id).mul continuous_const).mul continuous_const)
  have hcont_a2 : Continuous (fun x : A => mulL1 (θA (pA * x * pA)) (θA (pA * toA y * pA))) :=
    (ContinuousLinearMap.flip mulL1 (θA (pA * toA y * pA))).continuous.comp
      (θA.continuous.comp ((continuous_const.mul continuous_id).mul continuous_const))
  refine denseRange_toA.induction_on a (isClosed_eq hcont_a1 hcont_a2) fun x => ?_
  rcases PreA.exists_common2 x y with ⟨n, f, h, rfl, rfl⟩
  change θA ((pA * ι n f * pA) * (pA * ι n h * pA)) =
    mulL1 (θA (pA * ι n f * pA)) (θA (pA * ι n h * pA))
  rw [← ι_pAlg n, ← ι_mul, ← ι_mul, ← ι_mul, ← ι_mul, ← ι_mul,
    θA_ι, θA_ι, θA_ι, θAlg_corner_mul, θAlg_pAlg_mul_pAlg, θAlg_pAlg_mul_pAlg]

/-- Restriction of `θA` to the corner Banach algebra `B = cornerSubalgebra A pA`. -/
def θB : cornerSubalgebra A pA →L[ℂ] L1 :=
  LinearMap.mkContinuous
    { toFun := fun a => θA a.1
      map_add' := fun a b => θA.map_add a.1 b.1
      map_smul' := fun c a => θA.map_smul c a.1 }
    ‖θA‖ fun a => ContinuousLinearMap.le_opNorm θA a.1

lemma θB_mul (a b : cornerSubalgebra A pA) : θB (a * b) = mulL1 (θB a) (θB b) := by
  change θA (a.1 * b.1) = mulL1 (θA a.1) (θA b.1)
  have ha : pA * a.1 * pA = a.1 := by rw [a.2.1, a.2.2]
  have hb : pA * b.1 * pA = b.1 := by rw [b.2.1, b.2.2]
  have h := θA_corner_mul a.1 b.1
  rwa [ha, hb] at h

/-- Preimages `eB k ∈ cornerSubalgebra A pA` of the basis elements `eb k ∈ L1`. -/
def eB (k : ℕ) : cornerSubalgebra A pA :=
  ⟨ι k (eAlg k k), by
    refine ⟨?_, ?_⟩
    · rw [← ι_pAlg k, ← ι_mul, pAlg_mul_eAlg]
    · rw [← ι_pAlg k, ← ι_mul, eAlg_mul_pAlg]⟩

lemma θB_eB (k : ℕ) : θB (eB k) = eb k := by
  change θA (ι k (eAlg k k)) = eb k
  rw [θA_ι, θAlg_eAlg (Nat.le_succ k)]

/-- Preimages `pIdemB j ∈ cornerSubalgebra A pA` of the minimal idempotents `pIdem j ∈ L1`. -/
def pIdemB (j : ℕ) : cornerSubalgebra A pA :=
  ((2 : ℝ)⁻¹ ^ j : ℂ) • eB 0 +
    (∑ r ∈ Finset.Ico 1 j, ((2 : ℝ)⁻¹ ^ (j + 1 - r) : ℂ) • eB r) -
    ((2 : ℝ)⁻¹ : ℂ) • eB j

lemma θB_pIdemB (j : ℕ) : θB (pIdemB j) = pIdem j := by
  unfold pIdemB pIdem
  simp [map_sub, map_add, map_smul, map_sum, θB_eB]

/-- Pullback of the `L1`-bimodule `X_L1` to `cornerSubalgebra A pA` along `θB`. -/
def M_B : BanachBimodule (cornerSubalgebra A pA) X_L1 where
  lmul := lmulX.comp θB
  rmul := rmulX.comp θB
  lmul_mul a b x := by simp [θB_mul, lmulX_mul]
  rmul_mul a b x := by simp [θB_mul, rmulX_mul]
  lmul_rmul a b x := by simp [lmulX_rmulX]

/-- Pullback of the non-inner derivation `D_L1` to `cornerSubalgebra A pA` along `θB`. -/
def D_B : cornerSubalgebra A pA →L[ℂ] StrongDual ℂ X_L1 :=
  D_L1.comp θB

lemma D_B_deriv (a b : cornerSubalgebra A pA) :
    D_B (a * b) = M_B.dualLmul a (D_B b) + M_B.dualRmul b (D_B a) := by
  change D_L1 (θB (a * b)) = (D_L1 (θB b)).comp (rmulX (θB a)) + (D_L1 (θB a)).comp (lmulX (θB b))
  rw [θB_mul]
  exact D_L1_deriv (θB a) (θB b)

end

end OMA.Disproof_mo_514404

/-- Disproof of mo-514404: `A` is an amenable complex Banach algebra and `pA ∈ A` is an idempotent
whose corner subalgebra `pA · A · pA` is not amenable. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_514404.main) := by
  intro hmain
  have hB := hmain OMA.Disproof_mo_514404.A OMA.Disproof_mo_514404.pA
    OMA.Disproof_mo_514404.pA_mul_pA OMA.Disproof_mo_514404.amenable_A
  obtain ⟨Φ, hΦ⟩ := hB OMA.Disproof_mo_514404.X_L1 OMA.Disproof_mo_514404.M_B
    OMA.Disproof_mo_514404.D_B OMA.Disproof_mo_514404.D_B_deriv
  apply OMA.Disproof_mo_514404.no_inner_L1
  refine ⟨Φ, fun j _ => ?_⟩
  have hj := hΦ (OMA.Disproof_mo_514404.pIdemB j)
  simpa [OMA.Disproof_mo_514404.D_B, OMA.Disproof_mo_514404.M_B,
    OMA.S_mo_514404.BanachBimodule.dualLmul, OMA.S_mo_514404.BanachBimodule.dualRmul,
    OMA.Disproof_mo_514404.θB_pIdemB] using hj

