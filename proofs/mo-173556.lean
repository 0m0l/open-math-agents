import OMAStatements.S_mo_173556
import Mathlib.Tactic.Ring

open OMA.S_mo_173556

namespace WeilProof

variable {E : Type} [Field E] (σ : FieldInvolution E)

lemma cneg (x : E) : σ.conj (-x) = -σ.conj x := by
  have h := σ.map_add 0 0
  rw [add_zero] at h
  have hz : σ.conj 0 = 0 := add_left_cancel (h.symm.trans (add_zero _).symm)
  apply eq_neg_of_add_eq_zero_left
  rw [← σ.map_add, neg_add_cancel, hz]

abbrev NZ (K : Type) [Field K] := { x : K // x ≠ 0 }

def prodNZ (x y : NZ E) : NZ E := ⟨x.val * y.val, mul_ne_zero x.property y.property⟩

lemma cprod (x y : NZ E) :
    conjUnit σ (prodNZ x y) = prodNZ (conjUnit σ x) (conjUnit σ y) :=
  Subtype.ext (σ.map_mul _ _)

lemma cc (x : NZ E) : conjUnit σ (conjUnit σ x) = x :=
  Subtype.ext (σ.invol _)

lemma cone : conjUnit σ ⟨1, one_ne_zero⟩ = ⟨1, one_ne_zero⟩ :=
  Subtype.ext σ.map_one

def mone (K : Type) [Field K] : NZ K := ⟨-1, neg_ne_zero.mpr one_ne_zero⟩

lemma cmone : conjUnit σ (mone E) = mone E := by
  apply Subtype.ext
  change σ.conj (-1) = -1
  rw [cneg, σ.map_one]

lemma assocW (g h k : WeilR E) :
    weilMul σ (weilMul σ g h) k = weilMul σ g (weilMul σ h k) := by
  rcases g with ⟨_|_, x⟩ <;> rcases h with ⟨_|_, y⟩ <;> rcases k with ⟨_|_, z⟩ <;>
    refine Prod.ext rfl ?_ <;> apply Subtype.ext <;>
    simp [weilMul, σ.map_mul, σ.invol, cneg, mul_assoc]

variable {F : Type} [Field F] (χ : MultChar E F)

lemma charProd (x y : NZ E) : χ.toFun (prodNZ x y) = χ.toFun x * χ.toFun y :=
  χ.map_mul _ _

lemma mulW (g h : WeilR E) : indWeilParam σ χ (weilMul σ g h) =
    mat2Mul (indWeilParam σ χ g) (indWeilParam σ χ h) := by
  rcases g with ⟨_|_, x⟩ <;> rcases h with ⟨_|_, y⟩
  · change indWeilParam σ χ (false, prodNZ x y) = _
    simp [indWeilParam, mat2Mul, cprod, charProd]
  · change indWeilParam σ χ (true, prodNZ (conjUnit σ x) y) = _
    simp [indWeilParam, mat2Mul, cprod, cc, charProd, mul_left_comm]
  · change indWeilParam σ χ (true, prodNZ x y) = _
    simp [indWeilParam, mat2Mul, cprod, charProd, mul_assoc]
  · have hn : weilMul σ (true, x) (true, y) =
        (false, prodNZ (mone E) (prodNZ (conjUnit σ x) y)) := by
      refine Prod.ext rfl ?_
      apply Subtype.ext
      simp [weilMul, prodNZ, mone, conjUnit]
    rw [hn]
    simp [indWeilParam, mat2Mul, cprod, cc, cmone, charProd, mul_assoc, mul_left_comm]
    simp [mone, mul_left_comm]

def A (n : ℕ) := gaussPow (3, 1) n
def B (n : ℕ) := gaussPow (3, -1) n

lemma apart (n : ℕ) : A (n+1) ≠ B (n+1) := by
  have ha (k : ℕ) : ((A k).1 - 2 * (A k).2) % 5 = 1 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change ((gaussMul (3, 1) (A k)).1 - 2 * (gaussMul (3, 1) (A k)).2) % 5 = 1
      simp only [gaussMul]
      omega
  intro h
  have t := ha (n+1)
  rw [h] at t
  change ((gaussMul (3, -1) (B n)).1 - 2 * (gaussMul (3, -1) (B n)).2) % 5 = 1 at t
  simp only [gaussMul] at t
  omega

lemma step (p q : ℕ) : gaussMul (A (p+1)) (B (q+1)) =
    (10 * (gaussMul (A p) (B q)).1, 10 * (gaussMul (A p) (B q)).2) := by
  change gaussMul (gaussMul (3, 1) (A p)) (gaussMul (3, -1) (B q)) = _
  apply Prod.ext <;> simp only [gaussMul] <;> ring

lemma sep (p q : ℕ) (h : gaussMul (A p) (B q) = gaussMul (A q) (B p)) : p = q := by
  have base (n : ℕ) : gaussMul (A (n+1)) (B 0) ≠ gaussMul (A 0) (B (n+1)) := by
    change gaussMul (A (n+1)) (1, 0) ≠ gaussMul (1, 0) (B (n+1))
    simpa [gaussMul] using apart n
  induction p generalizing q with
  | zero =>
    cases q with
    | zero => rfl
    | succ q => exact (base q h.symm).elim
  | succ p ih =>
    cases q with
    | zero => exact (base p h).elim
    | succ q =>
      rw [step, step] at h
      apply congrArg Nat.succ
      apply ih
      apply Prod.ext
      · exact mul_left_cancel₀ (by decide : (10 : ℤ) ≠ 0) (congrArg Prod.fst h)
      · exact mul_left_cancel₀ (by decide : (10 : ℤ) ≠ 0) (congrArg Prod.snd h)

end WeilProof

open WeilProof

theorem OMA.solution : type_of% @OMA.S_mo_173556.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro E F _ _ σ χ
    refine ⟨assocW σ, ?_, mulW σ χ⟩
    simp [indWeilParam, cone, χ.map_one]
  · intro E F _ _ σ χ
    constructor
    · rintro ⟨z, hz⟩ ⟨x, y⟩ hv line
      have d := line (false, z)
      have j := line (true, ⟨1, one_ne_zero⟩)
      simp [indWeilParam, mat2Apply, cone, χ.map_one] at d j
      have h : x * y * χ.toFun z = x * y * χ.toFun (conjUnit σ z) := by
        calc
          _ = y * (χ.toFun z * x) := by ring
          _ = x * (χ.toFun (conjUnit σ z) * y) := d.symm
          _ = _ := by ring
      have xy := (mul_eq_mul_left_iff.mp h).resolve_left hz
      rcases mul_eq_zero.mp xy with hx | hy
      · subst x
        simp [χ.ne_zero] at j
        exact hv (by simp [j])
      · subst y
        simp at j
        exact hv (by simp [j])
    · rintro same ⟨s, hs⟩ irr
      apply irr (s, 1) (by simp)
      rintro ⟨_|_, z⟩
      · simp [indWeilParam, mat2Apply, ← same, mul_comm]
      · simp [indWeilParam, mat2Apply, ← same, ← hs]
        <;> ring
  · intro E F _ _ σ χ
    refine ⟨?_, ?_, ?_⟩
    · intro z
      simp [indWeilParam, mat2Apply]
    · intro z
      simp [indWeilParam, mat2Mul, cone, cc, χ.map_one, mul_comm]
    · rintro ⟨_|_, z⟩ <;> simp [indWeilParam, mat2Mul, mat2Scale, weilSgn]
  · intro p q
    constructor
    · intro h
      exact sep p q (h (3, 1) (by decide))
    · rintro rfl z _
      rfl
