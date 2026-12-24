import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H2_R2
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Setoid.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Abel
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Higman-type Lower Bound for Groups of Order 2^m

Proves `OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H2_R2.H3`:
eventually `2 ^ (2 * m ^ 3) ≤ Erdos1160.g (2 ^ m) ^ 27 * 2 ^ (13 * m ^ 2)`.

Adapted directly from the class-two central extension counting proof already formalized in
`proofs/Erdos1160.erdos_1160.variants.sum.R1.H2.R1.H1.lean` (counting bilinear extensions
over `ZMod 2` with fixed diagonal squares). The parameters are coded by their isomorphism class
together with the images of the generators in the Frattini quotient of a representative of the
class; the final estimate takes `s = ⌈m/3⌉` and `d = m - s` and closes with `nlinarith`.
-/


namespace Erdos1160Growth

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W]

structure BilinearExtension (B : V →+ V →+ W) where
  base : V
  fiber : W

namespace BilinearExtension

variable {B : V →+ V →+ W}

theorem ext : ∀ {x y : BilinearExtension B}, x.base = y.base → x.fiber = y.fiber → x = y
  | ⟨_, _⟩, ⟨_, _⟩, rfl, rfl => rfl

instance : Mul (BilinearExtension B) :=
  ⟨fun x y => ⟨x.base + y.base, x.fiber + y.fiber + B x.base y.base⟩⟩

instance : One (BilinearExtension B) := ⟨⟨0, 0⟩⟩

instance : Inv (BilinearExtension B) :=
  ⟨fun x => ⟨-x.base, -x.fiber + B x.base x.base⟩⟩

@[simp] theorem mul_base (x y : BilinearExtension B) :
    (x * y).base = x.base + y.base := rfl
@[simp] theorem mul_fiber (x y : BilinearExtension B) :
    (x * y).fiber = x.fiber + y.fiber + B x.base y.base := rfl
@[simp] theorem inv_base (x : BilinearExtension B) : (x⁻¹).base = -x.base := rfl
@[simp] theorem inv_fiber (x : BilinearExtension B) :
    (x⁻¹).fiber = -x.fiber + B x.base x.base := rfl
@[simp] theorem one_base : (1 : BilinearExtension B).base = 0 := rfl
@[simp] theorem one_fiber : (1 : BilinearExtension B).fiber = 0 := rfl

instance : Group (BilinearExtension B) :=
  .ofLeftAxioms (fun _ _ _ => by apply ext <;> simp <;> abel) (fun _ => by apply ext <;> simp)
    fun _ => by apply ext <;> simp

def coordinateEquiv (B : V →+ V →+ W) : BilinearExtension B ≃ V × W :=
  ⟨fun x => (x.1, x.2), fun x => ⟨x.1, x.2⟩, fun _ => rfl, fun _ => rfl⟩

open scoped commutatorElement

theorem commutator_formula (x y : BilinearExtension B) :
    ⁅x, y⁆ = ⟨0, B x.base y.base - B y.base x.base⟩ := by
  rw [commutatorElement_def]
  apply BilinearExtension.ext <;> simp
  abel

end BilinearExtension

end Erdos1160Growth

namespace Erdos1160Growth.SharpFamily

open scoped commutatorElement

abbrev V (d : ℕ) := Fin d → ZMod 2
abbrev Slot (d s : ℕ) := (Σ i : Fin d, Fin i.val) ⊕ Fin (d - s)
abbrev Param (d s : ℕ) := Slot d s → V s

variable {d s : ℕ}

def basis {k : ℕ} (i : Fin k) : V k := Pi.single i 1

def entry (t : Param d s) (i j : Fin d) : V s :=
  if h : j < i then t (.inl ⟨i, j, h⟩)
  else if i = j then
    if hl : i.val < s then basis ⟨i, hl⟩
    else t (.inr ⟨i - s, by omega⟩)
  else 0

theorem entry_upper {t : Param d s} {i j : Fin d} (h : i < j) : entry t i j = 0 := by
  simp [entry, lt_asymm h, h.ne]

theorem entry_injective {t u : Param d s} (h : ∀ i j, entry t i j = entry u i j) : t = u := by
  funext k
  rcases k with ⟨i, j⟩ | k
  · simpa [entry, Fin.lt_def, j.2] using h i ⟨j, j.2.trans i.2⟩
  · simpa [entry] using h ⟨s + k, by omega⟩ ⟨s + k, by omega⟩

def form (t : Param d s) : V d →+ V d →+ V s :=
  .mk' (fun a => .mk' (fun b k => ∑ i, ∑ j, a i * b j * entry t i j k) fun b c => by
    ext; simp [mul_add, add_mul, Finset.sum_add_distrib]) fun a b => by
    ext; simp [add_mul, Finset.sum_add_distrib]

abbrev G (t : Param d s) := BilinearExtension (form t)

def gen (t : Param d s) (i : Fin d) : G t := ⟨basis i, 0⟩
def Z (t : Param d s) (z : V s) : G t := ⟨0, z⟩

lemma eval_basis (t : Param d s) (i j : Fin d) :
    form t (basis i) (basis j) = entry t i j := by
  funext k
  change (∑ a, ∑ b, basis i a * basis j b * entry t a b k) = _
  simp [basis, Pi.single_apply, ite_mul, mul_ite, Finset.sum_ite_eq']

theorem double_zero {k : ℕ} (v : V k) : v + v = 0 := by
  funext j
  exact (show ∀ x : ZMod 2, x + x = 0 by decide) (v j)

theorem gen_sq (t : Param d s) (i : Fin d) : gen t i * gen t i = Z t (entry t i i) := by
  apply BilinearExtension.ext
  · exact double_zero (basis i)
  · change 0 + 0 + form t (basis i) (basis i) = entry t i i
    rw [zero_add, zero_add, eval_basis]

theorem gen_comm (t : Param d s) (i j : Fin d) (h : j < i) :
    ⁅gen t i, gen t j⁆ = Z t (entry t i j) := by
  rw [BilinearExtension.commutator_formula]
  apply BilinearExtension.ext
  · rfl
  · change form t (basis i) (basis j) - form t (basis j) (basis i) = _
    rw [eval_basis, eval_basis, entry_upper h, sub_zero]
    rfl

theorem Z_add (t : Param d s) (u v : V s) : Z t (u + v) = Z t u * Z t v := by
  apply BilinearExtension.ext <;> simp [Z]

theorem map_Z_agree {R : Type*} [Group R] {t u : Param d s}
    (e : G t →* R) (f : G u →* R)
    (h : ∀ i : Fin s, e (Z t (basis i)) = f (Z u (basis i))) (w : V s) :
    e (Z t w) = f (Z u w) := by
  have hz : e (Z t 0) = f (Z u 0) := e.map_one.trans f.map_one.symm
  induction w using Pi.single_induction with
  | zero => exact hz
  | add a b ha hb => rw [Z_add, Z_add, map_mul, map_mul, ha, hb]
  | single i x =>
    have bit : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
    rcases bit x with rfl | rfl
    · simpa only [Pi.single_zero] using hz
    · exact h i

theorem recover_of_equal_base (hs : s ≤ d) (t u r : Param d s)
    (e : G t ≃* G r) (f : G u ≃* G r)
    (h : ∀ i : Fin d, (e (gen t i)).base = (f (gen u i)).base) : t = u := by
  have hsquare (i : Fin d) : e (Z t (entry t i i)) = f (Z u (entry u i i)) := by
    rw [← gen_sq, ← gen_sq, map_mul, map_mul]
    exact BilinearExtension.ext (by simp [h]) (by simp [h, double_zero])
  have recover {v w : V s} (hv : e (Z t v) = f (Z u w)) : v = w :=
    congrArg BilinearExtension.fiber (f.injective ((map_Z_agree e.toMonoidHom f.toMonoidHom
      (fun i => by simpa [entry, basis] using hsquare (Fin.castLE hs i)) v).symm.trans hv))
  refine entry_injective fun i j => ?_
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [entry_upper hij, entry_upper hij]
  · exact recover (hsquare i)
  · apply recover
    rw [← gen_comm t i j hji, ← gen_comm u i j hji, map_commutatorElement, map_commutatorElement,
      BilinearExtension.commutator_formula, BilinearExtension.commutator_formula, h, h]

instance (t : Param d s) : Finite (G t) :=
  Finite.of_equiv _ (BilinearExtension.coordinateEquiv (form t)).symm

def bundled (t : Param d s) : FiniteGrp.{0} := FiniteGrp.of (G t)

theorem bundled_order (t : Param d s) : Nat.card (bundled t) = 2 ^ (d + s) := by
  rw [show Nat.card (bundled t) = _ from Nat.card_congr (BilinearExtension.coordinateEquiv _)]
  simp [pow_add]

theorem sharp_parameter_lower (hs : s ≤ d) :
    2 ^ (s * (d * (d - 1) / 2 + (d - s))) ≤ Erdos1160.g (2 ^ (d + s)) * 2 ^ (d * d) := by
  classical
  let S := Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = 2 ^ (d + s)}
  have : Finite S := by
    let l (x : S) : x.2.choose ≃ Fin (2 ^ (d + s)) :=
      (Finite.equivFin _).trans (finCongr x.2.choose_spec.1)
    refine Finite.of_injective (fun x a b => l x ((l x).symm a * (l x).symm b))
      fun x y h => Subtype.ext ?_
    rw [← x.2.choose_spec.2, ← y.2.choose_spec.2]
    exact Quotient.sound ⟨CategoryTheory.InducedCategory.isoMk (F := FiniteGrp.toGrp)
      (MulEquiv.mk' ((l x).trans (l y).symm) fun a b => (l y).injective
        (by simpa using congrFun (congrFun h (l x a)) (l x b))).toGrpIso⟩
  let c (a : Param d s) : S := ⟨_, bundled a, bundled_order a, rfl⟩
  let mark (x : S) (a : Param d s) (h : c a = x) (i : Fin d) : V d :=
    (((CategoryTheory.inducedFunctor FiniteGrp.toGrp).mapIso (Classical.choice (Quotient.exact
      (congrArg Subtype.val (h.trans (Function.invFun_eq ⟨a, h⟩).symm))))).groupIsoToMulEquiv
      (gen a i) : G (Function.invFun c x)).base
  have := Nat.card_le_card_of_injective (fun a => (c a, mark _ a rfl)) fun a b h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    have : mark (c b) b rfl = mark (c a) b h1.symm := by congr 1; exact h1.symm
    exact recover_of_equal_base hs a b _ _ _ (congrFun (h2.trans this))
  simp [← pow_mul] at this
  rwa [Fin.sum_univ_eq_sum_range (fun i => i), Finset.sum_range_id] at this

end Erdos1160Growth.SharpFamily

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H2_R2.H3 := by
  refine Filter.eventually_atTop.2 ⟨9, fun m hm => ?_⟩
  obtain ⟨s, e, rfl, h⟩ : ∃ s e, m = s + e + s ∧ (s = e ∨ s = e + 1 ∨ s = e + 2) :=
    ⟨(m+2)/3, m - 2*((m+2)/3), by omega, by omega⟩
  have H := Nat.pow_le_pow_left (Erdos1160Growth.SharpFamily.sharp_parameter_lower
    (Nat.le_add_right s e)) 27
  rw [Nat.add_sub_cancel_left, mul_pow, ← pow_mul, ← pow_mul] at H
  have hX : (s+e)*(s+e) ≤ 2*((s+e)*(s+e-1)/2) + (s+e) + 1 := by rw [Nat.mul_sub_one]; omega
  generalize (s+e)*(s+e-1)/2 = X at *
  have := Nat.mul_le_mul_left s hX
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.two_pow_pos ((s+e)*(s+e)*27))
  rw [← pow_add]
  exact (Nat.pow_le_pow_right two_pos (by rcases h with rfl | rfl | rfl <;> nlinarith)).trans
    ((pow_add ..).trans_le ((Nat.mul_le_mul_right _ H).trans_eq (mul_right_comm ..)))
