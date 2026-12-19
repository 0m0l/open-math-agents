import OMAStatements.S_mo_491009
import Mathlib

open OMA.S_mo_491009
namespace PairProof

lemma dim (g : ℕ) : Module.finrank (ZMod 2) (J2 g) = 2 * g := by
  let f : (Fin (2 * g + 2) → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun v => ∑ i, v i
      map_add' := by intros; simp [Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.mul_sum] }
  have hs : Function.Surjective f := by
    intro a
    refine ⟨Pi.single 0 a, ?_⟩
    change ∑ i, (Pi.single 0 a : Fin (2 * g + 2) → ZMod 2) i = a
    simp [Pi.single_apply]
  have h := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_self,
    Module.finrank_pi, Fintype.card_fin] at h
  change 1 + Module.finrank (ZMod 2) (evenSubmodule g) = 2 * g + 2 at h
  have hn : allOnesVec g ≠ 0 := by
    intro e
    exact one_ne_zero (show (1 : ZMod 2) = 0 from
      congrArg (fun v : evenSubmodule g => v.val 0) e)
  have q := (Submodule.span (ZMod 2) {allOnesVec g}).finrank_quotient_add_finrank
  rw [finrank_span_singleton hn] at q
  unfold J2
  omega

variable (g : ℕ)

lemma alt (x : J2 g) : weilForm g x x = 0 := by
  induction x using Submodule.Quotient.induction_on with
  | _ u =>
    change ∑ i, u.val i * u.val i = 0
    simp only [show ∀ a : ZMod 2, a * a = a by decide]
    exact u.property

lemma evalPair (u : evenSubmodule g) (i j : Fin (2 * g + 2)) :
    weilForm g (Submodule.Quotient.mk u) (ePair g i j) = u.val i + u.val j := by
  change ∑ k, u.val k * ((Pi.single i (1 : ZMod 2) : Fin (2 * g + 2) → ZMod 2) k +
    (Pi.single j (1 : ZMod 2) : Fin (2 * g + 2) → ZMod 2) k) = _
  simp [mul_add, Finset.sum_add_distrib, Pi.single_apply, mul_ite]

lemma nd (x : J2 g) (h : ∀ y, weilForm g x y = 0) : x = 0 := by
  induction x using Submodule.Quotient.induction_on with
  | _ u =>
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton]
    refine ⟨u.val 0, ?_⟩
    ext i
    change u.val 0 * 1 = u.val i
    rw [mul_one]
    have e := h (ePair g 0 i)
    rw [evalPair] at e
    exact (show ∀ a b : ZMod 2, a + b = 0 → a = b by decide) _ _ e

lemma pairs (i j k l : Fin (2 * g + 2)) (h : i ≠ j) (h' : k ≠ l) :
    weilForm g (ePair g i j) (ePair g k l) =
      ((({i, j} : Finset _) ∩ {k, l}).card : ZMod 2) := by
  conv => lhs; arg 1; unfold ePair
  rw [evalPair]
  have aux (a : Fin (2 * g + 2)) :
      ((Pi.single i (1 : ZMod 2) : Fin (2 * g + 2) → ZMod 2) +
        (Pi.single j (1 : ZMod 2) : Fin (2 * g + 2) → ZMod 2)) a =
        if a ∈ ({i,j} : Finset _) then 1 else 0 := by
    by_cases ha : a = i
    · subst a; simp [Pi.single_apply, h]
    · simp [Pi.single_apply, ha]
  have e := Finset.sum_boole (R := ZMod 2) (fun a => a ∈ ({i,j} : Finset _)) {k,l}
  rw [Finset.sum_insert (by simp [h']), Finset.sum_singleton,
    Finset.filter_mem_eq_inter, Finset.inter_comm] at e
  exact (congrArg₂ (· + ·) (aux k) (aux l)).trans e

variable (K : Type) [Field K]

noncomputable def sign (a : ZMod 2) : K := if a = 0 then 1 else -1

lemma prodSign (a b : ZMod 2) : sign K (a + b) = sign K a * sign K b := by
  have two : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases two a with rfl | rfl <;> rcases two b with rfl | rfl <;>
    simp [sign, show (1 : ZMod 2) + 1 = 0 by decide]

lemma powSign (n : ℕ) : sign K (n : ZMod 2) = (-1 : K) ^ n := by
  induction n with
  | zero => simp [sign]
  | succ n ih =>
    rw [Nat.cast_succ, prodSign, ih, pow_succ]
    simp [sign]

lemma formula (i j k l : Fin (2 * g + 2)) (h : i ≠ j) (h' : k ≠ l) :
    weilPairingK K g (ePair g i j) (ePair g k l) =
      (-1 : K) ^ (({i,j} : Finset _) ∩ {k,l}).card := by
  change sign K (weilForm g _ _) = _
  rw [pairs g i j k l h h', powSign]

end PairProof

open PairProof

theorem OMA.solution : type_of% @OMA.S_mo_491009.main := by
  refine ⟨dim, fun g => ⟨alt g, nd g, pairs g⟩, ?_, ?_⟩
  · intro K _ hK g
    refine ⟨?_, ?_, ?_, ?_, formula g K⟩
    · intro x y z
      unfold weilPairingK
      rw [map_add, LinearMap.add_apply]
      exact prodSign K _ _
    · intro x y z
      unfold weilPairingK
      rw [map_add]
      exact prodSign K _ _
    · intro x
      simp [weilPairingK, alt]
    · intro x hx
      apply nd g x
      intro y
      by_contra hn
      have e := hx y
      simp only [weilPairingK, if_neg hn] at e
      apply hK
      rw [one_add_one_eq_two.symm, ← neg_eq_iff_add_eq_zero]
      exact e
  · intro K _ g c hc
    constructor
    · intro i j k l hij hkl hd
      rw [formula g K i j k l hij hkl, Finset.disjoint_iff_inter_eq_empty.mp hd,
        Finset.card_empty, pow_zero]
      have hik := hc.ne (show i ≠ k from fun e => Finset.disjoint_left.mp hd
        (by simp : i ∈ ({i,j} : Finset _)) (by simp [e]))
      have hil := hc.ne (show i ≠ l from fun e => Finset.disjoint_left.mp hd
        (by simp : i ∈ ({i,j} : Finset _)) (by simp [e]))
      have hjk := hc.ne (show j ≠ k from fun e => Finset.disjoint_left.mp hd
        (by simp : j ∈ ({i,j} : Finset _)) (by simp [e]))
      have hjl := hc.ne (show j ≠ l from fun e => Finset.disjoint_left.mp hd
        (by simp : j ∈ ({i,j} : Finset _)) (by simp [e]))
      unfold weierstrassRat
      rw [← neg_sub (c i) (c k), ← neg_sub (c j) (c k),
        ← neg_sub (c i) (c l), ← neg_sub (c j) (c l)]
      field_simp
      <;> ring
    · intro i j l hij hil hjl
      have inter : ({i,j} : Finset _) ∩ {i,l} = {i} := by
        ext a
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        grind
      rw [formula g K i j i l hij hil, inter, Finset.card_singleton, pow_one]
      have h₁ := hc.ne hij
      have h₂ := hc.ne hil
      have h₃ := hc.ne hjl
      unfold weierstrassRat
      rw [← neg_sub (c i) (c j), ← neg_sub (c i) (c l), ← neg_sub (c j) (c l)]
      field_simp
      <;> ring
