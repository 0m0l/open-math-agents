import OMAStatements.S_mo_456214
import Mathlib

-- Credit: @pankajarm

open OMA.S_mo_456214

namespace OMA.X211e

theorem inv_inv' (G : GroupData) (h : G.Carrier) : G.inv (G.inv h) = h := by
  calc G.inv (G.inv h) = G.mul (G.inv (G.inv h)) (G.mul (G.inv h) h) := by
        rw [G.inv_mul, G.mul_one]
    _ = G.mul (G.mul (G.inv (G.inv h)) (G.inv h)) h := by rw [G.mul_assoc]
    _ = h := by rw [G.inv_mul, G.one_mul]

theorem inv_mul_rev' (G : GroupData) (a b : G.Carrier) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  calc G.inv (G.mul a b) = G.mul (G.inv (G.mul a b)) (G.mul (G.mul a b) (G.mul (G.inv b) (G.inv a)))
        := by
        rw [G.mul_assoc, ← G.mul_assoc b, G.mul_inv, G.one_mul, G.mul_inv, G.mul_one]
    _ = G.mul (G.inv b) (G.inv a) := by rw [← G.mul_assoc, G.inv_mul, G.one_mul]

theorem mul_inv_cancel_left' (G : GroupData) (g h : G.Carrier) :
    G.mul g (G.mul (G.inv g) h) = h := by
  rw [← G.mul_assoc, G.mul_inv, G.one_mul]

theorem neg_zero' (A : AbData) : A.neg A.zero = A.zero := by
  have := A.add_neg A.zero
  rwa [A.zero_add] at this

theorem nsmul_zero' (A : AbData) (k : Nat) : abNsmul A k A.zero = A.zero := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [abNsmul, ih, A.zero_add]

theorem zsmul_zero' (A : AbData) (m : Int) : abZsmul A m A.zero = A.zero := by
  cases m with
  | ofNat k => exact nsmul_zero' A k
  | negSucc k => simp only [abZsmul, nsmul_zero', neg_zero']

theorem listSum_zero (A : AbData) (l : List A.Carrier) (hl : ∀ x ∈ l, x = A.zero) :
    abListSum A l = A.zero := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [abListSum]
    rw [hl x (by simp), ih (fun y hy => hl y (by simp [hy])), A.zero_add]

theorem finSum_zero (A : AbData) : ∀ {m : Nat} (f : Fin m → A.Carrier), (∀ i, f i = A.zero) →
    abFinSum A f = A.zero
  | 0, _, _ => rfl
  | m + 1, f, hf => by
    simp only [abFinSum]
    rw [hf, finSum_zero A (fun i => f i.succ) (fun i => hf _), A.zero_add]

end OMA.X211e

open OMA.X211e

theorem OMA.x211e_part1 (G : GroupData) (A : AbData) (X : FreeCocompactComplex G) (n : Nat) :
      (∀ φ : HomIndCochain X A n, IsCompactlySupported X A n (psiMap X A n φ)) ∧
      (∀ φ₁ φ₂ : HomIndCochain X A n,
        (∀ h i, psiMap X A n φ₁ h i = psiMap X A n φ₂ h i) →
        ∀ i h, (φ₁ i).val h = (φ₂ i).val h) ∧
      (∀ Φ : G.Carrier → Fin (X.rk n) → A.Carrier,
        IsCompactlySupported X A n Φ →
        ∃ φ : HomIndCochain X A n, ∀ h i, psiMap X A n φ h i = Φ h i) ∧
      (∀ (φ : HomIndCochain X A n) (j : Fin (X.rk (n + 1))),
        HasFinSupp G A (homIndCobdry X A n φ j)) ∧
      (∀ (φ : HomIndCochain X A n) (h : G.Carrier) (j : Fin (X.rk (n + 1))),
        cellCobdry X A n (psiMap X A n φ) h j = homIndCobdry X A n φ j (G.inv h)) := by
  refine ⟨fun φ => ?_, fun φ₁ φ₂ hφ i h => ?_, fun Φ hΦ => ?_, fun φ j => ?_, fun φ h j => ?_⟩
  · choose S hS using fun i => (φ i).2
    refine ⟨(List.finRange (X.rk n)).flatMap (fun i => (S i).map G.inv), fun h i hh => ?_⟩
    apply hS i
    intro hm
    apply hh
    rw [List.mem_flatMap]
    exact ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨_, hm, inv_inv' G h⟩⟩
  · have := hφ (G.inv h) i
    simpa [psiMap, inv_inv'] using this
  · obtain ⟨S, hS⟩ := hΦ
    refine ⟨fun i => ⟨fun h => Φ (G.inv h) i, S.map G.inv, fun h hh => hS _ _ ?_⟩, fun h i => ?_⟩
    · intro hm
      exact hh (List.mem_map.mpr ⟨_, hm, inv_inv' G h⟩)
    · simp [psiMap, inv_inv']
  · choose S hS using fun i => (φ i).2
    refine ⟨(List.finRange (X.rk n)).flatMap (fun i =>
      (X.bdry n j i).flatMap (fun gm => (S i).map (G.mul gm.1))), fun h hh => ?_⟩
    unfold homIndCobdry
    apply finSum_zero
    intro i
    apply listSum_zero
    intro x hx
    obtain ⟨gm, hgm, rfl⟩ := List.mem_map.mp hx
    unfold indLeftAct
    rw [hS i, zsmul_zero']
    intro hm
    apply hh
    rw [List.mem_flatMap]
    refine ⟨i, List.mem_finRange i, ?_⟩
    rw [List.mem_flatMap]
    exact ⟨gm, hgm, List.mem_map.mpr ⟨_, hm, mul_inv_cancel_left' G _ _⟩⟩
  · simp only [cellCobdry, homIndCobdry, psiMap, indLeftAct, inv_mul_rev']

theorem OMA.x211e_part2 (G : GroupData) (A : AbData) (X : FreeCocompactComplex G) (n : Nat) :
      (∀ (f : G.Carrier → A.Carrier) (g₁ g₂ : G.Carrier) (h : G.Carrier),
        coindRightAct G A (coindRightAct G A f g₁) g₂ h =
          coindRightAct G A f (G.mul g₁ g₂) h) ∧
      (∀ f₁ f₂ : CoindTensorChain X A n,
        (∀ h i, thetaMap X A n f₁ h i = thetaMap X A n f₂ h i) →
        ∀ i h, f₁ i h = f₂ i h) ∧
      (∀ c : G.Carrier → Fin (X.rk n) → A.Carrier,
        ∃ f : CoindTensorChain X A n, ∀ h i, thetaMap X A n f h i = c h i) ∧
      (∀ (f : CoindTensorChain X A (n + 1)) (h : G.Carrier) (i : Fin (X.rk n)),
        lfCellBdry X A n (thetaMap X A (n + 1) f) h i = coindTensorBdry X A n f i h) := by
  refine ⟨fun f g₁ g₂ h => ?_, fun f₁ f₂ hf i h => hf h i, fun c => ⟨fun i h => c h i,
    fun h i => rfl⟩, fun f h i => rfl⟩
  simp only [coindRightAct, inv_mul_rev', G.mul_assoc]

abbrev OMA.x211e_G : GroupData where
  Carrier := Int
  one := 0
  mul := fun a b => a + b
  inv := fun a => -a
  mul_assoc := fun a b c => Int.add_assoc a b c
  one_mul := fun a => Int.zero_add a
  mul_one := fun a => Int.add_zero a
  mul_inv := fun a => Int.add_right_neg a
  inv_mul := fun a => Int.add_left_neg a

abbrev OMA.x211e_A : AbData where
  Carrier := Int
  zero := 0
  add := fun a b => a + b
  neg := fun a => -a
  add_assoc := fun a b c => Int.add_assoc a b c
  zero_add := fun a => Int.zero_add a
  add_comm := fun a b => Int.add_comm a b
  add_neg := fun a => Int.add_right_neg a

abbrev OMA.x211e_X : FreeCocompactComplex OMA.x211e_G where
  rk := fun n => if n ≤ 1 then 1 else 0
  bdry := fun n _ _ => if n = 0 then [((1 : Int), (1 : Int)), ((0 : Int), (-1 : Int))] else []

theorem OMA.x211e_zs1 (A : AbData) (x : A.Carrier) : abZsmul A 1 x = A.add x A.zero := rfl

theorem OMA.x211e_zsm1 (A : AbData) (x : A.Carrier) :
    abZsmul A (-1) x = A.neg (A.add x A.zero) := rfl

theorem OMA.x211e_bd (j : Fin (OMA.x211e_X.rk 1)) (i : Fin (OMA.x211e_X.rk 0)) :
    OMA.x211e_X.bdry 0 j i = [((1 : Int), (1 : Int)), ((0 : Int), (-1 : Int))] := rfl

theorem OMA.x211e_const (Φ : Int → Int) (hΦ : ∀ h, Φ (h + 1) = Φ h) : ∀ h, Φ h = Φ 0 := by
  intro h
  induction h using Int.induction_on with
  | zero => rfl
  | succ k ih => rw [hΦ, ih]
  | pred k ih => rw [← ih, ← hΦ (-(k : Int) - 1)]; congr 1; ring

theorem OMA.x211e_vanish (Φ : Int → Int) (hΦ : ∀ h, Φ (h + 1) = Φ h) (S : List Int)
    (hS : ∀ h, h ∉ S → Φ h = 0) : ∀ h, Φ h = 0 := by
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset S.toFinset
  have h0 : Φ x = 0 := hS x (by simpa using hx)
  intro h
  rw [OMA.x211e_const Φ hΦ h, ← OMA.x211e_const Φ hΦ x, h0]

theorem OMA.x211e_part3 : ∃ (G : GroupData) (hG : G.Carrier = Int)
       (A : AbData) (hA : A.Carrier = Int)
       (X : FreeCocompactComplex G),
      (∀ x y : G.Carrier, cast hG (G.mul x y) = cast hG x + cast hG y) ∧
      (∀ x y : A.Carrier, cast hA (A.add x y) = cast hA x + cast hA y) ∧
      X.rk 0 = 1 ∧ X.rk 1 = 1 ∧ X.rk 2 = 0 ∧
      (∃ φ : Fin (X.rk 0) → A.Carrier,
        (∀ j, trivHomCobdry X A 0 φ j = A.zero) ∧ ∃ i, φ i ≠ A.zero) ∧
      (∀ Φ : G.Carrier → Fin (X.rk 0) → A.Carrier,
        IsCompactlySupported X A 0 Φ →
        (∀ h j, cellCobdry X A 0 Φ h j = A.zero) →
        ∀ h i, Φ h i = A.zero) ∧
      (∃ c : G.Carrier → Fin (X.rk 1) → A.Carrier,
        (∀ h i, lfCellBdry X A 0 c h i = A.zero) ∧ ∃ h j, c h j ≠ A.zero) ∧
      (∀ c : G.Carrier → Fin (X.rk 1) → A.Carrier,
        IsCompactlySupported X A 1 c →
        (∀ h i, lfCellBdry X A 0 c h i = A.zero) →
        ∀ h j, c h j = A.zero) := by
  refine ⟨OMA.x211e_G, rfl, OMA.x211e_A, rfl, OMA.x211e_X, fun x y => rfl, fun x y => rfl,
    rfl, rfl, rfl, ⟨fun _ => (1 : Int), fun j => rfl, ⟨⟨0, by decide⟩, by decide⟩⟩, ?_,
    ⟨fun _ _ => (1 : Int), fun h i => rfl, ⟨0, ⟨0, by decide⟩, by decide⟩⟩, ?_⟩
  · rintro Φ ⟨S, hS⟩ hc h i
    have hi : i = ⟨0, by decide⟩ := Subsingleton.elim (α := Fin 1) _ _
    subst hi
    let F : Int → Int := fun h => Φ h ⟨0, by decide⟩
    have hF : ∀ h, F (h + 1) = F h := by
      intro h
      have : (Φ (h + 1) ⟨0, by decide⟩ + 0 + (-(Φ (h + 0) ⟨0, by decide⟩ + 0) + 0)) + 0 = 0 :=
        hc h ⟨0, by decide⟩
      simp only [add_zero] at this
      change F (h + 1) = F h
      show Φ (h + 1) ⟨0, by decide⟩ = Φ h ⟨0, by decide⟩
      exact add_neg_eq_zero.mp this
    exact OMA.x211e_vanish F hF S (fun h hh => hS h _ hh) h
  · rintro c ⟨S, hS⟩ hc h j
    have hj : j = ⟨0, by decide⟩ := Subsingleton.elim (α := Fin 1) _ _
    subst hj
    let F : Int → Int := fun h => c h ⟨0, by decide⟩
    have hF : ∀ h, F (h + 1) = F h := by
      intro h
      have : (c (h + 1 + -1) ⟨0, by decide⟩ + 0 + (-(c (h + 1 + -0) ⟨0, by decide⟩ + 0) + 0)) + 0
          = 0 := hc (h + 1) ⟨0, by decide⟩
      simp only [add_zero, neg_zero, add_neg_cancel_right] at this
      show c (h + 1) ⟨0, by decide⟩ = c h ⟨0, by decide⟩
      exact (add_neg_eq_zero.mp this).symm
    exact OMA.x211e_vanish F hF S (fun h hh => hS h _ hh) h

theorem OMA.solution : type_of% @OMA.S_mo_456214.main :=
  ⟨OMA.x211e_part1, OMA.x211e_part2, OMA.x211e_part3⟩
