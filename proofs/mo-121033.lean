import OMAStatements.S_mo_121033
import Mathlib

open OMA.S_mo_121033

namespace OMAMo121033Proof

/-! ### Part 1: Untwisted affine Lie algebra axioms -/

private lemma br_skew {k L : Type} [CommRing k] [AddCommGroup L] [Module k L]
    (br : L →ₗ[k] L →ₗ[k] L) (halt : ∀ x : L, br x x = 0) (x y : L) :
    br y x = -br x y := by
  have h := halt (x + y)
  simp only [map_add, LinearMap.add_apply, halt, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

private lemma part1 (k L : Type) [CommRing k] [AddCommGroup L] [Module k L]
    (br : L →ₗ[k] L →ₗ[k] L) (κ : L →ₗ[k] L →ₗ[k] k)
    (halt : ∀ x : L, br x x = 0)
    (hjac : ∀ x y z : L, br (br x y) z + br (br y z) x + br (br z x) y = 0)
    (hκsymm : ∀ x y : L, κ x y = κ y x)
    (hκinv : ∀ x y z : L, κ (br x y) z = κ x (br y z)) :
    (∀ u : AffineLie k L, affineBracket br κ u u = 0) ∧
    (∀ u v w : AffineLie k L,
      affineBracket br κ (affineBracket br κ u v) w +
      affineBracket br κ (affineBracket br κ v w) u +
      affineBracket br κ (affineBracket br κ w u) v = 0) ∧
    (∀ u : AffineLie k L, affineBracket br κ (centralEl k L) u = 0) ∧
    (∀ (m n : ℤ) (x y : L),
      affineBracket br κ (loopEl m x) (loopEl n y) =
        loopEl (m + n) (br x y) +
          (if m + n = 0 then (m : k) * κ x y else 0) • centralEl k L) ∧
    (∀ (m : ℤ) (x : L),
      affineBracket br κ (derivEl k L) (loopEl m x) = (m : k) • loopEl m x) := by
  have hskew := br_skew br halt
  -- Bilinearity helpers for loop part and cocycle part
  let loopB : (ℤ →₀ L) → (ℤ →₀ L) → (ℤ →₀ L) := fun f g =>
    f.sum fun m x => g.sum fun n y => Finsupp.single (m + n) (br x y)
  let coc : (ℤ →₀ L) → (ℤ →₀ L) → k := fun f g =>
    f.sum fun m x => g.sum fun n y => if m + n = 0 then (m : k) * κ x y else 0
  let der : (ℤ →₀ L) → (ℤ →₀ L) := fun f =>
    f.sum fun m x => Finsupp.single m ((m : k) • x)
  have hder_add : ∀ f g, der (f + g) = der f + der g := fun f g => by
    simp only [der]
    rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [smul_add, Finsupp.single_add])]
  have hder_smul : ∀ (a : k) f, der (a • f) = a • der f := fun a f => by
    simp only [der]
    rw [Finsupp.sum_smul_index' (fun _ => by simp)]
    rw [Finsupp.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only
    rw [Finsupp.smul_single, smul_comm]
  have hder_zero : der 0 = 0 := by simp [der]
  have hder_single : ∀ (m : ℤ) (x : L), der (Finsupp.single m x) = Finsupp.single m ((m : k) • x) := by
    intro m x; simp [der]
  have hloop_add_l : ∀ f₁ f₂ g, loopB (f₁ + f₂) g = loopB f₁ g + loopB f₂ g := fun f₁ f₂ g => by
    simp only [loopB]
    rw [Finsupp.sum_add_index' (fun _ => by simp) (fun m x y => by
      simp only [map_add, LinearMap.add_apply, Finsupp.single_add, Finsupp.sum_add])]
  have hloop_add_r : ∀ f g₁ g₂, loopB f (g₁ + g₂) = loopB f g₁ + loopB f g₂ := fun f g₁ g₂ => by
    simp only [loopB]
    rw [← Finsupp.sum_add]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only
    rw [Finsupp.sum_add_index' (fun _ => by simp) (fun n x y => by
      simp only [map_add, Finsupp.single_add])]
  have hloop_zero_l : ∀ g, loopB 0 g = 0 := fun _ => by simp [loopB]
  have hloop_zero_r : ∀ f, loopB f 0 = 0 := fun f => by simp [loopB]
  have hloop_single : ∀ (m n : ℤ) (x y : L),
      loopB (Finsupp.single m x) (Finsupp.single n y) = Finsupp.single (m + n) (br x y) := by
    intro m n x y; simp [loopB]
  have hloop_sub_l : ∀ f₁ f₂ g, loopB (f₁ - f₂) g = loopB f₁ g - loopB f₂ g := fun f₁ f₂ g => by
    have h := hloop_add_l (f₁ - f₂) f₂ g
    rw [sub_add_cancel] at h
    exact eq_sub_of_add_eq h.symm
  have hloop_sub_r : ∀ f g₁ g₂, loopB f (g₁ - g₂) = loopB f g₁ - loopB f g₂ := fun f g₁ g₂ => by
    have h := hloop_add_r f (g₁ - g₂) g₂
    rw [sub_add_cancel] at h
    exact eq_sub_of_add_eq h.symm
  have hloop_smul_l : ∀ (a : k) f g, loopB (a • f) g = a • loopB f g := fun a f g => by
    simp only [loopB]
    rw [Finsupp.sum_smul_index' (fun _ => by simp), Finsupp.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only
    rw [Finsupp.smul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp only
    rw [map_smul, LinearMap.smul_apply, Finsupp.smul_single]
  have hloop_smul_r : ∀ (a : k) f g, loopB f (a • g) = a • loopB f g := fun a f g => by
    simp only [loopB]
    rw [Finsupp.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only
    rw [Finsupp.sum_smul_index' (fun _ => by simp), Finsupp.smul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp only
    rw [map_smul, Finsupp.smul_single]
  have hcoc_add_l : ∀ f₁ f₂ g, coc (f₁ + f₂) g = coc f₁ g + coc f₂ g := fun f₁ f₂ g => by
    simp only [coc]
    rw [Finsupp.sum_add_index' (fun _ => by simp) (fun m x y => by
      rw [← Finsupp.sum_add]
      refine Finset.sum_congr rfl fun n _ => ?_
      dsimp only; split_ifs <;> simp [map_add, LinearMap.add_apply, mul_add])]
  have hcoc_add_r : ∀ f g₁ g₂, coc f (g₁ + g₂) = coc f g₁ + coc f g₂ := fun f g₁ g₂ => by
    simp only [coc]
    rw [← Finsupp.sum_add]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only
    rw [Finsupp.sum_add_index' (fun _ => by simp) (fun n x y => by
      split_ifs <;> simp [map_add, mul_add])]
  have hcoc_zero_l : ∀ g, coc 0 g = 0 := fun _ => by simp [coc]
  have hcoc_zero_r : ∀ f, coc f 0 = 0 := fun _ => by simp [coc]
  have hcoc_single : ∀ (m n : ℤ) (x y : L),
      coc (Finsupp.single m x) (Finsupp.single n y) = if m + n = 0 then (m : k) * κ x y else 0 := by
    intro m n x y; simp [coc]
  have hcoc_sub_l : ∀ f₁ f₂ g, coc (f₁ - f₂) g = coc f₁ g - coc f₂ g := fun f₁ f₂ g => by
    have h := hcoc_add_l (f₁ - f₂) f₂ g; rw [sub_add_cancel] at h; exact eq_sub_of_add_eq h.symm
  have hcoc_sub_r : ∀ f g₁ g₂, coc f (g₁ - g₂) = coc f g₁ - coc f g₂ := fun f g₁ g₂ => by
    have h := hcoc_add_r f (g₁ - g₂) g₂; rw [sub_add_cancel] at h; exact eq_sub_of_add_eq h.symm
  have hcoc_smul_l : ∀ (a : k) f g, coc (a • f) g = a * coc f g := fun a f g => by
    simp only [coc]
    rw [Finsupp.sum_smul_index' (fun _ => by simp)]
    unfold Finsupp.sum; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp only; split_ifs <;> simp [map_smul, LinearMap.smul_apply]; ring
  have hcoc_smul_r : ∀ (a : k) f g, coc f (a • g) = a * coc f g := fun a f g => by
    simp only [coc]
    unfold Finsupp.sum; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    change (a • g).sum (fun n y => if m + n = 0 then (m : k) * κ (f m) y else 0) =
      a * g.sum (fun n y => if m + n = 0 then (m : k) * κ (f m) y else 0)
    rw [Finsupp.sum_smul_index' (fun _ => by simp)]
    unfold Finsupp.sum; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp only; split_ifs <;> simp [map_smul]; ring
  have hbr_eq : ∀ u v : AffineLie k L,
      affineBracket br κ u v = (loopB u.1 v.1 + u.2.2 • der v.1 - v.2.2 • der u.1, coc u.1 v.1, 0) := by
    rintro ⟨f, a, b⟩ ⟨g, c, d⟩
    unfold affineBracket
    dsimp only [loopB, coc, der]
    have hs : ∀ (r : k) (h : ℤ →₀ L),
        (h.sum fun n y => Finsupp.single n ((r * (n : k)) • y)) =
        r • (h.sum fun n y => Finsupp.single n ((n : k) • y)) := fun r h => by
      rw [Finsupp.smul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      dsimp only
      rw [Finsupp.smul_single, mul_smul]
    rw [hs b g, hs d f]
  -- Alternating
  have hskew_lb : ∀ a b : ℤ →₀ L, loopB b a = -loopB a b := by
    intro a b
    induction a using Finsupp.induction_linear with
    | zero => simp [hloop_zero_l, hloop_zero_r]
    | add a₁ a₂ ha1 ha2 => rw [hloop_add_r, hloop_add_l, ha1, ha2, neg_add]
    | single m x =>
      induction b using Finsupp.induction_linear with
      | zero => simp [hloop_zero_l, hloop_zero_r]
      | add b₁ b₂ hb1 hb2 => rw [hloop_add_l, hloop_add_r, hb1, hb2, neg_add]
      | single n y =>
        simp only [hloop_single, add_comm n m, hskew x y, Finsupp.single_neg]
  have hloop_self : ∀ f : ℤ →₀ L, loopB f f = 0 := fun f => by
    induction f using Finsupp.induction_linear with
    | zero => simp [hloop_zero_l]
    | add f₁ f₂ h1 h2 =>
      rw [hloop_add_l, hloop_add_r, hloop_add_r, h1, h2, zero_add, add_zero,
        hskew_lb f₁ f₂, add_neg_cancel]
    | single m x => simp [hloop_single, halt]
  have hskew_c : ∀ a b : ℤ →₀ L, coc b a = -coc a b := by
    intro a b
    induction a using Finsupp.induction_linear with
    | zero => simp [hcoc_zero_l, hcoc_zero_r]
    | add a₁ a₂ ha1 ha2 => rw [hcoc_add_r, hcoc_add_l, ha1, ha2, neg_add]
    | single m x =>
      induction b using Finsupp.induction_linear with
      | zero => simp [hcoc_zero_l, hcoc_zero_r]
      | add b₁ b₂ hb1 hb2 => rw [hcoc_add_l, hcoc_add_r, hb1, hb2, neg_add]
      | single n y =>
        simp only [hcoc_single, add_comm n m]
        split_ifs with h
        · have hnm : (n : k) = -(m : k) := by
            have : n = -m := eq_neg_of_add_eq_zero_right h
            simp [this]
          rw [hnm, hκsymm y x]; ring
        · simp
  have hcoc_self : ∀ f : ℤ →₀ L, coc f f = 0 := fun f => by
    induction f using Finsupp.induction_linear with
    | zero => simp [hcoc_zero_l]
    | add f₁ f₂ h1 h2 =>
      rw [hcoc_add_l, hcoc_add_r, hcoc_add_r, h1, h2, zero_add, add_zero, hskew_c f₁ f₂, add_neg_cancel]
    | single m x =>
      simp only [hcoc_single]
      split_ifs with h
      · have hm : m = 0 := by omega
        simp [hm]
      · rfl
  have hbr_alt : ∀ u : AffineLie k L, affineBracket br κ u u = 0 := fun u => by
    rw [hbr_eq, hloop_self, zero_add, sub_self, hcoc_self]; rfl
  -- Derivation rule for loopB and coc
  have hder_loop : ∀ f g : ℤ →₀ L, der (loopB f g) = loopB (der f) g + loopB f (der g) := by
    intro f g
    induction f using Finsupp.induction_linear with
    | zero => simp [hloop_zero_l, hder_zero]
    | add f₁ f₂ h1 h2 =>
      rw [hloop_add_l, hder_add, h1, h2, hder_add, hloop_add_l, hloop_add_l]; abel
    | single m x =>
      induction g using Finsupp.induction_linear with
      | zero => simp [hloop_zero_r, hder_zero]
      | add g₁ g₂ h1 h2 =>
        rw [hloop_add_r, hder_add, h1, h2, hder_add, hloop_add_r, hloop_add_r]; abel
      | single n y =>
        simp only [hloop_single, hder_single, Int.cast_add, add_smul, map_smul,
          LinearMap.smul_apply, Finsupp.single_add]
  have hder_coc : ∀ f g : ℤ →₀ L, coc (der f) g + coc f (der g) = 0 := by
    intro f g
    induction f using Finsupp.induction_linear with
    | zero => simp [hcoc_zero_l, hder_zero]
    | add f₁ f₂ h1 h2 =>
      rw [hder_add, hcoc_add_l, hcoc_add_l]
      linear_combination h1 + h2
    | single m x =>
      induction g using Finsupp.induction_linear with
      | zero => simp [hcoc_zero_r, hder_zero]
      | add g₁ g₂ h1 h2 =>
        rw [hder_add, hcoc_add_r, hcoc_add_r]
        linear_combination h1 + h2
      | single n y =>
        simp only [hder_single, hcoc_single]
        split_ifs with h
        · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
          have : (m : k) + (n : k) = 0 := by rw [← Int.cast_add, h, Int.cast_zero]
          linear_combination ((m : k) * κ x y) * this
        · simp
  -- Loop Jacobi and cocycle Jacobi
  have hloop_jac : ∀ f g h : ℤ →₀ L,
      loopB (loopB f g) h + loopB (loopB g h) f + loopB (loopB h f) g = 0 := by
    intro f g h
    induction f using Finsupp.induction_linear with
    | zero => simp [hloop_zero_l, hloop_zero_r]
    | add f₁ f₂ h1 h2 =>
      simp only [hloop_add_l, hloop_add_r]
      calc (loopB (loopB f₁ g) h + loopB (loopB f₂ g) h) +
            (loopB (loopB g h) f₁ + loopB (loopB g h) f₂) +
            (loopB (loopB h f₁) g + loopB (loopB h f₂) g)
          = (loopB (loopB f₁ g) h + loopB (loopB g h) f₁ + loopB (loopB h f₁) g) +
            (loopB (loopB f₂ g) h + loopB (loopB g h) f₂ + loopB (loopB h f₂) g) := by abel
        _ = 0 := by rw [h1, h2, add_zero]
    | single m x =>
      induction g using Finsupp.induction_linear with
      | zero => simp [hloop_zero_l, hloop_zero_r]
      | add g₁ g₂ h1 h2 =>
        simp only [hloop_add_l, hloop_add_r]
        calc (loopB (loopB (Finsupp.single m x) g₁) h + loopB (loopB (Finsupp.single m x) g₂) h) +
              (loopB (loopB g₁ h) (Finsupp.single m x) + loopB (loopB g₂ h) (Finsupp.single m x)) +
              (loopB (loopB h (Finsupp.single m x)) g₁ + loopB (loopB h (Finsupp.single m x)) g₂)
            = (loopB (loopB (Finsupp.single m x) g₁) h + loopB (loopB g₁ h) (Finsupp.single m x) + loopB (loopB h (Finsupp.single m x)) g₁) +
              (loopB (loopB (Finsupp.single m x) g₂) h + loopB (loopB g₂ h) (Finsupp.single m x) + loopB (loopB h (Finsupp.single m x)) g₂) := by abel
          _ = 0 := by rw [h1, h2, add_zero]
      | single n y =>
        induction h using Finsupp.induction_linear with
        | zero => simp [hloop_zero_l, hloop_zero_r]
        | add h₁ h₂ hh1 hh2 =>
          simp only [hloop_add_l, hloop_add_r]
          calc (loopB (loopB (Finsupp.single m x) (Finsupp.single n y)) h₁ + loopB (loopB (Finsupp.single m x) (Finsupp.single n y)) h₂) +
                (loopB (loopB (Finsupp.single n y) h₁) (Finsupp.single m x) + loopB (loopB (Finsupp.single n y) h₂) (Finsupp.single m x)) +
                (loopB (loopB h₁ (Finsupp.single m x)) (Finsupp.single n y) + loopB (loopB h₂ (Finsupp.single m x)) (Finsupp.single n y))
              = (loopB (loopB (Finsupp.single m x) (Finsupp.single n y)) h₁ + loopB (loopB (Finsupp.single n y) h₁) (Finsupp.single m x) + loopB (loopB h₁ (Finsupp.single m x)) (Finsupp.single n y)) +
                (loopB (loopB (Finsupp.single m x) (Finsupp.single n y)) h₂ + loopB (loopB (Finsupp.single n y) h₂) (Finsupp.single m x) + loopB (loopB h₂ (Finsupp.single m x)) (Finsupp.single n y)) := by abel
            _ = 0 := by rw [hh1, hh2, add_zero]
        | single p z =>
          simp only [hloop_single]
          rw [show n + p + m = m + n + p by omega, show p + m + n = m + n + p by omega,
            ← Finsupp.single_add, ← Finsupp.single_add, hjac x y z, Finsupp.single_zero]
  have hcoc_jac : ∀ f g h : ℤ →₀ L,
      coc (loopB f g) h + coc (loopB g h) f + coc (loopB h f) g = 0 := by
    intro f g h
    induction f using Finsupp.induction_linear with
    | zero => simp [hloop_zero_l, hloop_zero_r, hcoc_zero_l, hcoc_zero_r]
    | add f₁ f₂ h1 h2 =>
      simp only [hloop_add_l, hloop_add_r, hcoc_add_l, hcoc_add_r]
      linear_combination h1 + h2
    | single m x =>
      induction g using Finsupp.induction_linear with
      | zero => simp [hloop_zero_l, hloop_zero_r, hcoc_zero_l, hcoc_zero_r]
      | add g₁ g₂ h1 h2 =>
        simp only [hloop_add_l, hloop_add_r, hcoc_add_l, hcoc_add_r]
        linear_combination h1 + h2
      | single n y =>
        induction h using Finsupp.induction_linear with
        | zero => simp [hloop_zero_l, hloop_zero_r, hcoc_zero_l, hcoc_zero_r]
        | add h₁ h₂ hh1 hh2 =>
          simp only [hloop_add_l, hloop_add_r, hcoc_add_l, hcoc_add_r]
          linear_combination hh1 + hh2
        | single p z =>
          simp only [hloop_single, hcoc_single]
          rw [show n + p + m = m + n + p by omega, show p + m + n = m + n + p by omega]
          split_ifs with heq
          · have h1 : κ (br y z) x = κ (br x y) z := by rw [hκsymm, hκinv x y z]
            have h2' : κ (br z x) y = κ (br x y) z := by
              calc κ (br z x) y = κ z (br x y) := hκinv z x y
                _ = κ (br x y) z := hκsymm z (br x y)
            rw [h1, h2']
            have hmnp : (m : k) + (n : k) + (p : k) = 0 := by
              rw [← Int.cast_add, ← Int.cast_add, heq, Int.cast_zero]
            rw [← add_mul, ← add_mul, ← Int.cast_add, ← Int.cast_add,
              show (m + n) + (n + p) + (p + m) = 2 * (m + n + p) by omega, heq, mul_zero,
              Int.cast_zero, zero_mul]
          · ring
  -- Full Jacobi
  have hbr_jac : ∀ u v w : AffineLie k L,
      affineBracket br κ (affineBracket br κ u v) w +
      affineBracket br κ (affineBracket br κ v w) u +
      affineBracket br κ (affineBracket br κ w u) v = 0 := by
    rintro ⟨f, a, b⟩ ⟨g, c, d⟩ ⟨h, e, r⟩
    simp only [hbr_eq, Prod.mk_add_mk, Prod.mk_eq_zero]
    refine ⟨?_, ?_, by simp⟩
    · have hder_sub : ∀ x y, der (x - y) = der x - der y := fun x y => by
        have := hder_add (x - y) y; rw [sub_add_cancel] at this; exact eq_sub_of_add_eq this.symm
      simp only [hloop_add_l, hloop_sub_l, hloop_smul_l,
        hder_add, hder_sub, hder_smul, zero_smul]
      have hd1 := hder_loop g h
      have hd2 := hder_loop h f
      have hd3 := hder_loop f g
      have hlj := hloop_jac f g h
      rw [hd1, hd2, hd3, hskew_lb f (der g), hskew_lb g (der h), hskew_lb h (der f)]
      simp only [smul_add, smul_sub, smul_smul]
      rw [mul_comm d r, mul_comm b r, mul_comm b d]
      calc _ = loopB (loopB f g) h + loopB (loopB g h) f + loopB (loopB h f) g := by module
        _ = 0 := hlj
    · simp only [hcoc_add_l, hcoc_sub_l, hcoc_smul_l]
      have hcj := hcoc_jac f g h
      have hdc1 := hder_coc g h
      have hdc2 := hder_coc h f
      have hdc3 := hder_coc f g
      rw [hskew_c g (der h), hskew_c h (der f), hskew_c f (der g)]
      linear_combination hcj + b * hdc1 + d * hdc2 + r * hdc3
  refine ⟨hbr_alt, hbr_jac, ?_, ?_, ?_⟩
  · rintro ⟨f, a, b⟩
    simp [hbr_eq, centralEl, hloop_zero_l, hcoc_zero_l, hder_zero]
  · intro m n x y
    simp only [hbr_eq, loopEl, centralEl, hloop_single, hcoc_single, zero_smul, add_zero, sub_zero,
      Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero]
    simp
  · intro m x
    simp [hbr_eq, derivEl, loopEl, hloop_zero_l, hcoc_zero_l, hder_single, Finsupp.smul_single]

/-! ### Part 2: Infinitesimal (dual-number) Gauss decomposition -/

private lemma eps_sq (R : Type) [CommRing R] : eps R * eps R = 0 := by
  change Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial R) ^ 2}) Polynomial.X *
    Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial R) ^ 2}) Polynomial.X = 0
  rw [← map_mul, ← sq]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

private lemma dual_coeff1_eq {R : Type} [CommRing R] {a b : R}
    (h : eps R * Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial R) ^ 2}) (Polynomial.C a) =
         eps R * Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial R) ^ 2}) (Polynomial.C b)) :
    a = b := by
  have hsub : Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial R) ^ 2})
      (Polynomial.X * Polynomial.C (a - b)) = 0 := by
    rw [map_mul, map_sub, map_sub]
    change eps R * (Ideal.Quotient.mk _ (Polynomial.C a) - Ideal.Quotient.mk _ (Polynomial.C b)) = 0
    rw [mul_sub, h, sub_self]
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hsub
  obtain ⟨q, hq⟩ := hsub
  have hc := congrArg (fun p : Polynomial R => p.coeff 1) hq
  simp [Polynomial.coeff_X_mul, Polynomial.coeff_X_pow_mul'] at hc
  exact sub_eq_zero.mp hc

private lemma infLift_mul {n : ℕ} {R : Type} [CommRing R]
    (A B : Matrix (Fin n) (Fin n) R) :
    infLift A * infLift B = infLift (A + B) := by
  let emb : R →+* DualNum R := (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial R) ^ 2})).comp Polynomial.C
  have hring : (1 + eps R • A.map emb) * (1 + eps R • B.map emb) =
      1 + eps R • (A.map emb + B.map emb) + (eps R * eps R) • (A.map emb * B.map emb) := by
    have hsm : (eps R • A.map emb) * (eps R • B.map emb) = (eps R * eps R) • (A.map emb * B.map emb) := by
      ext i j; simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [mul_add, add_mul, add_mul, one_mul, mul_one, one_mul, hsm, smul_add, ← add_assoc, ← add_assoc, add_assoc 1]
  rw [show infLift A = 1 + eps R • A.map emb from rfl, show infLift B = 1 + eps R • B.map emb from rfl,
    show infLift (A + B) = 1 + eps R • (A + B).map emb from rfl, hring, eps_sq,
    show (0 : DualNum R) • (A.map emb * B.map emb) = 0 by ext i j; simp, add_zero]
  congr 2; ext i j; simp [emb, map_add]

private lemma infLift_injective {n : ℕ} {R : Type} [CommRing R] :
    Function.Injective (infLift (n := n) (R := R)) := by
  intro A B h
  ext i j
  have hij := congrArg (fun M => M i j) h
  simp only [infLift, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
    Function.comp_apply, smul_eq_mul, add_right_inj] at hij
  exact dual_coeff1_eq hij

private lemma part2 (n : ℕ) (R : Type) [CommRing R] :
    (∀ (Lm D Up : Matrix (Fin n) (Fin n) R),
      infLift Lm * infLift D * infLift Up = infLift (Lm + D + Up)) ∧
    (∀ (M : Matrix (Fin n) (Fin n) R),
      ∃! t : Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) R,
        IsStrictLower t.1 ∧ IsDiagMat t.2.1 ∧ IsStrictUpper t.2.2 ∧
        infLift M = infLift t.1 * infLift t.2.1 * infLift t.2.2) := by
  have hmul : ∀ Lm D Up : Matrix (Fin n) (Fin n) R,
      infLift Lm * infLift D * infLift Up = infLift (Lm + D + Up) := fun Lm D Up => by
    rw [infLift_mul, infLift_mul]
  refine ⟨hmul, fun M => ?_⟩
  let Lm : Matrix (Fin n) (Fin n) R := fun i j => if j < i then M i j else 0
  let D : Matrix (Fin n) (Fin n) R := fun i j => if i = j then M i j else 0
  let Up : Matrix (Fin n) (Fin n) R := fun i j => if i < j then M i j else 0
  refine ⟨(Lm, D, Up), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i j hij; simp [Lm, not_lt_of_ge hij]
  · intro i j hij; simp [D, hij]
  · intro i j hij; simp [Up, not_lt_of_ge hij]
  · rw [hmul]
    congr 1; ext i j
    change M i j = (if j < i then M i j else 0) + (if i = j then M i j else 0) + (if i < j then M i j else 0)
    rcases lt_trichotomy i j with h | rfl | h
    · simp only [h, h.ne, not_lt_of_gt h, ↓reduceIte, zero_add]
    · simp only [lt_self_iff_false, ↓reduceIte, zero_add, add_zero]
    · simp only [h, h.ne', not_lt_of_gt h, ↓reduceIte, add_zero]
  · rintro ⟨L', D', U'⟩ ⟨hL', hD', hU', heq⟩
    dsimp only at hL' hD' hU' heq
    rw [hmul] at heq
    have hsum : M = L' + D' + U' := infLift_injective heq
    have h1 : L' = Lm := by
      ext i j; have hij := congrArg (fun X => X i j) hsum
      change M i j = L' i j + D' i j + U' i j at hij
      change L' i j = if j < i then M i j else 0
      by_cases hlt : j < i
      · rw [if_pos hlt]
        rw [hD' i j hlt.ne', hU' i j (le_of_lt hlt)] at hij; simpa using hij.symm
      · rw [if_neg hlt]; exact hL' i j (not_lt.mp hlt)
    have h2 : D' = D := by
      ext i j; have hij := congrArg (fun X => X i j) hsum
      change M i j = L' i j + D' i j + U' i j at hij
      change D' i j = if i = j then M i j else 0
      by_cases heqij : i = j
      · subst heqij; rw [if_pos rfl]
        rw [hL' i i le_rfl, hU' i i le_rfl] at hij; simpa using hij.symm
      · rw [if_neg heqij]; exact hD' i j heqij
    have h3 : U' = Up := by
      ext i j; have hij := congrArg (fun X => X i j) hsum
      change M i j = L' i j + D' i j + U' i j at hij
      change U' i j = if i < j then M i j else 0
      by_cases hlt : i < j
      · rw [if_pos hlt]
        rw [hL' i j (le_of_lt hlt), hD' i j hlt.ne] at hij; simpa using hij.symm
      · rw [if_neg hlt]; exact hU' i j (not_lt.mp hlt)
    simp [h1, h2, h3]

/-! ### Part 3: Exact `GL_2` Gauss factorization -/

private lemma part3 (R : Type) [CommRing R] (a : Rˣ) (b c d : R) :
    let M : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![(a : R), b], ![c, d]]
    ∃! t : R × R × R × R,
      M = Matrix.of ![![1, 0], ![t.1, 1]] *
          Matrix.of ![![t.2.1, 0], ![0, t.2.2.1]] *
          Matrix.of ![![1, t.2.2.2], ![0, 1]] := by
  dsimp only
  show ∃! t : R × R × R × R, _
  refine ⟨(c * (a⁻¹ : Rˣ), (a : R), d - c * (a⁻¹ : Rˣ) * b, (a⁻¹ : Rˣ) * b), ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, mul_assoc]
  · rintro ⟨l, d0, d1, u⟩ h
    have h00 := congrArg (fun X => X 0 0) h
    have h01 := congrArg (fun X => X 0 1) h
    have h10 := congrArg (fun X => X 1 0) h
    have h11 := congrArg (fun X => X 1 1) h
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
    have hd0 : d0 = (a : R) := h00.symm
    subst hd0
    have hl : l = c * (a⁻¹ : Rˣ) := by
      calc l = l * ((a : R) * (a⁻¹ : Rˣ)) := by simp
        _ = (l * (a : R)) * (a⁻¹ : Rˣ) := by ring
        _ = c * (a⁻¹ : Rˣ) := by rw [← h10]
    have hu : u = (a⁻¹ : Rˣ) * b := by
      calc u = ((a⁻¹ : Rˣ) * (a : R)) * u := by simp
        _ = (a⁻¹ : Rˣ) * ((a : R) * u) := by ring
        _ = (a⁻¹ : Rˣ) * b := by rw [← h01]
    have hd1 : d1 = d - c * (a⁻¹ : Rˣ) * b := by
      rw [hl, hu] at h11
      have hmid : c * (a⁻¹ : Rˣ) * (a : R) * ((a⁻¹ : Rˣ) * b) = c * (a⁻¹ : Rˣ) * b := by
        rw [mul_assoc (c * (a⁻¹ : Rˣ)), show (a : R) * ((a⁻¹ : Rˣ) * b) = b by rw [← mul_assoc]; simp]
      rw [hmid] at h11
      linear_combination -h11
    simp [hl, hu, hd1]

/-! ### Part 4: Cancellation of `z_1 - z_2` in `k[[z_1, z_2]]` -/

private lemma part4 (k : Type) [CommRing k] (f g : MvPowerSeries (Fin 2) k)
    (h : (MvPowerSeries.X 0 - MvPowerSeries.X 1) * f =
         (MvPowerSeries.X 0 - MvPowerSeries.X 1) * g) : f = g := by
  let q := f - g
  have hq : (MvPowerSeries.X 0 - MvPowerSeries.X 1) * q = 0 := by
    simp [q, mul_sub, h]
  have hrec : ∀ (a b : ℕ),
      MvPowerSeries.coeff (Finsupp.single 0 a + Finsupp.single 1 b) q = 0 := by
    intro a b
    induction b generalizing a with
    | zero =>
      have hc := congrArg (MvPowerSeries.coeff (Finsupp.single 0 (a + 1))) hq
      rw [map_zero, sub_mul, map_sub, MvPowerSeries.X, MvPowerSeries.X,
        MvPowerSeries.coeff_monomial_mul, MvPowerSeries.coeff_monomial_mul] at hc
      have h0 : Finsupp.single (0 : Fin 2) 1 ≤ Finsupp.single (0 : Fin 2) (a + 1) := by
        intro j; fin_cases j <;> simp [show (1 : Fin 2) ≠ 0 by decide]
      have h1 : ¬ Finsupp.single (1 : Fin 2) 1 ≤ Finsupp.single (0 : Fin 2) (a + 1) := by
        intro hle; have := hle 1; simp [show (1 : Fin 2) ≠ 0 by decide] at this
      rw [if_pos h0, if_neg h1, one_mul, sub_zero] at hc
      have hsub : Finsupp.single (0 : Fin 2) (a + 1) - Finsupp.single 0 1 =
          Finsupp.single 0 a + Finsupp.single 1 0 := by
        refine Finsupp.ext fun j => ?_; fin_cases j <;> simp [show (1 : Fin 2) ≠ 0 by decide]
      rwa [hsub] at hc
    | succ b ih =>
      have hc := congrArg (MvPowerSeries.coeff (Finsupp.single 0 (a + 1) + Finsupp.single 1 (b + 1))) hq
      rw [map_zero, sub_mul, map_sub, MvPowerSeries.X, MvPowerSeries.X,
        MvPowerSeries.coeff_monomial_mul, MvPowerSeries.coeff_monomial_mul] at hc
      have h0 : Finsupp.single (0 : Fin 2) 1 ≤ Finsupp.single (0 : Fin 2) (a + 1) + Finsupp.single 1 (b + 1) := by
        intro j; fin_cases j <;> simp [show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide]
      have h1 : Finsupp.single (1 : Fin 2) 1 ≤ Finsupp.single (0 : Fin 2) (a + 1) + Finsupp.single 1 (b + 1) := by
        intro j; fin_cases j <;> simp [show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide]
      rw [if_pos h0, if_pos h1, one_mul, one_mul] at hc
      have hs0 : Finsupp.single (0 : Fin 2) (a + 1) + Finsupp.single 1 (b + 1) - Finsupp.single 0 1 =
          Finsupp.single 0 a + Finsupp.single 1 (b + 1) := by
        refine Finsupp.ext fun j => ?_; fin_cases j <;> simp [show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide]
      have hs1 : Finsupp.single (0 : Fin 2) (a + 1) + Finsupp.single 1 (b + 1) - Finsupp.single 1 1 =
          Finsupp.single 0 (a + 1) + Finsupp.single 1 b := by
        refine Finsupp.ext fun j => ?_; fin_cases j <;> simp [show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide]
      rw [hs0, hs1, ih (a + 1), sub_zero] at hc
      exact hc
  have hq0 : q = 0 := by
    ext m
    have hm : m = Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) := by
      refine Finsupp.ext fun j => ?_; fin_cases j <;> simp [show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide]
    rw [hm, hrec (m 0) (m 1), map_zero]
  exact sub_eq_zero.mp hq0

/-! ### Part 5: Bilateral formal delta series -/

private lemma part5 (k : Type) [CommRing k] [Nontrivial k] :
    formalDelta k ≠ 0 ∧
    ∀ m n : ℤ, formalDelta k (m - 1, n) - formalDelta k (m, n - 1) = 0 := by
  refine ⟨fun h => ?_, fun m n => ?_⟩
  · have h0 := congrFun h (0, 0)
    simp [formalDelta] at h0
  · simp only [formalDelta]
    rw [show m - 1 + n = m + (n - 1) by omega, sub_self]

end OMAMo121033Proof

theorem OMA.solution : type_of% @OMA.S_mo_121033.main :=
  ⟨OMAMo121033Proof.part1,
   OMAMo121033Proof.part2,
   OMAMo121033Proof.part3,
   OMAMo121033Proof.part4,
   OMAMo121033Proof.part5⟩
