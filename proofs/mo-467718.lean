import OMAStatements.S_mo_467718
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace OMA.S_mo_467718

private theorem add_self_K (x : K) : x + x = 0 := by
  rw [← two_mul, show (2 : K) = 0 by decide, zero_mul]

private def epsilonCycles {V : Type} [AddCommGroup V] [Module K V]
    (T : V →ₗ[K] V) : LinearMap.ker (epsilonMatrix T) ≃ₗ[K] LinearMap.ker T × V where
  toFun x :=
    (⟨x.val.1, congrArg Prod.snd (LinearMap.mem_ker.mp x.property)⟩, x.val.2)
  invFun x := ⟨(x.1.val, x.2), by
    apply LinearMap.mem_ker.mpr
    change (0, T x.1.val) = (0, 0)
    rw [LinearMap.mem_ker.mp x.1.property]⟩
  left_inv x := by
    apply Subtype.ext
    rfl
  right_inv x := rfl
  map_add' x y := rfl
  map_smul' c x := rfl

private theorem epsilon_homology {V : Type} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (T : V →ₗ[K] V) :
    homologyDim (epsilonMatrix T) = 2 * Module.finrank K (LinearMap.ker T) := by
  have hr := (epsilonMatrix T).finrank_range_add_finrank_ker
  have hk := (epsilonCycles T).finrank_eq
  have hle : LinearMap.range (epsilonMatrix T) ≤ LinearMap.ker (epsilonMatrix T) := by
    rintro x ⟨v, rfl⟩
    apply LinearMap.mem_ker.mpr
    change (0, T 0) = (0, 0)
    rw [map_zero]
  have hq := ((LinearMap.range (epsilonMatrix T)).comap
    (LinearMap.ker (epsilonMatrix T)).subtype).finrank_quotient_add_finrank
  rw [(Submodule.comapSubtypeEquivOfLe hle).finrank_eq] at hq
  rw [Module.finrank_prod] at hr hk
  unfold homologyDim
  omega

private def firstRow {n : ℕ} (hn : 0 < n) :
    LinearMap.ker (grid n) →ₗ[K] (Fin n → K) where
  toFun x := x.val ⟨0, hn⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem grid_cycle_of_first_row_zero {n : ℕ} (hn : 0 < n)
    (x : LinearMap.ker (grid n)) (hx : firstRow hn x = 0) :
    x = 0 := by
  have rows : ∀ (j : ℕ) (hj : j < n) (b : Fin n), x.val ⟨j, hj⟩ b = 0 := by
    intro j
    induction j with
    | zero =>
      intro hj b
      exact congrFun hx b
    | succ j ih =>
      intro hj b
      have hp : j < n := by omega
      have hrow : x.val ⟨j, hp⟩ = 0 := funext (ih hp)
      have hd := congrFun (congrFun (LinearMap.mem_ker.mp x.property) ⟨j, hp⟩) b
      change next (fun c => x.val c b) ⟨j, hp⟩ + next (x.val ⟨j, hp⟩) b = 0 at hd
      rw [hrow] at hd
      have hz : next (0 : Fin n → K) b = 0 := by
        unfold next
        split <;> rfl
      simpa [next, hj, hz] using hd
  apply Subtype.ext
  funext a b
  exact rows a.val a.isLt b

private def prolong {n : ℕ} (f : Fin n → K) (d : ℕ) : K :=
  if h : d < n then f ⟨d, h⟩ else 0

private theorem next_prolong {n : ℕ} (f : Fin n → K) (a : Fin n) (b : ℕ) :
    next (fun c => prolong f (c.val + b)) a = prolong f (a.val + b + 1) := by
  by_cases h : a.val + 1 < n
  · have he : a.val + 1 + b = a.val + b + 1 := by omega
    simp [next, h, he]
  · have hb : ¬a.val + b + 1 < n := by omega
    simp [next, prolong, h, hb]

private theorem grid_kernel (n : ℕ) (hn : 0 < n) :
    Module.finrank K (LinearMap.ker (grid n)) = n := by
  have hi : Function.Injective (firstRow hn) := by
    intro x y h
    apply sub_eq_zero.mp
    apply grid_cycle_of_first_row_zero hn
    rw [map_sub, h, sub_self]
  have hs : Function.Surjective (firstRow hn) := by
    intro f
    refine ⟨⟨fun a b => prolong f (a.val + b.val), ?_⟩, ?_⟩
    · apply LinearMap.mem_ker.mpr
      funext a b
      change next (fun c => prolong f (c.val + b.val)) a +
        next (fun c => prolong f (a.val + c.val)) b = 0
      conv in prolong f (a.val + _) => rw [Nat.add_comm a.val]
      rw [next_prolong, next_prolong, Nat.add_comm b.val a.val, add_self_K]
    · funext a
      change prolong f (0 + a.val) = f a
      simp [prolong, a.isLt]
  simpa using (LinearEquiv.ofBijective (firstRow hn) ⟨hi, hs⟩).finrank_eq

private def periodicCycles {n : ℕ} (hn : 0 < n) :
    LinearMap.ker (periodic n) ≃ₗ[K] (Fin n → K) × K where
  toFun x := (fun a => (x.val a).1, (x.val ⟨0, hn⟩).2)
  invFun x := ⟨fun a => (x.1 a, if a.val = 0 then x.2 else x.1 a), by
    apply LinearMap.mem_ker.mpr
    funext a
    let f : Fin n → K := fun c => x.1 c + (if c.val = 0 then x.2 else x.1 c)
    change (next f a, next f a) = (0, 0)
    have hz : next f a = 0 := by
      by_cases h : a.val + 1 < n
      · simp [next, h, f, add_self_K]
      · simp [next, h]
    rw [hz]⟩
  left_inv x := by
    apply Subtype.ext
    funext a
    change ((x.val a).1,
        if a.val = 0 then (x.val ⟨0, hn⟩).2 else (x.val a).1) = x.val a
    apply Prod.ext
    · rfl
    · change (if a.val = 0 then (x.val ⟨0, hn⟩).2 else (x.val a).1) = (x.val a).2
      split
      · rename_i ha
        have he : a = ⟨0, hn⟩ := Fin.ext ha
        rw [he]
      · rename_i ha
        let b : Fin n := ⟨a.val - 1, by omega⟩
        have hb : b.val + 1 = a.val := by dsimp [b]; omega
        have hbn : b.val + 1 < n := hb ▸ a.isLt
        have hba : (⟨b.val + 1, hbn⟩ : Fin n) = a := Fin.ext hb
        have hz := congrArg Prod.fst
          (congrFun (LinearMap.mem_ker.mp x.property) b)
        change next (fun c => (x.val c).1 + (x.val c).2) b = 0 at hz
        unfold next at hz
        rw [dif_pos hbn, hba] at hz
        have hh := congrArg (fun z : K => (x.val a).1 + z) hz
        simpa only [← add_assoc, add_self_K, zero_add, add_zero] using hh.symm
  right_inv x := by
    apply Prod.ext
    · rfl
    · change (if (0 : ℕ) = 0 then x.2 else x.1 ⟨0, hn⟩) = x.2
      simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem periodic_kernel (n : ℕ) (hn : 0 < n) :
    Module.finrank K (LinearMap.ker (periodic n)) = n + 1 := by
  simpa [Module.finrank_prod, Module.finrank_pi] using (periodicCycles hn).finrank_eq

end OMA.S_mo_467718

open OMA.S_mo_467718

theorem OMA.solution : type_of% @OMA.S_mo_467718.main := by
  have bounds (i : ℕ) (hi : 1 ≤ i) :
      ordinaryHomology i = 4 * i ∧ periodicHomology i = 4 * i + 2 := by
    unfold ordinaryHomology periodicHomology
    rw [epsilon_homology, epsilon_homology]
    have hg := grid_kernel (2 * i) (by omega)
    have hp := periodic_kernel (2 * i) (by omega)
    omega
  refine ⟨bounds, ?_⟩
  intro A B N
  let i := A + B + N + 2
  have hi : 1 ≤ i := by dsimp [i]; omega
  refine ⟨i, by dsimp [i]; omega, ?_⟩
  obtain ⟨hg, hp⟩ := bounds i hi
  have hmul := Nat.mul_le_mul_left i (show 4 * i ≤ periodicHomology i by omega)
  have hA : A + 5 ≤ 4 * i := by dsimp [i]; omega
  have hB : B < i := by dsimp [i]; omega
  have hgap := Nat.mul_le_mul_left i hA
  nlinarith only [hg, hmul, hgap, hB]
