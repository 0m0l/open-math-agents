import OMAStatements.S_mo_248103

open OMA.S_mo_248103
open scoped BigOperators

namespace OMA.P_mo_248103

variable {E : Type*} {d : E → ℕ} [Fintype E]

private def configurationPerm (p : Equiv.Perm (Slot d)) : Equiv.Perm (Configuration d) where
  toFun x := x ∘ p
  invFun x := x ∘ p.symm
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

private theorem diagonal_perm (g : Matrix (Fin 2) (Fin 2) ℂ) (p : Equiv.Perm (Slot d))
    (ψ : State d) (c : Configuration d) :
    diagonal g (fun x => ψ (x ∘ p)) c = diagonal g ψ (c ∘ p) := by
  classical
  change (∑ x : Configuration d, (∏ i : Slot d, g (c i) (x i)) * ψ (x ∘ p)) =
    ∑ x : Configuration d, (∏ i : Slot d, g ((c ∘ p) i) (x i)) * ψ x
  refine Fintype.sum_equiv (configurationPerm p) _ _ ?_
  intro x
  change (∏ i : Slot d, g (c i) (x i)) * ψ (x ∘ p) =
    (∏ i : Slot d, g (c (p i)) (x (p i))) * ψ (x ∘ p)
  congr 1
  exact Fintype.prod_equiv p.symm _ _ (fun i => by simp)

private theorem diagonal_symmetric (g : Matrix (Fin 2) (Fin 2) ℂ) (ψ : State d)
    (hψ : EdgeSymmetric ψ) : EdgeSymmetric (diagonal g ψ) := by
  intro p hp c
  rw [← diagonal_perm g p ψ c, show (fun x => ψ (x ∘ p)) = ψ from funext (hψ p hp)]

omit [Fintype E] in
private theorem swap_naturality [DecidableEq (Slot d)] (p : Equiv.Perm (Slot d)) (i j : Slot d)
    (c : Configuration d) :
    (c ∘ p) ∘ Equiv.swap i j = (c ∘ Equiv.swap (p i) (p j)) ∘ p := by
  funext k
  by_cases hi : k = i
  · subst k
    simp
  by_cases hj : k = j
  · subst k
    simp
  simp [Equiv.swap_apply_of_ne_of_ne hi hj,
    Equiv.swap_apply_of_ne_of_ne (p.injective.ne hi) (p.injective.ne hj)]

private theorem exchange_symmetric (s : Finset E) (ψ : State d) (hψ : EdgeSymmetric ψ) :
    EdgeSymmetric (exchange s ψ) := by
  classical
  intro p hp c
  unfold exchange
  simp only [Pi.add_apply, Finset.sum_apply]
  rw [hψ p hp c]
  congr 1
  refine Fintype.sum_equiv p _ _ ?_
  intro i
  refine Fintype.sum_equiv p _ _ ?_
  intro j
  by_cases h : i.1 ∈ s ∧ j.1 ∈ s
  · have h' : (p i).1 ∈ s ∧ (p j).1 ∈ s := by simpa only [hp] using h
    simp only [if_pos h, if_pos h', Pi.sub_apply, swap_naturality p i j c, hψ p hp]
  · have h' : ¬ ((p i).1 ∈ s ∧ (p j).1 ∈ s) := by simpa only [hp] using h
    simp only [if_neg h, if_neg h', Pi.zero_apply]

private theorem diagonal_exchange (s : Finset E) (g : Matrix (Fin 2) (Fin 2) ℂ)
    (ψ : State d) : diagonal g (exchange s ψ) = exchange s (diagonal g ψ) := by
  classical
  unfold exchange
  simp only [map_add, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i.1 ∈ s ∧ j.1 ∈ s
  · simp only [if_pos h, map_sub]
    rw [show diagonal g (fun c => ψ (c ∘ Equiv.swap i j)) =
      (fun c => diagonal g ψ (c ∘ Equiv.swap i j)) from funext (diagonal_perm g _ ψ)]
  · simp [h]

private theorem exchange_fixed (s : Finset E) (ψ : State d) (hψ : FullySymmetric ψ) :
    exchange s ψ = ψ := by
  classical
  funext c
  unfold exchange
  simp only [Pi.add_apply, Finset.sum_apply]
  suffices h : (∑ i : Slot d, ∑ j : Slot d,
      (if i.1 ∈ s ∧ j.1 ∈ s then (fun x => ψ (x ∘ Equiv.swap i j)) - ψ else 0) c) = 0 by
    rw [h, add_zero]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  by_cases h : i.1 ∈ s ∧ j.1 ∈ s
  · simp only [if_pos h, Pi.sub_apply, hψ (Equiv.swap i j) c, sub_self]
  · simp only [if_neg h, Pi.zero_apply]

private theorem exchange_non_scalar (s : Finset E) (i j : Slot d) (hij : i.1 ≠ j.1)
    (hi : i.1 ∈ s) (hj : j.1 ∈ s) :
    ∃ (ψ : State d) (c : Configuration d), EdgeSymmetric ψ ∧ ψ c = 0 ∧ exchange s ψ c ≠ 0 := by
  classical
  let base : Configuration d := fun k => if k.1 = j.1 then 1 else 0
  let ψ : State d := fun x => if x = base then 1 else 0
  let q := base ∘ Equiv.swap i j
  have hq : q ≠ base := by
    intro h
    have he := congrFun h i
    simp [q, base, hij] at he
  have hψq : ψ q = 0 := if_neg hq
  refine ⟨ψ, q, ?_, hψq, ?_⟩
  · intro p hp x
    have hbase (k : Slot d) : base (p k) = base k := by simp [base, hp]
    have hx : x ∘ p = base ↔ x = base := by
      constructor
      · intro hx
        funext k
        calc
          x k = (x ∘ p) (p.symm k) := by simp
          _ = base (p.symm k) := congrFun hx _
          _ = base k := by simpa using (hbase (p.symm k)).symm
      · intro hx
        rw [hx]
        exact funext hbase
    simp only [ψ, hx]
  · let w (a b : Slot d) : ℕ :=
      if (a.1 ∈ s ∧ b.1 ∈ s) ∧ q ∘ Equiv.swap a b = base then 1 else 0
    have hcount : exchange s ψ q = ((∑ a : Slot d, ∑ b : Slot d, w a b : ℕ) : ℂ) := by
      unfold exchange
      simp only [Pi.add_apply, Finset.sum_apply, hψq, zero_add, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      by_cases hab : a.1 ∈ s ∧ b.1 ∈ s <;>
        by_cases hswap : q ∘ Equiv.swap a b = base <;> simp [hab, hswap, ψ, w, hq]
    have hswap : q ∘ Equiv.swap i j = base := by
      funext k
      simp [q]
    have hw : w i j = 1 := by simp [w, hi, hj, hswap]
    have hone : 1 ≤ (∑ a : Slot d, ∑ b : Slot d, w a b) := calc
      1 = w i j := hw.symm
      _ ≤ ∑ b : Slot d, w i b := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      _ ≤ ∑ a : Slot d, ∑ b : Slot d, w a b :=
        Finset.single_le_sum (f := fun a => ∑ b : Slot d, w a b)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [hcount]
    exact_mod_cast (by omega : (∑ a : Slot d, ∑ b : Slot d, w a b) ≠ 0)

private theorem symmetric_exists : ∃ ψ : State d, ψ ≠ 0 ∧ FullySymmetric ψ := by
  classical
  let ψ : State d := fun c => if ∀ i, c i = 0 then 1 else 0
  refine ⟨ψ, ?_, ?_⟩
  · intro h
    have h0 := congrFun h (fun _ => 0)
    simp [ψ] at h0
  · intro p c
    have h : (∀ i, (c ∘ p) i = 0) ↔ ∀ i, c i = 0 := by
      constructor
      · intro hp i
        simpa using hp (p.symm i)
      · intro hc i
        exact hc (p i)
    simp only [ψ, h]

end OMA.P_mo_248103

open OMA.P_mo_248103 in
theorem OMA.solution : type_of% @OMA.S_mo_248103.main := by
  classical
  intro E V F _ _ _ d star face hquad
  refine ⟨fun ψ g => diagonal_symmetric g ψ, fun ψ s => exchange_symmetric s ψ,
    fun ψ g s => diagonal_exchange s g ψ, ?_, exchange_non_scalar, symmetric_exists, ?_⟩
  · intro ψ g
    simp only [hamiltonian, map_sub, map_sum, diagonal_exchange]
  intro ψ hψ
  have hstar (v : V) := exchange_fixed (star v) ψ hψ
  have hface (p : F) := exchange_fixed (face p) ψ hψ
  refine ⟨hstar, fun p => congrArg Neg.neg (hface p), ?_⟩
  have hcard : (Fintype.card E : ℂ) = 2 * Fintype.card F := by exact_mod_cast hquad
  funext c
  simp only [hamiltonian, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply]
  simp only [hstar, hface, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, smul_eq_mul]
  rw [hcard]
  ring
