import OMAStatements.S_mo_248103

open OMA.S_mo_248103
open scoped BigOperators
namespace OMA.P_mo_248103
variable {E : Type} [Fintype E] {d : E → ℕ}

noncomputable def configPerm (p : Equiv.Perm (Slot d)) : Equiv.Perm (Configuration d) :=
  { toFun := fun x => x ∘ p
    invFun := fun x => x ∘ p.symm
    left_inv := by intro x; funext k; simp [Function.comp_def]
    right_inv := by intro x; funext k; simp [Function.comp_def] }

lemma diag_perm (g : Matrix (Fin 2) (Fin 2) ℂ) (ψ : State d)
    (p : Equiv.Perm (Slot d)) (c : Configuration d) :
    diagonal g ψ (c ∘ p) = diagonal g (fun x => ψ (x ∘ p)) c := by
  classical
  change (∑ x : Configuration d, (∏ k : Slot d, g (c (p k)) (x k)) * ψ x) =
    ∑ x : Configuration d, (∏ k : Slot d, g (c k) (x k)) * ψ (x ∘ p)
  apply Fintype.sum_equiv (configPerm p).symm
  intro x
  change (∏ k : Slot d, g (c (p k)) (x k)) * ψ x =
    (∏ k : Slot d, g (c k) (x (p.symm k))) * ψ ((x ∘ p.symm) ∘ p)
  have hx : (x ∘ p.symm) ∘ p = x := by funext k; simp [Function.comp_def]
  rw [hx]
  congr 1
  apply Fintype.prod_equiv p
  intro k
  simp

lemma exchange_apply (s : Finset E) (ψ : State d) (c : Configuration d) :
    by
      classical
      exact exchange s ψ c = ψ c + ∑ i : Slot d, ∑ j : Slot d,
        if i.1 ∈ s ∧ j.1 ∈ s then ψ (c ∘ Equiv.swap i j) - ψ c else 0 := by
  classical
  simp only [exchange, Pi.add_apply, Finset.sum_apply, ite_apply, Pi.sub_apply, Pi.zero_apply]

lemma swap_comm [DecidableEq (Slot d)] (p : Equiv.Perm (Slot d)) (i j : Slot d) :
    (p : Slot d → Slot d) ∘ Equiv.swap i j = Equiv.swap (p i) (p j) ∘ p := by
  funext k
  have h := congrArg (fun e : Equiv.Perm (Slot d) => e (p k))
    (Equiv.symm_trans_swap_trans i j p)
  simpa only [Equiv.trans_apply, Equiv.symm_apply_apply, Function.comp_apply] using h

lemma exch_sym (ψ : State d) (s : Finset E) (h : EdgeSymmetric ψ) :
    EdgeSymmetric (exchange s ψ) := by
  classical
  intro p hp c
  rw [exchange_apply, exchange_apply, h p hp c]
  congr 1
  apply Fintype.sum_equiv p
  intro i
  apply Fintype.sum_equiv p
  intro j
  simp only [hp i, hp j]
  have he : (c ∘ p) ∘ Equiv.swap i j = (c ∘ Equiv.swap (p i) (p j)) ∘ p := by
    simp only [Function.comp_assoc]
    rw [swap_comm p i j]
  rw [he, h p hp]

lemma diag_exchange (ψ : State d) (g : Matrix (Fin 2) (Fin 2) ℂ) (s : Finset E) :
    diagonal g (exchange s ψ) = exchange s (diagonal g ψ) := by
  classical
  unfold exchange
  simp only [map_add, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  split_ifs
  · rw [map_sub]
    congr 1
    funext c
    exact (diag_perm g ψ (Equiv.swap i j) c).symm
  · exact map_zero _

lemma cross (s : Finset E) (i j : Slot d) (h : i.1 ≠ j.1)
    (hi : i.1 ∈ s) (hj : j.1 ∈ s) :
    ∃ (ψ : State d) (c : Configuration d),
      EdgeSymmetric ψ ∧ ψ c = 0 ∧ exchange s ψ c ≠ 0 := by
  classical
  let a : Configuration d → ℕ := fun x => if ∃ k : Slot d, k.1 = i.1 ∧ x k = 1 then 1 else 0
  let ψ : State d := fun x => (a x : ℂ)
  let c : Configuration d := fun k => if k.1 = i.1 then 0 else 1
  have ha : a c = 0 := by
    simp [a, c]
  refine ⟨ψ, c, ?_, by simp [ψ, ha], ?_⟩
  · intro p hp x
    have he : (∃ k : Slot d, k.1 = i.1 ∧ (x ∘ p) k = 1) ↔
        ∃ k : Slot d, k.1 = i.1 ∧ x k = 1 := by
      constructor
      · rintro ⟨k, hk, hx⟩
        exact ⟨p k, (hp k).trans hk, hx⟩
      · rintro ⟨k, hk, hx⟩
        refine ⟨p.symm k, ?_, by simpa [Function.comp_def] using hx⟩
        have hh := hp (p.symm k)
        rw [Equiv.apply_symm_apply] at hh
        exact hh.symm.trans hk
    simp only [ψ, a, he]
  · have hb : a (c ∘ Equiv.swap i j) = 1 := by
      simp only [a]
      rw [if_pos]
      exact ⟨i, rfl, by simp [c, Function.comp_def, Ne.symm h]⟩
    rw [exchange_apply]
    simp only [ψ, ha, Nat.cast_zero, sub_zero, zero_add]
    let b : Slot d → Slot d → ℕ := fun k l =>
      if k.1 ∈ s ∧ l.1 ∈ s then a (c ∘ Equiv.swap k l) else 0
    have hcast : (∑ k : Slot d, ∑ l : Slot d, (if k.1 ∈ s ∧ l.1 ∈ s then
        (a (c ∘ Equiv.swap k l) : ℂ) else 0)) = ((∑ k, ∑ l, b k l : ℕ) : ℂ) := by
      push_cast
      apply Finset.sum_congr rfl
      intro k hk
      apply Finset.sum_congr rfl
      intro l hl
      by_cases hh : k.1 ∈ s ∧ l.1 ∈ s <;> simp [b, hh]
    rw [hcast]
    have hle : 1 ≤ ∑ k : Slot d, ∑ l : Slot d, b k l := by
      calc
        1 = b i j := by simp [b, hi, hj, hb]
        _ ≤ ∑ l : Slot d, b i l := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        _ ≤ _ := Finset.single_le_sum (f := fun k : Slot d => ∑ l : Slot d, b k l) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact_mod_cast (show (∑ k : Slot d, ∑ l : Slot d, b k l) ≠ 0 by omega)

lemma full_ex (ψ : State d) (h : FullySymmetric ψ) (s : Finset E) : exchange s ψ = ψ := by
  classical
  funext c
  rw [exchange_apply]
  unfold FullySymmetric at h
  simp [h]

end OMA.P_mo_248103
open OMA.P_mo_248103

theorem OMA.solution : type_of% @OMA.S_mo_248103.main := by
  classical
  intro E V F _ _ _ d star face hcard
  refine ⟨?_, exch_sym, diag_exchange, ?_, cross, ?_, ?_⟩
  · intro ψ g h p hp c
    rw [diag_perm]
    have he : (fun x => ψ (x ∘ p)) = ψ := funext (h p hp)
    rw [he]
  · intro ψ g
    simp only [hamiltonian, map_sub, map_sum, diag_exchange]
  · refine ⟨fun _ => 1, ?_, fun _ _ => rfl⟩
    intro h
    have hh := congrFun h (fun _ => 0)
    norm_num at hh
  · intro ψ h
    refine ⟨fun v => full_ex ψ h _, fun p => congrArg Neg.neg (full_ex ψ h _), ?_⟩
    simp only [hamiltonian, full_ex ψ h, Finset.sum_const, Finset.card_univ]
    rw [hcard]
    push_cast
    rw [← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ, ← sub_smul]
    congr 1
    ring
