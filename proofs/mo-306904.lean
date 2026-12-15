import OMAStatements.S_mo_306904
import Mathlib


open Equiv Equiv.Perm

namespace T306

abbrev Cyc {m : ℕ} (σ : Perm (Fin m)) := Quotient (SameCycle.setoid σ)

lemma sc_one {α : Type*} (σ : Perm α) (a : α) : SameCycle σ a (σ a) := ⟨1, by simp⟩

lemma fwd {n : ℕ} {σ : Perm (Fin (n + 1))} {τ : Perm (Fin n)}
    (hstep : ∀ x, SameCycle σ x.succ (τ x).succ) {i j : Fin n} (h : SameCycle τ i j) :
    SameCycle σ i.succ j.succ := by
  have key : ∀ k : ℕ, SameCycle σ i.succ ((τ ^ k) i).succ := by
    intro k
    induction k with
    | zero => exact SameCycle.refl _ _
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply]
      exact ih.trans (hstep _)
  obtain ⟨k, -, rfl⟩ := h.exists_pow_eq'
  exact key k

lemma bwd {n : ℕ} {σ : Perm (Fin (n + 1))} {τ : Perm (Fin n)} (r : Fin (n + 1) → Fin n)
    (hr : ∀ x : Fin n, r x.succ = x)
    (hstep : ∀ y, SameCycle τ (r y) (r (σ y))) {i j : Fin n}
    (h : SameCycle σ i.succ j.succ) : SameCycle τ i j := by
  obtain ⟨k, -, hk⟩ := h.exists_pow_eq'
  have key : ∀ k : ℕ, SameCycle τ (r i.succ) (r ((σ ^ k) i.succ)) := by
    intro k
    induction k with
    | zero => exact SameCycle.refl _ _
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply]
      exact ih.trans (hstep _)
  have := key k
  rwa [hk, hr, hr] at this

lemma fixed_zero {n : ℕ} {σ : Perm (Fin (n + 1))} (h0 : σ 0 = 0) {y : Fin (n + 1)}
    (h : SameCycle σ 0 y) : y = 0 := by
  obtain ⟨k, hk⟩ := h
  rw [← hk]
  exact zpow_apply_eq_self_of_apply_eq_self h0 k

noncomputable def phi {n : ℕ} (σ : Perm (Fin (n + 1))) (τ : Perm (Fin n))
    (hstep : ∀ x, SameCycle σ x.succ (τ x).succ) : Cyc τ → Cyc σ :=
  Quotient.map Fin.succ (fun _ _ h => fwd hstep h)

lemma phi_mk {n : ℕ} (σ : Perm (Fin (n + 1))) (τ : Perm (Fin n))
    (hstep : ∀ x, SameCycle σ x.succ (τ x).succ) (i : Fin n) :
    phi σ τ hstep (Quotient.mk _ i) = Quotient.mk _ i.succ := rfl

lemma phi_inj {n : ℕ} (σ : Perm (Fin (n + 1))) (τ : Perm (Fin n))
    (hstep : ∀ x, SameCycle σ x.succ (τ x).succ)
    (hb : ∀ i j : Fin n, SameCycle σ i.succ j.succ → SameCycle τ i j) :
    Function.Injective (phi σ τ hstep) := by
  intro a b hab
  induction a using Quotient.inductionOn
  induction b using Quotient.inductionOn
  rw [phi_mk, phi_mk] at hab
  exact Quotient.sound (hb _ _ (Quotient.exact hab))

/-- cycles of decomposeFin.symm (succ q, τ) -/
lemma card_succ {n : ℕ} (q : Fin n) (τ : Perm (Fin n)) :
    Nat.card (Cyc (decomposeFin.symm (q.succ, τ))) = Nat.card (Cyc τ) := by
  set σ : Perm (Fin (n + 1)) := decomposeFin.symm (q.succ, τ) with hσ
  have h0 : σ 0 = q.succ := by simp [hσ]
  have hs : ∀ x, σ x.succ = if τ x = q then 0 else (τ x).succ := by
    intro x
    rw [hσ, decomposeFin_symm_apply_succ]
    split_ifs with h
    · rw [h, swap_apply_right]
    · exact swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (fun h' => h (Fin.succ_injective _ h'))
  have hstep : ∀ x, SameCycle σ x.succ (τ x).succ := by
    intro x
    by_cases hx : τ x = q
    · have e1 : σ x.succ = 0 := by rw [hs, if_pos hx]
      have := (sc_one σ x.succ).trans (sc_one σ (σ x.succ))
      rwa [e1, h0, ← hx] at this
    · have e1 : σ x.succ = (τ x).succ := by rw [hs, if_neg hx]
      have := sc_one σ x.succ
      rwa [e1] at this
  let r : Fin (n + 1) → Fin n := fun y => Fin.cases q id y
  have hr : ∀ x : Fin n, r x.succ = x := fun x => rfl
  have hb : ∀ y, SameCycle τ (r y) (r (σ y)) := by
    intro y
    refine Fin.cases ?_ (fun x => ?_) y
    · rw [h0, hr]
      exact SameCycle.refl _ _
    · rw [hs, hr]
      split_ifs with hx
      · show τ.SameCycle x q
        rw [← hx]
        exact sc_one τ x
      · rw [hr]
        exact sc_one τ x
  have hinj := phi_inj σ τ hstep (fun i j h => bwd r hr hb h)
  have hsurj : Function.Surjective (phi σ τ hstep) := by
    intro c
    induction c using Quotient.inductionOn with
    | h y =>
      refine Fin.cases ?_ (fun x => ?_) y
      · refine ⟨Quotient.mk _ q, ?_⟩
        rw [phi_mk]
        apply Quotient.sound
        have := (sc_one σ 0)
        rw [h0] at this
        exact this.symm
      · exact ⟨Quotient.mk _ x, rfl⟩
  exact (Nat.card_eq_of_bijective _ ⟨hinj, hsurj⟩).symm

lemma card_zero {n : ℕ} (τ : Perm (Fin n)) :
    Nat.card (Cyc (decomposeFin.symm (0, τ))) = Nat.card (Cyc τ) + 1 := by
  set σ : Perm (Fin (n + 1)) := decomposeFin.symm (0, τ) with hσ
  have h0 : σ 0 = 0 := by simp [hσ]
  have hs : ∀ x, σ x.succ = (τ x).succ := by
    intro x
    rw [hσ, decomposeFin_symm_apply_succ, swap_self, Equiv.refl_apply]
  have hstep : ∀ x, SameCycle σ x.succ (τ x).succ := by
    intro x
    have := sc_one σ x.succ
    rwa [hs] at this
  have hb : ∀ i j : Fin n, SameCycle σ i.succ j.succ → SameCycle τ i j := by
    intro i j h
    let r : Fin (n + 1) → Fin n := fun y => Fin.cases i id y
    refine bwd r (fun x => rfl) (fun y => ?_) h
    refine Fin.cases ?_ (fun x => ?_) y
    · rw [h0]
    · rw [hs]
      exact sc_one τ x
  have hinj := phi_inj σ τ hstep hb
  let psi : Option (Cyc τ) → Cyc σ := fun o => Option.elim o (Quotient.mk _ 0) (phi σ τ hstep)
  have hne : ∀ c, phi σ τ hstep c ≠ Quotient.mk _ 0 := by
    intro c
    induction c using Quotient.inductionOn with
    | h i =>
      rw [phi_mk]
      intro h
      have h2 := fixed_zero h0 (Quotient.exact h).symm
      exact Fin.succ_ne_zero _ h2
  have hbij : Function.Bijective psi := by
    constructor
    · intro a b hab
      cases a with
      | none =>
        cases b with
        | none => rfl
        | some b => exact absurd hab.symm (hne b)
      | some a =>
        cases b with
        | none => exact absurd hab (hne a)
        | some b => exact congrArg some (hinj hab)
    · intro c
      induction c using Quotient.inductionOn with
      | h y =>
        refine Fin.cases ?_ (fun x => ?_) y
        · exact ⟨none, rfl⟩
        · exact ⟨some (Quotient.mk _ x), rfl⟩
  rw [← Nat.card_eq_of_bijective psi hbij, Nat.card_congr (Equiv.optionEquivSumPUnit.{0, 0} (Cyc τ)), Nat.card_sum]
  simp

lemma sum_cycles (n : ℕ) (z : ℝ) :
    ∑ σ : Perm (Fin n), z ^ Nat.card (Cyc σ) = ∏ i : Fin n, (z + (i : ℕ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (decomposeFin (n := n)).symm.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_succ,
      Fin.prod_univ_castSucc]
    simp only [card_zero, card_succ, pow_succ, ← Finset.sum_mul, ih]
    simp only [Fin.val_castSucc, Fin.val_last, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring


open OMA.S_mo_306904

lemma card_merged {m : ℕ} (a : Fin m → ℕ) (σ : Perm (Fin m)) :
    (mergedParts a σ).card = Nat.card (Cyc σ) := by
  unfold mergedParts
  simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_eq_nat_card]

lemma merged_pos {m : ℕ} (a : Fin m → ℕ) (ha : ∀ i, 0 < a i) (σ : Perm (Fin m)) :
    ∀ x ∈ mergedParts a σ, 0 < x := by
  intro x hx
  unfold mergedParts at hx
  simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and] at hx
  obtain ⟨c, rfl⟩ := hx
  induction c using Quotient.inductionOn with
  | h i0 =>
    exact Finset.sum_pos' (fun i _ => Nat.zero_le _) ⟨i0, Finset.mem_univ _, by simp [ha i0]⟩

lemma merged_sum {m : ℕ} (a : Fin m → ℕ) (σ : Perm (Fin m)) :
    (mergedParts a σ).sum = ∑ i, a i := by
  unfold mergedParts
  rw [← Finset.sum_eq_multiset_sum, Finset.sum_comm]
  simp [Finset.sum_ite_eq]

noncomputable def mp {m : ℕ} (a : Fin m → ℕ) (ha : ∀ i, 0 < a i) (σ : Perm (Fin m)) :
    Nat.Partition (∑ i, a i) where
  parts := mergedParts a σ
  parts_pos := fun hx => merged_pos a ha σ _ hx
  parts_sum := merged_sum a σ

theorem final : ∀ (m : ℕ) (a : Fin m → ℕ), (∀ i, 0 < a i) → ∀ (z : ℝ), 0 < z →
    (∑ b : Nat.Partition (∑ i, a i), |coefficient a b.parts| * z ^ b.parts.card) =
      (∏ i : Fin m, (z + i.val)) / labelingFactor a := by
  intro m a ha z _
  classical
  have hL : (0:ℝ) < labelingFactor a := by
    unfold labelingFactor
    exact_mod_cast Finset.prod_pos (fun j _ => Nat.factorial_pos _)
  have habs : ∀ b : Nat.Partition (∑ i, a i), |coefficient a b.parts| =
      (∑ σ : Perm (Fin m), if mergedParts a σ = b.parts then (1:ℝ) else 0) / labelingFactor a := by
    intro b
    unfold coefficient
    rw [abs_div, abs_of_pos hL]
    congr 1
    have key : ∀ σ : Perm (Fin m), ∀ [Decidable (mergedParts a σ = b.parts)],
        (if mergedParts a σ = b.parts then (-1:ℝ) ^ (m - Nat.card (Cycles σ)) else 0)
          = (-1:ℝ) ^ (m - b.parts.card) * (if mergedParts a σ = b.parts then (1:ℝ) else 0) := by
      intro σ _
      split_ifs with h
      · rw [mul_one, ← h, card_merged a σ]
      · rw [mul_zero]
    simp only [key]
    rw [← Finset.mul_sum, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Finset.sum_nonneg (fun σ _ => by split_ifs <;> norm_num))]
  simp only [habs]
  rw [← sum_cycles m z]
  have inner : ∀ σ : Perm (Fin m),
      ∑ b : Nat.Partition (∑ i, a i), (if mergedParts a σ = b.parts then z ^ b.parts.card else 0)
        = z ^ Nat.card (Cyc σ) := by
    intro σ
    have e : ∀ b : Nat.Partition (∑ i, a i),
        (if mergedParts a σ = b.parts then z ^ b.parts.card else 0)
          = if mp a ha σ = b then z ^ b.parts.card else 0 := by
      intro b
      have : (mergedParts a σ = b.parts) ↔ (mp a ha σ = b) := by
        rw [Nat.Partition.ext_iff]
        rfl
      simp only [this]
    rw [Finset.sum_congr rfl (fun b _ => e b), Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true]
    rw [← card_merged a σ]
    rfl
  rw [← Finset.sum_congr rfl (fun σ _ => inner σ), Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [div_mul_eq_mul_div, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  split_ifs <;> ring

end T306

theorem OMA.solution : type_of% @OMA.S_mo_306904.main := T306.final
