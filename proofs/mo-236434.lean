import OMAStatements.S_mo_236434
import Mathlib

open OMA.S_mo_236434 in
theorem Y236434_cnt_perm {P m : ℕ} (y0 : Fin m → Fin P) (σ : Equiv.Perm (Fin m)) :
    countAt (y0 ∘ ⇑σ) = countAt y0 := by
  funext p
  unfold OMA.S_mo_236434.countAt
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.subtypeEquiv σ (fun i => Iff.rfl))

open OMA.S_mo_236434 in
theorem Y236434_orbit {P m : ℕ} (y0 y : Fin m → Fin P) (h : countAt y = countAt y0) :
    ∃ τ : Equiv.Perm (Fin m), y = y0 ∘ ⇑τ := by
  classical
  have e : ∀ c, {a // y a = c} ≃ {a // y0 a = c} := fun c =>
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype, Fintype.card_subtype]
      exact congrFun h c)
  refine ⟨Equiv.ofFiberEquiv e, ?_⟩
  funext a
  exact (Equiv.ofFiberEquiv_map e a).symm

theorem Y236434_fiber {P m : ℕ} (y0 : Fin m → Fin P) (τ : Equiv.Perm (Fin m)) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin m) => y0 ∘ ⇑σ = y0 ∘ ⇑τ).card =
      Fintype.card {g : Equiv.Perm (Fin m) // y0 ∘ ⇑g = y0} := by
  rw [← Fintype.card_subtype]
  refine Fintype.card_congr (Equiv.subtypeEquiv (Equiv.mulRight τ⁻¹) ?_)
  intro σ
  simp only [Equiv.coe_mulRight]
  constructor
  · intro h
    funext i
    have := congrFun h (τ⁻¹ i)
    simpa [Equiv.Perm.mul_apply] using this
  · intro h
    funext i
    have := congrFun h (τ i)
    simpa [Equiv.Perm.mul_apply] using this

open OMA.S_mo_236434 in
theorem Y236434_count {P m : ℕ} (y0 : Fin m → Fin P) :
    (Finset.univ.filter fun y : Fin m → Fin P => countAt y = countAt y0).card *
      ∏ p, (countAt y0 p).factorial = m.factorial := by
  classical
  have hstab : Fintype.card {g : Equiv.Perm (Fin m) // y0 ∘ ⇑g = y0} =
      ∏ p, (countAt y0 p).factorial := by
    rw [DomMulAct.stabilizer_card y0]
    congr 1
    funext p
    rw [Fintype.card_subtype]
    rfl
  rw [← hstab]
  have hm : m.factorial = (Finset.univ : Finset (Equiv.Perm (Fin m))).card := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have H : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))),
      y0 ∘ ⇑σ ∈ (Finset.univ.filter fun y : Fin m → Fin P => countAt y = countAt y0) := by
    intro σ _
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, Y236434_cnt_perm y0 σ⟩
  have hfib : ∀ y ∈ (Finset.univ.filter fun y : Fin m → Fin P => countAt y = countAt y0),
      ((Finset.univ : Finset (Equiv.Perm (Fin m))).filter
        fun σ : Equiv.Perm (Fin m) => y0 ∘ ⇑σ = y).card =
        Fintype.card {g : Equiv.Perm (Fin m) // y0 ∘ ⇑g = y0} := by
    intro y hy
    rw [Finset.mem_filter] at hy
    obtain ⟨τ, rfl⟩ := Y236434_orbit y0 y hy.2
    exact Y236434_fiber y0 τ
  rw [hm, Finset.card_eq_sum_card_fiberwise H, Finset.sum_congr rfl hfib, Finset.sum_const,
    smul_eq_mul]

open OMA.S_mo_236434 in
theorem Y236434_real {P m : ℕ} (h : Fin P → ℕ) (hs : ∑ p, h p = m) :
    ∃ y0 : Fin m → Fin P, countAt y0 = h := by
  classical
  have hc : Fintype.card (Σ p : Fin P, Fin (h p)) = m := by
    simp [Fintype.card_sigma, hs]
  let e : Fin m ≃ Σ p : Fin P, Fin (h p) := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨fun i => (e i).1, ?_⟩
  funext p
  unfold OMA.S_mo_236434.countAt
  rw [← Fintype.card_subtype]
  calc Fintype.card {i : Fin m // (e i).1 = p}
        = Fintype.card {s : Σ p : Fin P, Fin (h p) // s.1 = p} :=
          Fintype.card_congr (Equiv.subtypeEquiv e (fun i => Iff.rfl))
    _ = Fintype.card (Fin (h p)) := Fintype.card_congr (Equiv.sigmaSubtype p)
    _ = h p := Fintype.card_fin _

open OMA.S_mo_236434 in
theorem Y236434_mult {P m : ℕ} (h : Fin P → ℕ) (hs : ∑ p, h p = m) :
    (Finset.univ.filter fun y : Fin m → Fin P => countAt y = h).card =
      m.factorial / ∏ p, (h p).factorial := by
  obtain ⟨y0, hy0⟩ := Y236434_real h hs
  have := Y236434_count y0
  rw [hy0] at this
  symm
  exact Nat.div_eq_of_eq_mul_left (Finset.prod_pos (fun p _ => Nat.factorial_pos _)) this.symm

open OMA.S_mo_236434 in
theorem Y236434_append {P m k : ℕ} (y : Fin m → Fin P) (last : Fin k → Fin P) (p : Fin P) :
    countAt (Fin.append y last) p = countAt y p + countAt last p := by
  unfold OMA.S_mo_236434.countAt
  simp only [Finset.card_filter]
  rw [Fin.sum_univ_add]
  simp [Fin.append_left, Fin.append_right]

open OMA.S_mo_236434 in
theorem Y236434_le {P m : ℕ} (y : Fin m → Fin P) (p : Fin P) : countAt y p ≤ m := by
  unfold OMA.S_mo_236434.countAt
  calc _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
    _ = m := by simp

open OMA.S_mo_236434 in
theorem Y236434_sum {P m : ℕ} (y : Fin m → Fin P) : ∑ p, countAt y p = m := by
  unfold OMA.S_mo_236434.countAt
  have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin m)))
    (t := (Finset.univ : Finset (Fin P))) (f := y) (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_fin] at this
  exact this.symm

open OMA.S_mo_236434 in
theorem Y236434_appfun {P m k : ℕ} (y : Fin m → Fin P) (last : Fin k → Fin P) :
    countAt (Fin.append y last) = fun p => countAt y p + countAt last p :=
  funext (Y236434_append y last)

open Classical in
open OMA.S_mo_236434 in
theorem Y236434_joint {P m k : ℕ} (last top : Fin k → Fin P) :
    jointCount (m := m) last top =
      (Finset.univ.filter fun y : Fin m → Fin P =>
        HasTop (m := m) (fun p => countAt y p + countAt last p) top).card := by
  classical
  unfold OMA.S_mo_236434.jointCount
  refine Finset.card_nbij' (fun x => fun i => x (Fin.castAdd k i))
    (fun y => Fin.append y last) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hx ⊢
    have hx' : x = Fin.append (fun i => x (Fin.castAdd k i)) last := by
      funext i
      refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · simp [Fin.append_left]
      · simp [Fin.append_right, hx.1 j]
    have h2 := hx.2
    rw [hx', Y236434_appfun] at h2
    exact h2
  · intro y hy
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hy ⊢
    refine ⟨fun j => by simp [Fin.append_right], ?_⟩
    rw [Y236434_appfun]
    exact hy
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hx
    funext i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp [Fin.append_left]
    · simp [Fin.append_right, hx.1 j]
  · intro y _
    funext i
    simp [Fin.append_left]

open Classical in
open OMA.S_mo_236434 in
theorem Y236434_nat {P m k : ℕ} (last top : Fin k → Fin P) :
    jointCount (m := m) last top =
      ∑ h ∈ possibleHistograms m last top, m.factorial / ∏ p, (h p).val.factorial := by
  classical
  rw [Y236434_joint]
  have hmap : ∀ y ∈ (Finset.univ.filter fun y : Fin m → Fin P =>
        HasTop (m := m) (fun p => countAt y p + countAt last p) top),
      (fun p => (⟨countAt y p, Nat.lt_succ_of_le (Y236434_le y p)⟩ : Fin (m + 1)))
        ∈ possibleHistograms m last top := by
    intro y hy
    rw [Finset.mem_filter] at hy
    unfold OMA.S_mo_236434.possibleHistograms
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, Y236434_sum y, hy.2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  refine Finset.sum_congr rfl (fun h hh => ?_)
  have hh' := hh
  unfold OMA.S_mo_236434.possibleHistograms at hh'
  rw [Finset.mem_filter] at hh'
  have e : ((Finset.univ.filter fun y : Fin m → Fin P =>
        HasTop (m := m) (fun p => countAt y p + countAt last p) top).filter fun y =>
        (fun p => (⟨countAt y p, Nat.lt_succ_of_le (Y236434_le y p)⟩ : Fin (m + 1))) = h) =
      Finset.univ.filter fun y : Fin m → Fin P => countAt y = fun p => (h p).val := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, hy⟩
      funext p
      exact congrArg Fin.val (congrFun hy p)
    · intro hy
      refine ⟨?_, ?_⟩
      · simp only [hy]
        exact hh'.2.2
      · funext p
        exact Fin.ext (congrFun hy p)
  rw [e]
  exact Y236434_mult (fun p => (h p).val) hh'.2.1

theorem OMA.solution : type_of% @OMA.S_mo_236434.main := by
  intro P m k _ last top
  rw [Y236434_nat, Nat.cast_sum]
