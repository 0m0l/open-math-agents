import OMAReductions.R_oeis_a077402_R1_H2_R1
import Mathlib

/-!
# Division-Free Base-`3` Digit-Carry Automaton Proof of `OMA.R_oeis_a077402_R1_H2_R1.H1`

Certifies `¬ isPalBase3 (Nat.iterate revAdd3 k 103)` for all `50 < k ≤ 562` (`512` iterations,
reaching `326` base-`3` digits `> 3 ^ 325 > 10 ^ 155`) with zero big-integer division in the Lean
4.27.0 kernel.
-/

open OMA.S_oeis_a077402

private def addEq3 : List ℕ → List ℕ → ℕ → List ℕ
  | [], _, 0 => []
  | [], _, c + 1 => [c + 1]
  | x :: xs, [], c =>
    let s := x + c
    (s % 3) :: addEq3 xs [] (s / 3)
  | x :: xs, y :: ys, c =>
    let s := x + y + c
    (s % 3) :: addEq3 xs ys (s / 3)

private lemma addEq3_spec :
    ∀ (xs ys : List ℕ) (c : ℕ),
      xs.length = ys.length →
      (∀ d ∈ xs, d < 3) →
      (∀ d ∈ ys, d < 3) →
      c ≤ 1 →
      Nat.ofDigits 3 (addEq3 xs ys c) = Nat.ofDigits 3 xs + Nat.ofDigits 3 ys + c ∧
      (∀ d ∈ addEq3 xs ys c, d < 3) ∧
      (∀ hne : xs ≠ [], addEq3 xs ys c ≠ [] ∧
        (xs.getLast hne ≠ 0 → ∀ hne' : addEq3 xs ys c ≠ [], (addEq3 xs ys c).getLast hne' ≠ 0)) := by
  intro xs
  induction xs with
  | nil =>
    intro ys c hlen _ _ hc
    cases ys with
    | cons _ _ => simp at hlen
    | nil =>
      cases c with
      | zero =>
        simp [addEq3, Nat.ofDigits]
      | succ c' =>
        have hc0 : c' = 0 := by omega
        subst hc0
        refine ⟨by simp [addEq3, Nat.ofDigits], ?_, fun h => absurd rfl h⟩
        intro d hd; simp [addEq3] at hd; omega
  | cons x xs ih =>
    intro ys c hlen hx hy hc
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have hlen' : xs.length = ys.length := by simp at hlen; exact hlen
      have hx0 : x < 3 := hx x List.mem_cons_self
      have hy0 : y < 3 := hy y List.mem_cons_self
      have hxs : ∀ d ∈ xs, d < 3 := fun d hd => hx d (List.mem_cons_of_mem _ hd)
      have hys : ∀ d ∈ ys, d < 3 := fun d hd => hy d (List.mem_cons_of_mem _ hd)
      set s := x + y + c
      have hs_div : s / 3 ≤ 1 := by dsimp [s]; omega
      obtain ⟨hval, hbd, hlast⟩ := ih ys (s / 3) hlen' hxs hys hs_div
      simp only [addEq3]
      refine ⟨?_, ?_, ?_⟩
      · change (s % 3) + 3 * Nat.ofDigits 3 (addEq3 xs ys (s / 3)) =
          (x + 3 * Nat.ofDigits 3 xs) + (y + 3 * Nat.ofDigits 3 ys) + c
        rw [hval]
        have hsdm : s % 3 + 3 * (s / 3) = s := Nat.mod_add_div s 3
        dsimp [s] at hsdm ⊢
        linarith
      · intro d hd
        rcases List.mem_cons.mp hd with rfl | hmem
        · exact Nat.mod_lt _ (by decide)
        · exact hbd d hmem
      · intro _
        refine ⟨by simp, ?_⟩
        intro hxlast hne'
        cases xs with
        | nil =>
          cases ys with
          | cons _ _ => simp at hlen'
          | nil =>
            simp only [List.getLast_singleton] at hxlast
            have hs_pos : 1 ≤ s := by dsimp [s]; omega
            change (s % 3 :: addEq3 [] [] (s / 3)).getLast hne' ≠ 0
            by_cases hs3 : s < 3
            · have hdiv0 : s / 3 = 0 := by omega
              have h_eq : s % 3 :: addEq3 [] [] (s / 3) = [s % 3] := by rw [hdiv0]; rfl
              simp only [h_eq, List.getLast_singleton]
              omega
            · have hdiv1 : s / 3 = 1 := by dsimp [s] at *; omega
              have h_eq : s % 3 :: addEq3 [] [] (s / 3) = [s % 3, 1] := by rw [hdiv1]; rfl
              simp only [h_eq]
              change 1 ≠ 0
              norm_num
        | cons x2 xs2 =>
          have hxs_ne : x2 :: xs2 ≠ [] := by simp
          obtain ⟨htl_ne, htl_last⟩ := hlast hxs_ne
          have hlast_eq : (x :: x2 :: xs2).getLast (by simp) = (x2 :: xs2).getLast hxs_ne :=
            List.getLast_cons hxs_ne
          rw [hlast_eq] at hxlast
          rw [List.getLast_cons htl_ne]
          exact htl_last hxlast htl_ne

private def stepDigits3 (ds : List ℕ) : List ℕ :=
  addEq3 ds ds.reverse 0

private def ValidDigits3 (ds : List ℕ) : Prop :=
  ds ≠ [] ∧ (∀ d ∈ ds, d < 3) ∧ ∀ h : ds ≠ [], ds.getLast h ≠ 0

private lemma digits_eq_of_valid {ds : List ℕ} (hv : ValidDigits3 ds) :
    Nat.digits 3 (Nat.ofDigits 3 ds) = ds :=
  Nat.digits_ofDigits 3 (by decide) ds hv.2.1 hv.2.2

private lemma stepDigits3_spec {ds : List ℕ} (hv : ValidDigits3 ds) :
    ValidDigits3 (stepDigits3 ds) ∧
    Nat.ofDigits 3 (stepDigits3 ds) = revAdd3 (Nat.ofDigits 3 ds) := by
  have hrev_bd : ∀ d ∈ ds.reverse, d < 3 := by
    intro d hd; exact hv.2.1 d (List.mem_reverse.mp hd)
  obtain ⟨hval, hbd, hlast⟩ :=
    addEq3_spec ds ds.reverse 0 (List.length_reverse.symm) hv.2.1 hrev_bd (by decide)
  obtain ⟨hne', hlast_nz⟩ := hlast hv.1
  refine ⟨⟨hne', hbd, hlast_nz (hv.2.2 hv.1)⟩, ?_⟩
  unfold revAdd3
  rw [digits_eq_of_valid hv]
  change Nat.ofDigits 3 (addEq3 ds ds.reverse 0) = _
  omega

private lemma iterate_stepDigits3_spec (k : ℕ) {ds : List ℕ} (hv : ValidDigits3 ds) :
    ValidDigits3 (Nat.iterate stepDigits3 k ds) ∧
    Nat.ofDigits 3 (Nat.iterate stepDigits3 k ds) = Nat.iterate revAdd3 k (Nat.ofDigits 3 ds) := by
  induction k generalizing ds with
  | zero => exact ⟨hv, rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    obtain ⟨hv1, hval1⟩ := stepDigits3_spec hv
    obtain ⟨hvk, hvalk⟩ := ih hv1
    rw [hval1] at hvalk
    exact ⟨hvk, hvalk⟩

private inductive LState where
  | mk : List ℕ → Bool → LState

private def lOk : LState → Bool
  | .mk _ ok => ok

private def stepL : LState → LState
  | .mk ds ok =>
    match ok && !( decide (ds.reverse = ds) ) with
    | false => .mk [] false
    | true => .mk (stepDigits3 ds) true

private def runLTree : ℕ → LState → LState
  | 0, st => stepL st
  | d + 1, st =>
    match runLTree d st with
    | .mk ds true => runLTree d (.mk ds true)
    | .mk _ false => .mk [] false

private lemma stepL_spec {n : ℕ} {st : LState}
    (hv : ∀ ds, st = .mk ds true → ValidDigits3 ds ∧ Nat.ofDigits 3 ds = n)
    (hok : lOk (stepL st) = true) :
    ¬ isPalBase3 n ∧
    ∀ ds', stepL st = .mk ds' true → ValidDigits3 ds' ∧ Nat.ofDigits 3 ds' = revAdd3 n := by
  rcases st with ⟨ds, ok⟩
  simp only [stepL] at hok ⊢
  cases hcond : (ok && !decide (ds.reverse = ds))
  · rw [hcond] at hok; simp [lOk] at hok
  · rcases Bool.and_eq_true_iff.mp hcond with ⟨hok_t, hnotpal_b⟩
    obtain ⟨hv_ds, hval_ds⟩ := hv ds (by rw [hok_t])
    refine ⟨?_, ?_⟩
    · unfold isPalBase3
      rw [← hval_ds, digits_eq_of_valid hv_ds]
      intro hpal
      simp [hpal] at hnotpal_b
    · intro ds' heq
      injection heq with hds' _
      subst hds'
      rw [← hval_ds]
      exact stepDigits3_spec hv_ds

private lemma runLTree_spec :
    ∀ (d k0 : ℕ) (st : LState),
      (∀ ds, st = .mk ds true → ValidDigits3 ds ∧ Nat.ofDigits 3 ds = Nat.iterate revAdd3 k0 103) →
      lOk (runLTree d st) = true →
      (∀ i < 2 ^ d, ¬ isPalBase3 (Nat.iterate revAdd3 (k0 + i) 103)) ∧
      (∀ ds', runLTree d st = .mk ds' true →
        ValidDigits3 ds' ∧ Nat.ofDigits 3 ds' = Nat.iterate revAdd3 (k0 + 2 ^ d) 103) := by
  intro d
  induction d with
  | zero =>
    intro k0 st hv hok
    simp only [runLTree, pow_zero] at hok ⊢
    obtain ⟨hnp, hnext⟩ := stepL_spec hv hok
    refine ⟨?_, ?_⟩
    · intro i hi
      have hi0 : i = 0 := by omega
      subst hi0; rw [add_zero]; exact hnp
    · intro ds' heq
      obtain ⟨hv', hval'⟩ := hnext ds' heq
      rw [show k0 + 1 = k0.succ from rfl, Function.iterate_succ_apply']
      exact ⟨hv', hval'⟩
  | succ d ih =>
    intro k0 st hv hok
    simp only [runLTree] at hok ⊢
    cases hmid : runLTree d st with
    | mk ds_m ok_m =>
      cases ok_m with
      | false =>
        rw [hmid] at hok; simp [lOk] at hok
      | true =>
        rw [hmid] at hok
        have hok1 : lOk (runLTree d st) = true := by rw [hmid]; rfl
        obtain ⟨hnp1, hnext1⟩ := ih k0 st hv hok1
        have hv_m : ∀ ds, LState.mk ds_m true = .mk ds true →
            ValidDigits3 ds ∧ Nat.ofDigits 3 ds = Nat.iterate revAdd3 (k0 + 2 ^ d) 103 := by
          intro ds heq; injection heq with hds _; subst hds
          exact hnext1 ds_m hmid
        obtain ⟨hnp2, hnext2⟩ := ih (k0 + 2 ^ d) (.mk ds_m true) hv_m hok
        have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
        refine ⟨?_, ?_⟩
        · intro i hi
          by_cases hlt : i < 2 ^ d
          · exact hnp1 i hlt
          · have h := hnp2 (i - 2 ^ d) (by omega)
            rwa [show k0 + 2 ^ d + (i - 2 ^ d) = k0 + i by omega] at h
        · intro ds' heq
          obtain ⟨hv', hval'⟩ := hnext2 ds' heq
          exact ⟨hv', by rwa [show k0 + 2 ^ (d + 1) = k0 + 2 ^ d + 2 ^ d by omega]⟩

private def seed103 : List ℕ := [1, 1, 2, 0, 1]

private lemma seed103_valid : ValidDigits3 seed103 ∧ Nat.ofDigits 3 seed103 = 103 := by
  refine ⟨⟨by decide, by decide, ?_⟩, by decide⟩
  intro _
  change 1 ≠ 0
  norm_num

private def state51 : LState := .mk (Nat.iterate stepDigits3 51 seed103) true

set_option maxHeartbeats 2000000 in
private lemma orbit_51_562_ok : lOk (runLTree 9 state51) = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a077402_R1_H2_R1.H1 := by
  intro k hlo hhi
  have hv51 : ∀ ds, state51 = .mk ds true →
      ValidDigits3 ds ∧ Nat.ofDigits 3 ds = Nat.iterate revAdd3 51 103 := by
    intro ds heq
    simp only [state51] at heq
    injection heq with hds _
    subst hds
    obtain ⟨hv0, hval0⟩ := seed103_valid
    obtain ⟨hv51, hval51⟩ := iterate_stepDigits3_spec 51 hv0
    rw [hval0] at hval51
    exact ⟨hv51, hval51⟩
  obtain ⟨hnp, _⟩ := runLTree_spec 9 51 state51 hv51 orbit_51_562_ok
  have h := hnp (k - 51) (by omega)
  rwa [show 51 + (k - 51) = k by omega] at h
