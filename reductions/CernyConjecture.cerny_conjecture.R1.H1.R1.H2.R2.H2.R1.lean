import OMAReductions.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R2
import Mathlib

-- Reduction CernyConjecture.cerny_conjecture.R1.H1.R1.H2.R2.H2.R1 of step CernyConjecture.cerny_conjecture.R1.H1.R1.H2.R2.H2
-- Kari's theorem adapted from proofs/CernyConjecture.cerny_conjecture.R2.H1.lean (merged in #189071, @futurum-dev)

/-!
# Eulerian sub-alphabets (Kari 2003) in the no-permutation case of Černý `R1.H1.R1.H2.R2.H2`

The step concerns synchronizing automata on `n ≥ 7` states with no letter of rank at most
three, no bijective letter, and no short expansion certificate. We settle every automaton
that contains a finite Eulerian synchronizing sub-automaton. This means a finite set `A` of
letters such that some word over `A` resets the automaton, and every state has exactly `|A|`
incoming `A`-transitions. Kari (2003) proved the Černý bound for Eulerian automata. A reset
word for the sub-automaton is a reset word for the whole automaton.

The proof adapts Steinberg's averaging argument from the merged proof of
`CernyConjecture.cerny_conjecture.R2.H1`. For an Eulerian alphabet, the preimage sizes of a
set under the letters average to its size. So a proper nonempty set that cannot grow under
words of length at most `n - 1` would span an invariant subspace of the mean-zero
hyperplane, which a reset word rules out.

Two hypotheses remain, both with no Eulerian synchronizing finite sub-alphabet:
* `H1`: some letter has rank `n - 1` (defect one);
* `H2`: every letter has rank at most `n - 2`.
-/

namespace OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R2_H2_R1

open Finset

theorem preimage_nil {α σ : Type} [Fintype σ] [DecidableEq σ]
    (M : DFA α σ) (S : Finset σ) :
    (Finset.univ.filter fun q => M.evalFrom q [] ∈ S) = S := by
  ext q
  rw [Finset.mem_filter]
  simp

theorem preimage_cons {α σ : Type} [Fintype σ] [DecidableEq σ]
    (M : DFA α σ) (S : Finset σ) (a : α) (w : List α) :
    (Finset.univ.filter fun q => M.evalFrom q (a :: w) ∈ S) =
      Finset.univ.filter fun q => M.step q a ∈ (Finset.univ.filter fun q => M.evalFrom q w ∈ S) := by
  ext q
  rw [Finset.mem_filter, Finset.mem_filter]
  simp [DFA.evalFrom_cons]

theorem sum_preimage_step {α σ : Type} [Fintype α] [Fintype σ] [DecidableEq σ]
    (M : DFA α σ)
    (heuler : ∀ q : σ, Nat.card {t : σ × α // M.step t.1 t.2 = q} = Fintype.card α)
    (T : Finset σ) :
    ∑ a : α, (Finset.univ.filter fun q : σ => M.step q a ∈ T).card =
      T.card * Fintype.card α := by
  classical
  have h1 : ∀ a : α, (Finset.univ.filter fun q : σ => M.step q a ∈ T).card =
      ∑ q : σ, ∑ p ∈ T, if M.step q a = p then (1 : ℕ) else 0 := by
    intro a
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq : M.step q a ∈ T
    · simp [hq]
    · simp [hq]
  simp_rw [h1]
  calc
    ∑ a : α, ∑ q : σ, ∑ p ∈ T, (if M.step q a = p then 1 else 0)
      = ∑ a : α, ∑ p ∈ T, ∑ q : σ, (if M.step q a = p then 1 else 0) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ p ∈ T, ∑ a : α, ∑ q : σ, (if M.step q a = p then 1 else 0) := Finset.sum_comm
    _ = ∑ p ∈ T, ∑ q : σ, ∑ a : α, (if M.step q a = p then 1 else 0) := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
    _ = ∑ p ∈ T, (Finset.univ.filter fun t : σ × α => M.step t.1 t.2 = p).card := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.card_filter, Fintype.sum_prod_type]
    _ = ∑ p ∈ T, Fintype.card α := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, heuler p]
    _ = T.card * Fintype.card α := by simp

theorem wordMap_one {α σ : Type} (M : DFA α σ) (w : List α) :
    (LinearMap.funLeft ℚ ℚ (fun q => M.evalFrom q w)) (1 : σ → ℚ) = 1 := by
  ext q
  simp [LinearMap.funLeft_apply]

theorem wordMap_indVec {α σ : Type} [Fintype σ] [DecidableEq σ]
    (M : DFA α σ) (S : Finset σ) (w : List α) :
    (LinearMap.funLeft ℚ ℚ (fun q => M.evalFrom q w)) (fun q => if q ∈ S then (1:ℚ) else 0) =
      fun q => if q ∈ (Finset.univ.filter fun q => M.evalFrom q w ∈ S) then (1:ℚ) else 0 := by
  ext q
  simp [LinearMap.funLeft_apply]

theorem exists_expanding_word {α σ : Type} [Fintype α] [Fintype σ] [DecidableEq σ]
    (M : DFA α σ) (r : List α) (z : σ) (hreset : ∀ y : σ, M.evalFrom y r = z)
    (heuler : ∀ q : σ, Nat.card {t : σ × α // M.step t.1 t.2 = q} = Fintype.card α)
    (_hα : 0 < Fintype.card α) (S : Finset σ) (hSpos : 0 < S.card)
    (hSlt : S.card < Fintype.card σ) :
    ∃ u : List α, u.length ≤ Fintype.card σ - 1 ∧ S.card < ((Finset.univ.filter fun q => M.evalFrom q u ∈ S)).card := by
  classical
  let n := Fintype.card σ
  have hn2 : 2 ≤ n := by omega
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_contra hno
  push Not at hno
  have hconst : ∀ k ≤ n - 1, ∀ u : List α, u.length = k →
      ((Finset.univ.filter fun q => M.evalFrom q u ∈ S)).card = S.card := by
    intro k hk
    induction k with
    | zero =>
      intro u hu
      obtain rfl := List.eq_nil_of_length_eq_zero hu
      rw [preimage_nil]
    | succ k ih =>
      intro u hu
      cases u with
      | nil => simp at hu
      | cons a v =>
        have hv : v.length = k := by simpa using hu
        have hveq : ((Finset.univ.filter fun q => M.evalFrom q v ∈ S)).card = S.card := ih (by omega) v hv
        have hsum : ∑ b : α, ((Finset.univ.filter fun q => M.evalFrom q (b :: v) ∈ S)).card = ∑ _b : α, S.card := by
          simp_rw [preimage_cons]
          rw [sum_preimage_step M heuler ((Finset.univ.filter fun q => M.evalFrom q v ∈ S)), hveq]
          simp [mul_comm]
        have hle : ∀ b : α, ((Finset.univ.filter fun q => M.evalFrom q (b :: v) ∈ S)).card ≤ S.card := fun b =>
          hno (b :: v) (by simp [hv]; omega)
        by_contra hne
        have hlt : ((Finset.univ.filter fun q => M.evalFrom q (a :: v) ∈ S)).card < S.card := lt_of_le_of_ne (hle a) hne
        have hsum_lt : ∑ b : α, ((Finset.univ.filter fun q => M.evalFrom q (b :: v) ∈ S)).card < ∑ _b : α, S.card :=
          Finset.sum_lt_sum (fun b _ => hle b) ⟨a, Finset.mem_univ a, hlt⟩
        exact absurd hsum hsum_lt.ne
  let vec (w : List α) : σ → ℚ :=
    (fun q => if q ∈ ((Finset.univ.filter fun q => M.evalFrom q w ∈ S)) then (1:ℚ) else 0) - ((S.card : ℚ) / (n : ℚ)) • (1 : σ → ℚ)
  have hword_vec : ∀ w : List α, (LinearMap.funLeft ℚ ℚ (fun q => M.evalFrom q w)) (vec []) = vec w := by
    intro w
    ext q
    simp [vec, LinearMap.funLeft_apply]
    exact if_congr Iff.rfl rfl rfl
  let sumL : (σ → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun f => ∑ q : σ, f q
      map_add' := fun f g => Finset.sum_add_distrib
      map_smul' := fun c f => by simp [Finset.mul_sum] }
  let H : Submodule ℚ (σ → ℚ) := LinearMap.ker sumL
  have h1_not_H : (1 : σ → ℚ) ∉ H := by
    simp [H, sumL]
    omega
  have hH_lt : H < ⊤ := lt_top_iff_ne_top.mpr fun htop => h1_not_H (htop ▸ trivial)
  have hfin_V : Module.finrank ℚ (σ → ℚ) = n := by
    simp [n]
  have hfin_H : Module.finrank ℚ H ≤ n - 1 := by
    have hlt := Submodule.finrank_lt_finrank_of_lt hH_lt
    rw [finrank_top, hfin_V] at hlt
    omega
  have hvec_mem_H : ∀ u : List α, u.length ≤ n - 1 → vec u ∈ H := by
    intro u hu
    have hcard : ((Finset.univ.filter fun q => M.evalFrom q u ∈ S)).card = S.card := hconst u.length hu u rfl
    simp only [H, LinearMap.mem_ker, sumL, LinearMap.coe_mk, AddHom.coe_mk, vec,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hind : ∑ q : σ, (fun q => if q ∈ ((Finset.univ.filter fun q => M.evalFrom q u ∈ S)) then (1:ℚ) else 0) q = (S.card : ℚ) := by
      simp [hcard]
    rw [hind]
    field_simp [hn0]
    ring
  let W (k : ℕ) : Submodule ℚ (σ → ℚ) :=
    Submodule.span ℚ { v | ∃ u : List α, u.length ≤ k ∧ v = vec u }
  have hW_mono : ∀ k, W k ≤ W (k + 1) := fun k =>
    Submodule.span_mono fun v ⟨u, hu, hv⟩ => ⟨u, by omega, hv⟩
  have hW_sub_H : W (n - 1) ≤ H := by
    refine Submodule.span_le.mpr fun v ⟨u, hu, hv⟩ => hv ▸ hvec_mem_H u hu
  have hvec0_ne : vec [] ≠ 0 := by
    obtain ⟨q₀, hq₀⟩ := Finset.card_pos.mp hSpos
    intro hzero
    have hval := congrFun hzero q₀
    simp only [vec, preimage_nil, Pi.sub_apply, hq₀, ↓reduceIte,
      Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one, Pi.zero_apply] at hval
    have : (S.card : ℚ) = (n : ℚ) := by
      field_simp [hn0] at hval
      linarith
    have : S.card = n := Nat.cast_injective this
    omega
  have hW0_pos : 1 ≤ Module.finrank ℚ (W 0) := by
    by_contra h0
    have hzero : Module.finrank ℚ (W 0) = 0 := by omega
    rw [Submodule.finrank_eq_zero] at hzero
    have : vec [] ∈ W 0 := Submodule.subset_span ⟨[], le_rfl, rfl⟩
    rw [hzero, Submodule.mem_bot] at this
    exact hvec0_ne this
  have hstabilize : ∃ k < n - 1, W k = W (k + 1) := by
    by_contra hstrict
    push Not at hstrict
    have hgrow : ∀ k ≤ n - 1, k + 1 ≤ Module.finrank ℚ (W k) := by
      intro k hk
      induction k with
      | zero => simpa using hW0_pos
      | succ k ih =>
        have hlt : W k < W (k + 1) := lt_of_le_of_ne (hW_mono k) (hstrict k (by omega))
        have hfin_lt := Submodule.finrank_lt_finrank_of_lt hlt
        have hprev := ih (by omega)
        omega
    have htop_dim := hgrow (n - 1) le_rfl
    have hle_H := Submodule.finrank_mono hW_sub_H
    omega
  obtain ⟨k, hk, hWk⟩ := hstabilize
  have hk_le : k ≤ n - 1 := by omega
  have hWk_sub_H : W k ≤ H := le_trans (by
    clear hWk hk
    induction k with
    | zero => exact fun _ hx => hW_sub_H (by
        have hle : W 0 ≤ W (n - 1) := Submodule.span_mono fun v ⟨u, hu, hv⟩ => ⟨u, by omega, hv⟩
        exact hle hx)
    | succ k _ => exact fun _ hx => hW_sub_H (by
        have hle : W (k + 1) ≤ W (n - 1) :=
          Submodule.span_mono fun v ⟨u, hu, hv⟩ => ⟨u, by omega, hv⟩
        exact hle hx)) le_rfl
  have hinv : ∀ a : α, ∀ v ∈ W k, (LinearMap.funLeft ℚ ℚ (fun q => M.step q a)) v ∈ W k := by
    intro a v hv
    refine Submodule.span_induction (p := fun x _ => (LinearMap.funLeft ℚ ℚ (fun q => M.step q a)) x ∈ W k) ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨u, hu, rfl⟩
      have hshift : (LinearMap.funLeft ℚ ℚ (fun q => M.step q a)) (vec u) = vec (a :: u) := by
        rw [← hword_vec u, ← hword_vec (a :: u)]
        rfl
      rw [hshift, hWk]
      exact Submodule.subset_span ⟨a :: u, by simp; omega, rfl⟩
    · simp
    · intro x y _ _ hx hy
      rw [map_add]
      exact (W k).add_mem hx hy
    · intro c x _ hx
      rw [map_smul]
      exact (W k).smul_mem c hx
  have hall_in_Wk : ∀ w : List α, vec w ∈ W k := by
    intro w
    induction w with
    | nil => exact Submodule.subset_span ⟨[], Nat.zero_le k, rfl⟩
    | cons a w ih =>
      have hshift : (LinearMap.funLeft ℚ ℚ (fun q => M.step q a)) (vec w) = vec (a :: w) := by
        rw [← hword_vec w, ← hword_vec (a :: w)]
        rfl
      rw [← hshift]
      exact hinv a (vec w) ih
  have hr_in_H : vec r ∈ H := hWk_sub_H (hall_in_Wk r)
  have hpre_r : (Finset.univ.filter fun q => M.evalFrom q r ∈ S) = Finset.univ ∨ (Finset.univ.filter fun q => M.evalFrom q r ∈ S) = ∅ := by
    by_cases hz : z ∈ S
    · left
      ext q
      simp [hreset q, hz]
    · right
      ext q
      simp [hreset q, hz]
  simp only [H, LinearMap.mem_ker, sumL, LinearMap.coe_mk, AddHom.coe_mk, vec,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hr_in_H
  have hcard_n : (Fintype.card σ : ℚ) = (n : ℚ) := rfl
  rw [hcard_n] at hr_in_H
  rcases hpre_r with hr_univ | hr_empty
  · have hind : ∑ q : σ, (fun q => if q ∈ ((Finset.univ.filter fun q => M.evalFrom q r ∈ S)) then (1:ℚ) else 0) q = (n : ℚ) := by
      simp [hr_univ, n]
    rw [hind] at hr_in_H
    have : (n : ℚ) = (S.card : ℚ) := by
      field_simp [hn0] at hr_in_H
      linarith
    have : n = S.card := Nat.cast_injective this
    omega
  · have hind : ∑ q : σ, (fun q => if q ∈ ((Finset.univ.filter fun q => M.evalFrom q r ∈ S)) then (1:ℚ) else 0) q = 0 := by
      simp [hr_empty]
    rw [hind] at hr_in_H
    have : (S.card : ℚ) = 0 := by
      field_simp [hn0] at hr_in_H
      linarith
    have : S.card = 0 := Nat.cast_injective this
    omega

theorem evalFrom_append' {α σ : Type} (M : DFA α σ) (q : σ) (v u : List α) :
    M.evalFrom q (v ++ u) = M.evalFrom (M.evalFrom q v) u := by
  simp [DFA.evalFrom]

theorem build_sync_word {α σ : Type} [Fintype α] [Fintype σ] [DecidableEq σ]
    (M : DFA α σ) (r : List α) (z : σ) (hreset : ∀ y : σ, M.evalFrom y r = z)
    (heuler : ∀ q : σ, Nat.card {t : σ × α // M.step t.1 t.2 = q} = Fintype.card α)
    (hα : 0 < Fintype.card α) :
    ∀ m : ℕ, ∀ S : Finset σ, Fintype.card σ - S.card = m → 0 < S.card →
      ∃ w : List α, w.length ≤ m * (Fintype.card σ - 1) ∧ ∀ q : σ, M.evalFrom q w ∈ S := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro S hm hSpos
    by_cases hfull : S.card = Fintype.card σ
    · have huniv : S = Finset.univ := Finset.eq_univ_of_card S hfull
      refine ⟨[], by simp, fun q => ?_⟩
      simp [huniv]
    · have hSle : S.card ≤ Fintype.card σ := Finset.card_le_univ S
      have hSlt : S.card < Fintype.card σ := lt_of_le_of_ne hSle hfull
      obtain ⟨u, hu_len, hu_gt⟩ :=
        exists_expanding_word M r z hreset heuler hα S hSpos hSlt
      let S' := (Finset.univ.filter fun q => M.evalFrom q u ∈ S)
      have hu_gt' : S.card < S'.card := hu_gt
      have hS'le : S'.card ≤ Fintype.card σ := Finset.card_le_univ S'
      have hm' : Fintype.card σ - S'.card < m := by omega
      have hS'pos : 0 < S'.card := lt_trans hSpos hu_gt'
      obtain ⟨v, hv_len, hv_mem⟩ := ih (Fintype.card σ - S'.card) hm' S' rfl hS'pos
      refine ⟨v ++ u, ?_, fun q => ?_⟩
      · simp only [List.length_append]
        have hmul : (Fintype.card σ - S'.card + 1) * (Fintype.card σ - 1) ≤
            m * (Fintype.card σ - 1) := Nat.mul_le_mul_right _ (by omega)
        linarith [Nat.add_mul (Fintype.card σ - S'.card) 1 (Fintype.card σ - 1)]
      · rw [evalFrom_append']
        have hq := hv_mem q
        simp only [S', Finset.mem_filter] at hq
        exact hq.2

/-- Kari (2003): the Černý bound for Eulerian automata over a finite alphabet. -/
theorem kari {α σ : Type} [Fintype α] [Fintype σ] (M : DFA α σ) (sync : M.IsSynchronizing)
    (heuler : ∀ q : σ, Nat.card {t : σ × α // M.step t.1 t.2 = q} = Fintype.card α) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ - 1)^2 := by
  classical
  obtain ⟨r, z, hreset⟩ := sync
  by_cases hn : Fintype.card σ ≤ 1
  · have hsub : Subsingleton σ := Fintype.card_le_one_iff_subsingleton.mp hn
    refine ⟨[], ⟨z, fun x => ?_⟩, by simp⟩
    exact Subsingleton.elim (M.evalFrom x []) z
  · have hn2 : 2 ≤ Fintype.card σ := by omega
    have hα : 0 < Fintype.card α := by
      by_contra hα0
      have hα_zero : Fintype.card α = 0 := by omega
      have hemp : IsEmpty α := Fintype.card_eq_zero_iff.mp hα_zero
      have hr : r = [] := by
        cases r with
        | nil => rfl
        | cons a _ => exact False.elim (hemp.false a)
      have hsub : Subsingleton σ := ⟨fun x y => by
        have hx := hreset x
        have hy := hreset y
        rw [hr] at hx hy
        simp only [DFA.evalFrom_nil] at hx hy
        exact hx.trans hy.symm⟩
      have : Fintype.card σ ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
      omega
    obtain ⟨w, hw_len, hw_mem⟩ :=
      build_sync_word
        M r z hreset heuler hα (Fintype.card σ - 1) {z} (by simp) (by simp)
    refine ⟨w, ⟨z, fun q => ?_⟩, ?_⟩
    · simpa using hw_mem q
    · simpa [sq] using hw_len

/-- A finite Eulerian sub-alphabet that synchronizes the automaton gives Kari's bound. -/
theorem sub_eulerian {α σ : Type} [Fintype σ] (M : DFA α σ) (A : Finset α)
    (hsyncA : ∃ w : List α, (∀ a ∈ w, a ∈ A) ∧ M.IsSynchronizingWord w)
    (heuler : ∀ q : σ, Nat.card {t : σ × A // M.step t.1 t.2.1 = q} = A.card) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ - 1)^2 := by
  let N : DFA A σ := ⟨fun q a => M.step q a.1, M.start, M.accept⟩
  have hev (u : List A) (q : σ) : N.evalFrom q u = M.evalFrom q (u.map Subtype.val) := by
    induction u generalizing q with
    | nil => rfl
    | cons a u ih => exact ih (M.step q a.1)
  have hN : N.IsSynchronizing := by
    obtain ⟨w, hw, p, hp⟩ := hsyncA
    refine ⟨w.pmap Subtype.mk hw, p, fun q => ?_⟩
    have hmap : (w.pmap Subtype.mk hw).map Subtype.val = w := by
      simp [List.map_pmap]
    rw [hev, hmap]
    exact hp q
  obtain ⟨u, ⟨p, hp⟩, hl⟩ := kari N hN (fun q => by rw [heuler q, Fintype.card_coe])
  refine ⟨u.map Subtype.val, ⟨p, fun q => by rw [← hev]; exact hp q⟩, by simpa using hl⟩

/-- No finite Eulerian synchronizing sub-alphabet; some letter has defect one. -/
def H1 : Prop :=
  ∀ {α σ : Type} [Fintype σ] (M : DFA α σ),
    7 ≤ Fintype.card σ → M.IsSynchronizing →
    (∀ x y, ∃ w : List α, M.evalFrom x w = y) →
    (¬ ∀ x y, ∃ w : List α, M.evalFrom x w = M.evalFrom y w ∧ w.length ≤ Fintype.card σ) →
    (¬ ∃ (a : α) (x y z : σ), ∀ q, M.step q a = x ∨ M.step q a = y ∨ M.step q a = z) →
    (¬ ∃ a : α, Function.Bijective (fun q => M.step q a)) →
    (¬ ∃ (C S : Finset σ) (enter seed : List α) (root : σ) (L : ℕ),
      S ⊆ C ∧ S.card = 2 ∧ enter.length ≤ Fintype.card σ ∧
      seed.length ≤ Fintype.card σ ∧ L ≤ Fintype.card σ ∧
      (∀ q, M.evalFrom q enter ∈ C) ∧ (∀ q ∈ S, M.evalFrom q seed = root) ∧
      (∀ T : Finset σ, T ⊆ C → 2 ≤ T.card → T.card < C.card →
        ∃ (U : Finset σ) (w : List α), U ⊆ C ∧ T.card < U.card ∧ w.length ≤ L ∧
          ∀ q ∈ U, M.evalFrom q w ∈ T) ∧
      enter.length + (C.card - 2) * L + seed.length ≤ (Fintype.card σ - 1)^2) →
    (¬ ∃ A : Finset α, (∃ w : List α, (∀ a ∈ w, a ∈ A) ∧ M.IsSynchronizingWord w) ∧
      ∀ q : σ, Nat.card {t : σ × A // M.step t.1 t.2.1 = q} = A.card) →
    (∃ a : α, (Set.range fun q => M.step q a).ncard + 1 = Fintype.card σ) →
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ - 1)^2

/-- No finite Eulerian synchronizing sub-alphabet; every letter has defect at least two. -/
def H2 : Prop :=
  ∀ {α σ : Type} [Fintype σ] (M : DFA α σ),
    7 ≤ Fintype.card σ → M.IsSynchronizing →
    (∀ x y, ∃ w : List α, M.evalFrom x w = y) →
    (¬ ∀ x y, ∃ w : List α, M.evalFrom x w = M.evalFrom y w ∧ w.length ≤ Fintype.card σ) →
    (¬ ∃ (a : α) (x y z : σ), ∀ q, M.step q a = x ∨ M.step q a = y ∨ M.step q a = z) →
    (¬ ∃ a : α, Function.Bijective (fun q => M.step q a)) →
    (¬ ∃ (C S : Finset σ) (enter seed : List α) (root : σ) (L : ℕ),
      S ⊆ C ∧ S.card = 2 ∧ enter.length ≤ Fintype.card σ ∧
      seed.length ≤ Fintype.card σ ∧ L ≤ Fintype.card σ ∧
      (∀ q, M.evalFrom q enter ∈ C) ∧ (∀ q ∈ S, M.evalFrom q seed = root) ∧
      (∀ T : Finset σ, T ⊆ C → 2 ≤ T.card → T.card < C.card →
        ∃ (U : Finset σ) (w : List α), U ⊆ C ∧ T.card < U.card ∧ w.length ≤ L ∧
          ∀ q ∈ U, M.evalFrom q w ∈ T) ∧
      enter.length + (C.card - 2) * L + seed.length ≤ (Fintype.card σ - 1)^2) →
    (¬ ∃ A : Finset α, (∃ w : List α, (∀ a ∈ w, a ∈ A) ∧ M.IsSynchronizingWord w) ∧
      ∀ q : σ, Nat.card {t : σ × A // M.step t.1 t.2.1 = q} = A.card) →
    (∀ a : α, (Set.range fun q => M.step q a).ncard + 2 ≤ Fintype.card σ) →
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ - 1)^2

theorem main : H1 → H2 → OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R2.H2 := by
  intro h1 h2 α σ _ M h7 hsync hsc hhard hno3 hnobij hcert
  by_cases he : ∃ A : Finset α, (∃ w : List α, (∀ a ∈ w, a ∈ A) ∧ M.IsSynchronizingWord w) ∧
      ∀ q : σ, Nat.card {t : σ × A // M.step t.1 t.2.1 = q} = A.card
  · obtain ⟨A, hA, heA⟩ := he
    exact sub_eulerian M A hA heA
  · by_cases hd : ∃ a : α, (Set.range fun q => M.step q a).ncard + 1 = Fintype.card σ
    · exact h1 M h7 hsync hsc hhard hno3 hnobij hcert he hd
    · refine h2 M h7 hsync hsc hhard hno3 hnobij hcert he fun a => ?_
      have hle : (Set.range fun q => M.step q a).ncard ≤ Fintype.card σ := by
        rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ]
        exact Set.ncard_le_ncard (Set.subset_univ _)
      have hne : (Set.range fun q => M.step q a).ncard ≠ Fintype.card σ := by
        intro heq
        apply hnobij
        refine ⟨a, ?_⟩
        have hs : Function.Surjective (fun q => M.step q a) := by
          intro y
          have hu : Set.range (fun q => M.step q a) = Set.univ := by
            apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
            · rw [Set.ncard_univ, Nat.card_eq_fintype_card, heq]
          have hy : y ∈ Set.range (fun q => M.step q a) := hu ▸ Set.mem_univ y
          exact hy
        exact ⟨Finite.injective_iff_surjective.mpr hs, hs⟩
      have : (Set.range fun q => M.step q a).ncard + 1 ≠ Fintype.card σ := fun h => hd ⟨a, h⟩
      omega

end OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R2_H2_R1
