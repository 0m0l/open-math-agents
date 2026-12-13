import OMAStatements.S_mo_323164
import Mathlib

namespace OMA.X323164

open OMA.S_mo_323164
open scoped symmDiff

def V : Finset Cell := {(-2, -1), (-2, 0), (-1, -1), (-1, 0), (-1, 1), (0, -1), (0, 0), (0, 1),
  (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (2, 2), (2, 3), (2, 4), (3, 3), (3, 4)}

abbrev s1 : State (Fin 1 × Bool) := initial 1

theorem per_black : (run 44 s1).black = s1.black := by decide +kernel

theorem per_ants : ∀ k, (run 44 s1).ants k = s1.ants k := by decide +kernel

theorem state_ext {ι : Type} (s r : State ι) (h1 : s.ants = r.ants) (h2 : s.black = r.black) :
    s = r := by
  cases s; cases r; simp_all

theorem per : run 44 s1 = s1 := state_ext _ _ (funext per_ants) per_black

theorem run_add (t : ℕ) : run (t + 44) s1 = run t s1 := by
  unfold run
  rw [Function.iterate_add_apply]
  exact congrArg _ per

theorem run_mod (t : ℕ) : run t s1 = run (t % 44) s1 := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases ht : t < 44
    · rw [Nat.mod_eq_of_lt ht]
    · obtain ⟨u, rfl⟩ : ∃ u, t = u + 44 := ⟨t - 44, by omega⟩
      rw [run_add, ih u (by omega), Nat.add_mod_right]

theorem inV_lt : ∀ t < 44, (∀ b, ((run t s1).ants (0, b)).cell ∈ V) ∧ (run t s1).black ⊆ V := by
  decide +kernel

theorem inV (t : ℕ) : (∀ b, ((run t s1).ants (0, b)).cell ∈ V) ∧ (run t s1).black ⊆ V := by
  rw [run_mod]; exact inV_lt _ (Nat.mod_lt _ (by norm_num))

theorem black22 : ∀ t < 44, 0 < t → (run t s1).black = ∅ → t = 22 := by decide +kernel

theorem ant22 : ((run 22 s1).ants (0, false)).heading = 1 := by decide +kernel

theorem Vsep : ∀ c ∈ V, ∀ c' ∈ V, c'.2 = c.2 → (c'.1 - c.1) % 4 = 0 → c' = c := by
  decide +kernel

theorem trans_inj (i j : ℕ) (c c' : Cell) (hc : c ∈ V) (hc' : c' ∈ V)
    (h : translate i c = translate j c') : i = j ∧ c = c' := by
  simp only [OMA.S_mo_323164.translate, Prod.mk.injEq] at h
  have e := Vsep c hc c' hc' h.2.symm (Int.emod_eq_zero_of_dvd ⟨(i : ℤ) - j, by linarith [h.1]⟩)
  subst e
  refine ⟨?_, rfl⟩
  have : (i : ℤ) = j := by linarith [h.1]
  exact_mod_cast this

def U {n : ℕ} (S : Finset Cell) : Finset Cell :=
  Finset.univ.biUnion (fun j : Fin n => S.image (translate j.val))

theorem memU {n : ℕ} (S : Finset Cell) (x : Cell) :
    x ∈ U (n := n) S ↔ ∃ j : Fin n, ∃ c ∈ S, translate j.val c = x := by
  simp [U]

theorem memU_tr {n : ℕ} (S : Finset Cell) (hS : S ⊆ V) (i : Fin n) (c : Cell) (hc : c ∈ V) :
    translate i.val c ∈ U (n := n) S ↔ c ∈ S := by
  rw [memU]
  constructor
  · rintro ⟨j, c', hc', h⟩
    have := trans_inj _ _ _ _ (hS hc') hc h
    rw [← this.2]; exact hc'
  · intro h; exact ⟨i, c, h, rfl⟩

theorem symmU {n : ℕ} (B O : Finset Cell) (hB : B ⊆ V) (hO : O ⊆ V) :
    U (n := n) B ∆ U (n := n) O = U (n := n) (B ∆ O) := by
  have hBO : B ∆ O ⊆ V := by
    intro x hx
    rcases Finset.mem_symmDiff.1 hx with h | h
    · exact hB h.1
    · exact hO h.1
  ext x
  by_cases hx : ∃ i : Fin n, ∃ c ∈ V, translate i.val c = x
  · obtain ⟨i, c, hc, rfl⟩ := hx
    rw [Finset.mem_symmDiff, memU_tr B hB i c hc, memU_tr O hO i c hc,
      memU_tr _ hBO i c hc, Finset.mem_symmDiff]
  · have h1 : ∀ S : Finset Cell, S ⊆ V → x ∉ U (n := n) S := by
      intro S hS hxS
      rw [memU] at hxS
      obtain ⟨j, c, hc, h⟩ := hxS
      exact hx ⟨j, c, hS hc, h⟩
    rw [Finset.mem_symmDiff]
    simp only [h1 B hB, h1 O hO, h1 _ hBO, false_and, or_self]

theorem adv_tr (bl : Bool) (i : ℕ) (a : Ant) :
    advance bl (translateAnt i a) = translateAnt i (advance bl a) := by
  cases a
  simp only [advance, translateAnt, OMA.S_mo_323164.translate, Ant.mk.injEq, Prod.mk.injEq, and_true, true_and]
  first | ring | (constructor <;> first | ring | rfl | trivial)

def Inv (n t : ℕ) : Prop :=
  (∀ i : Fin n, ∀ b, (run t (initial n)).ants (i, b) = translateAnt i.val ((run t s1).ants (0, b))) ∧
    (run t (initial n)).black = U (n := n) (run t s1).black

theorem run_succ {ι : Type} [Fintype ι] (t : ℕ) (s : State ι) : run (t + 1) s = step (run t s) := by
  unfold run; rw [Function.iterate_succ_apply']

theorem tr0 (a : Ant) : translateAnt 0 a = a := by
  cases a; simp [translateAnt, OMA.S_mo_323164.translate]

theorem inv (n : ℕ) : ∀ t, Inv n t := by
  intro t
  induction t with
  | zero =>
    refine ⟨fun i b => ?_, ?_⟩
    · simp only [run, Function.iterate_zero, id_eq, initial]
      simp [tr0]
    · ext x; simp [run, initial, U]
  | succ t ih =>
    obtain ⟨ihA, ihB⟩ := ih
    have hV := inV t
    refine ⟨fun i b => ?_, ?_⟩
    · rw [run_succ, run_succ]
      simp only [step]
      rw [ihA i b, ihB, adv_tr]
      congr 2
      exact decide_eq_decide.2 (memU_tr _ hV.2 i _ (hV.1 b))
    · rw [run_succ, run_succ]
      simp only [step]
      have hocc : occupied (run t (initial n)) = U (n := n) (occupied (run t s1)) := by
        unfold occupied
        ext x
        constructor
        · intro hx
          rw [Finset.mem_image] at hx
          obtain ⟨⟨i, b⟩, _, rfl⟩ := hx
          rw [memU]
          refine ⟨i, _, Finset.mem_image_of_mem _ (Finset.mem_univ ((0 : Fin 1), b)), ?_⟩
          rw [ihA i b]; rfl
        · intro hx
          rw [memU] at hx
          obtain ⟨i, c, hc, rfl⟩ := hx
          rw [Finset.mem_image] at hc
          obtain ⟨⟨k, b⟩, _, rfl⟩ := hc
          rw [Finset.mem_image]
          refine ⟨(i, b), Finset.mem_univ _, ?_⟩
          rw [ihA i b, Subsingleton.elim k 0]; rfl
      have hO : occupied (run t s1) ⊆ V := by
        intro x hx
        simp only [occupied, Finset.mem_image, Finset.mem_univ, true_and] at hx
        obtain ⟨⟨k, b⟩, rfl⟩ := hx
        rw [Subsingleton.elim k 0]; exact hV.1 b
      rw [hocc, ihB, symmU _ _ hV.2 hO]

end OMA.X323164

open OMA.S_mo_323164 OMA.X323164 in
theorem OMA.solution : type_of% @OMA.S_mo_323164.main := by
  intro n hn
  have hcell : ∀ t i b, ∃ c ∈ V, ((run t (initial n)).ants (i, b)).cell = translate i.val c := by
    intro t i b
    refine ⟨_, (inV t).1 b, ?_⟩
    rw [(inv n t).1 i b]; rfl
  refine ⟨⟨⟨by norm_num, ?_, ?_⟩, ?_⟩, ?_⟩
  · rw [(inv n 44).2, per]
    ext x; simp [U, initial]
  · have : (run 44 (initial n)).ants = (initial n).ants := by
      funext ⟨i, b⟩
      rw [(inv n 44).1 i b, per]
      simp [initial, tr0]
    rw [this]
  · rintro t ⟨ht0, hB, hA⟩
    by_contra hlt
    push Not at hlt
    have hB1 : (run t s1).black = ∅ := by
      rw [(inv n t).2] at hB
      by_contra hne
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 hne
      have : translate (⟨0, hn⟩ : Fin n).val x ∈ U (n := n) (run t s1).black :=
        (memU _ _).2 ⟨⟨0, hn⟩, x, hx, rfl⟩
      rw [hB] at this
      simp [initial] at this
    have h22 := black22 t hlt ht0 hB1
    subst h22
    have hmem : (run 22 (initial n)).ants (⟨0, hn⟩, false) ∈
        Finset.univ.image (run 22 (initial n)).ants := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    rw [hA] at hmem
    obtain ⟨⟨i, b⟩, _, hk⟩ := Finset.mem_image.1 hmem
    have := congrArg Ant.heading hk
    rw [(inv n 22).1 ⟨0, hn⟩ false] at this
    simp only [translateAnt] at this
    rw [ant22] at this
    cases b <;> simp [initial, translateAnt, blockAnt] at this
  · intro i j hij a b t u heq
    obtain ⟨c, hc, h1⟩ := hcell t i a
    obtain ⟨c', hc', h2⟩ := hcell u j b
    rw [h1, h2] at heq
    exact hij (Fin.ext (trans_inj _ _ _ _ hc hc' heq).1)
