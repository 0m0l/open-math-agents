import OMAStatements.S_oeis_a008934
open Fin
open Nat
open Finset

open OMA.S_oeis_a008934

namespace TournamentCount

abbrev Chain (m s : ℕ) :=
  {f : Fin (m + 1) → ℕ // f 0 = s ∧
    ∀ j : Fin m, f j.castSucc < f j.succ ∧ f j.succ ≤ 2 * f j.castSucc}

def splitFirst (m s : ℕ) :
    Chain (m + 1) s ≃ (Σ t : Finset.Ioc s (2 * s), Chain m t.1) where
  toFun f := by
    have h := f.2.2 0
    change f.1 0 < f.1 1 ∧ f.1 1 ≤ 2 * f.1 0 at h
    rw [f.2.1] at h
    exact ⟨⟨f.1 1, mem_Ioc.2 h⟩,
      ⟨fun i => f.1 i.succ, rfl, fun j => f.2.2 j.succ⟩⟩
  invFun
    | ⟨t, f⟩ => ⟨Fin.cons s f.1, by
        refine ⟨rfl, ?_⟩
        intro j
        refine Fin.cases ?_ (fun i => ?_) j
        · simpa [cons_zero, cons_one, f.2.1] using Finset.mem_Ioc.1 t.2
        · exact f.2.2 i⟩
  left_inv f := by
    apply Subtype.ext
    change Fin.cons s (tail f.1) = f.1
    simpa only [f.2.1] using Fin.cons_self_tail f.1
  right_inv := by
    rintro ⟨⟨t, ht⟩, ⟨f, hf, h⟩⟩
    change f 0 = t at hf
    subst t
    rfl

instance zeroSubsingleton (s : ℕ) : Subsingleton (Chain 0 s) :=
  ⟨fun f g => Subtype.ext (funext fun i => by
    rw [show i = 0 from @Subsingleton.elim (Fin 1) _ i 0]
    exact f.2.1.trans g.2.1.symm)⟩

instance finiteChain (m s : ℕ) : Finite (Chain m s) := by
  induction m generalizing s with
  | zero => infer_instance
  | succ m ih =>
    let (t : Finset.Ioc s (2 * s)) : Finite (Chain m t.1) := ih _
    exact Finite.of_equiv _ (splitFirst m s).symm

lemma card_chain (m s : ℕ) : Nat.card (Chain m s) = nest m s := by
  classical
  induction m generalizing s with
  | zero =>
    exact card_of_subsingleton ⟨fun _ => s, rfl, elim0⟩
  | succ m ih =>
    rw [card_congr (splitFirst m s), Nat.card_sigma, nest]
    simp_rw [ih]
    rw [sum_coe_sort]
    apply sum_nbij' (fun t => t - s) (fun i => s + i)
    all_goals
      intro x hx
      simp only [mem_Ioc, mem_Icc] at *
    all_goals first | omega | congr 1 <;> omega

end TournamentCount

theorem OMA.solution : type_of% @OMA.S_oeis_a008934.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  change Nat.card (TournamentCount.Chain (m + 1) 1) = nest m 2
  rw [TournamentCount.card_chain, nest]
  simp
