import OMAStatements.S_mo_294628
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_294628

def proj (D : Tower) (n : Nat) : ∀ k, D.C (n+k) → D.C n
  | 0 => fun p => p
  | k+1 => fun p => proj D n k (D.res (n+k) p)

theorem proj_op (D : Tower) (n : Nat) : ∀ k U, D.Op n U → D.Op (n+k) (fun p => U (proj D n k p))
  | 0, _, h => h
  | k+1, U, h => D.cont (n+k) _ (proj_op D n k U h)

theorem proj_sec {D : Tower} (x : Section D) (n : Nat) : ∀ k, proj D n k (x.val (n+k)) = x.val n
  | 0 => rfl
  | k+1 => by
    show proj D n k (D.res (n+k) (x.val (n+k+1))) = _
    rw [x.compat, proj_sec x n k]

theorem lift (D : Tower) (N M : Nat) (h : N ≤ M) (V : D.C N → Prop) (hV : D.Op N V) :
    ∃ V', D.Op M V' ∧ ∀ x : Section D, V' (x.val M) ↔ V (x.val N) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨_, proj_op D N k V hV, fun x => by rw [proj_sec]⟩

theorem combine (D : Tower) : ∀ L : List (Test D),
    ∃ N V, D.Op N V ∧ ∀ x : Section D, V (x.val N) ↔ passes x L
  | [] => ⟨0, _, D.all 0, fun x => by simp [passes]⟩
  | t :: L => by
    obtain ⟨N, V, hV, hx⟩ := combine D L
    obtain ⟨V1, h1, e1⟩ := lift D t.n (max t.n N) (le_max_left _ _) t.U t.op
    obtain ⟨V2, h2, e2⟩ := lift D N (max t.n N) (le_max_right _ _) V hV
    refine ⟨_, _, D.inter _ V1 V2 h1 h2, fun x => ?_⟩
    simp only [passes, List.mem_cons, forall_eq_or_imp]
    rw [e1, e2, hx]
    rfl

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_294628.main := by
  intro D A B j f hd W hW ⟨x, hx⟩
  obtain ⟨L, hp, hL⟩ := hW x hx
  obtain ⟨N, V, hV, e⟩ := OMA_Helpers.combine D L
  obtain ⟨a, ha⟩ := hd N V hV ⟨_, (e (j x)).2 hp⟩
  exact ⟨a, hL _ ((e _).1 ha)⟩
