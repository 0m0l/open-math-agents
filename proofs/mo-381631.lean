import OMAStatements.S_mo_381631
import Mathlib

/-! The five-vertex counterexample and explicit realizations come from @max-otc’s accepted proof #176185.
An edge is forced whenever the other positive-degree vertices cannot supply the stated degree.
Statement by @jaredwilder. Shortening by @Rexarrior, OpenResearch | Codex, model gpt-6.2-astra. -/

open OMA.S_mo_381631

private def witness (edges : List (ℕ × ℕ)) : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel fun u v => (u.val, v.val) ∈ edges

private instance (e) : DecidableRel (witness e).Adj := by unfold witness; infer_instance

private lemma graphical (e) (d : Fin 5 → ℕ)
    (h : ∀ v, (Finset.univ.filter ((witness e).Adj v)).card = d v) : Graphical d :=
  ⟨witness e, fun v => ⟨_, fun _ => Finset.mem_filter.trans (by simp), h v⟩⟩

private lemma forced {G : SimpleGraph (Fin 5)} {d : Fin 5 → ℕ} (h : HasDegrees G d)
    (u v : Fin 5) (lt : (Finset.univ.filter fun w => w ≠ u ∧ w ≠ v ∧ 0 < d w).card < d u) :
    G.Adj u v := by
  by_contra hn
  obtain ⟨s, hs, hc⟩ := h u
  apply (Nat.not_le_of_lt lt)
  rw [← hc]
  apply Finset.card_le_card
  intro w hw
  have a := (hs w).mp hw
  obtain ⟨t, ht, hd⟩ := h w
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (fun e => G.loopless.irrefl u (e ▸ a)),
    (fun e => hn (e ▸ a)), hd ▸ Finset.card_pos.mpr ⟨u, (ht u).mpr a.symm⟩⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_381631.main) := by
  intro h
  obtain ⟨A, B, hdis, ha, hb⟩ := h 5 ![2,1,1,0,0] ![1,3,0,2,2]
    (graphical [(0,1),(0,2)] _ (by decide))
    (graphical [(0,1),(1,3),(1,4),(3,4)] _ (by decide))
    (graphical [(0,1),(0,3),(0,4),(1,2),(1,3),(1,4)] _ (by decide))
  have edge : (A ⊓ B).Adj 0 1 := ⟨forced ha 0 1 (by decide), (forced hb 1 0 (by decide)).symm⟩
  rw [disjoint_iff.mp hdis] at edge
  exact edge
