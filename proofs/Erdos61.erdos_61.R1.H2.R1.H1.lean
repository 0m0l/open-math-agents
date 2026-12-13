import OMAReductions.R_Erdos61_erdos_61_R1_H2_R1

open Erdos61 SimpleGraph

private lemma connected_or_compl_connected {m : ℕ} (hm : 1 ≤ m) (H : SimpleGraph (Fin m)) :
    H.Connected ∨ Hᶜ.Connected := by
  by_cases hconn : H.Connected
  · exact Or.inl hconn
  · right
    have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    have hnot : ∃ u v : Fin m, ¬ H.Reachable u v := by
      by_contra hall
      push Not at hall
      exact hconn ⟨hall⟩
    obtain ⟨u, v, huv⟩ := hnot
    have huv_ne : u ≠ v := fun h => huv (h ▸ Reachable.refl u)
    have huv_c : Hᶜ.Adj u v := ⟨huv_ne, fun hadj => huv hadj.reachable⟩
    refine ⟨fun x y => ?_⟩
    have hreach_u : ∀ z : Fin m, Hᶜ.Reachable u z := by
      intro z
      by_cases hzu : H.Reachable u z
      · have hzv : ¬ H.Reachable v z := fun h => huv (hzu.trans h.symm)
        have hzv_ne : v ≠ z := fun h => hzv (h ▸ Reachable.refl v)
        have hzv_c : Hᶜ.Adj v z := ⟨hzv_ne, fun hadj => hzv hadj.reachable⟩
        exact huv_c.reachable.trans hzv_c.reachable
      · have hzu_ne : u ≠ z := fun h => hzu (h ▸ Reachable.refl u)
        have hzu_c : Hᶜ.Adj u z := ⟨hzu_ne, fun hadj => hzu hadj.reachable⟩
        exact hzu_c.reachable
    exact (hreach_u x).symm.trans (hreach_u y)

private lemma isErdosHajnalLowerBound_compl {m : ℕ} {H : SimpleGraph (Fin m)} {f : ℕ → ℝ}
    (h : IsErdosHajnalLowerBound Hᶜ f) : IsErdosHajnalLowerBound H f := by
  refine h.mono ?_
  intro n hn G hno
  have hno_c : ¬ ∃ g : Fin m ↪ Fin n, Hᶜ = Gᶜ.comap g := by
    rintro ⟨g, hg⟩
    apply hno
    refine ⟨g, ?_⟩
    ext a b
    have hab := congrArg (fun K : SimpleGraph (Fin m) => K.Adj a b) hg
    simp only [compl_adj, comap_adj] at hab
    by_cases hne : a = b
    · subst hne; exact ⟨fun h => (H.loopless.irrefl a h).elim, fun h => (G.loopless.irrefl (g a) h).elim⟩
    · have hne' : g a ≠ g b := fun heq => hne (g.injective heq)
      simp [hne, hne'] at hab
      tauto
  rcases hn Gᶜ hno_c with hind | hcliq
  · right
    rwa [SimpleGraph.indepNum_compl] at hind
  · left
    rwa [SimpleGraph.cliqueNum_compl] at hcliq

theorem OMA.solution : OMA.R_Erdos61_erdos_61_R1_H2_R1.H1 := by
  intro h2 m H hne_top hne_bot
  have hm3 : 3 ≤ m := by
    by_contra hlt
    interval_cases m
    · apply hne_bot; ext a b; exact Fin.elim0 a
    · apply hne_bot; ext a b
      have : a = b := Subsingleton.elim a b
      subst this; simp
    · by_cases h01 : H.Adj 0 1
      · apply hne_top; ext a b
        fin_cases a <;> fin_cases b <;> simp [h01, h01.symm]
      · apply hne_bot; ext a b
        fin_cases a <;> fin_cases b <;> simp [h01]
        exact fun h => h01 h.symm
  rcases connected_or_compl_connected (by omega) H with hconn | hconn_c
  · obtain ⟨k, hk⟩ := h2 m H hm3 hne_top hne_bot hconn
    exact ⟨1 / ((k : ℝ) + 1), by positivity, hk⟩
  · have hne_top_c : Hᶜ ≠ ⊤ := fun h => hne_bot (by rw [← compl_compl H, h, compl_top])
    have hne_bot_c : Hᶜ ≠ ⊥ := fun h => hne_top (by rw [← compl_compl H, h, compl_bot])
    obtain ⟨k, hk⟩ := h2 m Hᶜ hm3 hne_top_c hne_bot_c hconn_c
    exact ⟨1 / ((k : ℝ) + 1), by positivity, isErdosHajnalLowerBound_compl hk⟩
