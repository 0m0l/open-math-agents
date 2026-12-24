import OMAStatements.S_mo_212380

-- Credit: @mjkang-estrella

namespace OMA.P212380

open SimpleGraph

/-- general gluing graph -/
def gG {H V : Type} (π : H → V) (σ : H → H) : SimpleGraph V :=
  SimpleGraph.fromRel fun i j => ∃ x, π x = i ∧ π (σ x) = j

lemma even_card_of_inv {H : Type} [Fintype H] [DecidableEq H] (σ : Equiv.Perm H)
    (h1 : ∀ x, σ (σ x) = x) (h2 : ∀ x, σ x ≠ x) : Even (Fintype.card H) := by
  let f : Function.End H := (σ : H → H)
  have hf : f ^ 2 ^ 1 = 1 := by
    funext x; show σ (σ x) = x; exact h1 x
  have := Equiv.Perm.card_fixedPoints_modEq (p := 2) (n := 1) (hp := ⟨Nat.prime_two⟩) hf
  have h0 : Fintype.card (Function.fixedPoints f) = 0 := by
    rw [Fintype.card_eq_zero_iff]; exact ⟨fun ⟨x, hx⟩ => h2 x hx⟩
  rw [h0] at this
  exact Nat.even_iff.mpr this

lemma two_mul_edges_le {H V : Type} [Fintype H] [DecidableEq H] [Fintype V] [DecidableEq V]
    (π : H → V) (σ : H → H)
    (h1 : ∀ x, σ (σ x) = x) (h2 : ∀ x, σ x ≠ x) [DecidableRel (gG π σ).Adj] :
    2 * (gG π σ).edgeFinset.card ≤ Fintype.card H := by
  classical
  let g : H → Sym2 V := fun x => s(π x, π (σ x))
  have hc := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset H))
    (t := (Finset.univ : Finset (Sym2 V))) (f := g) (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ] at hc
  rw [hc]
  calc 2 * (gG π σ).edgeFinset.card
      = ∑ _e ∈ (gG π σ).edgeFinset, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ e ∈ (gG π σ).edgeFinset, (Finset.univ.filter (fun x => g x = e)).card := by
        apply Finset.sum_le_sum
        intro e he
        rw [mem_edgeFinset] at he
        induction e using Sym2.ind with
        | h i j =>
        rw [mem_edgeSet, gG, fromRel_adj] at he
        obtain ⟨_, hr⟩ := he
        have : ∃ x, g x = s(i, j) := by
          rcases hr with ⟨x, hx, hy⟩ | ⟨x, hx, hy⟩
          · exact ⟨x, by simp [g, hx, hy]⟩
          · exact ⟨x, by simp [g, hx, hy, Sym2.eq_swap]⟩
        obtain ⟨x, hx⟩ := this
        have hx' : g (σ x) = s(i, j) := by
          rw [← hx]; simp only [g, h1]; exact Sym2.eq_swap
        have : ({x, σ x} : Finset H) ⊆ Finset.univ.filter (fun y => g y = s(i, j)) := by
          intro y hy; simp at hy; rcases hy with rfl | rfl <;> simp [hx, hx']
        calc 2 = ({x, σ x} : Finset H).card := by
              rw [Finset.card_pair (h2 x).symm]
          _ ≤ _ := Finset.card_le_card this
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; omega)

lemma nec {H : Type} [Fintype H] [DecidableEq H] {k : ℕ} (π : H → Fin k) (σ : Equiv.Perm H)
    (h1 : ∀ x, σ (σ x) = x) (h2 : ∀ x, σ x ≠ x) (hc : (gG π σ).Connected) :
    Even (Fintype.card H) ∧ 2 * k ≤ Fintype.card H + 2 := by
  classical
  refine ⟨even_card_of_inv σ h1 h2, ?_⟩
  have a := hc.card_vert_le_card_edgeSet_add_one
  have b := two_mul_edges_le π σ h1 h2
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_eq_fintype_card,
    ← SimpleGraph.edgeFinset_card] at a
  omega

lemma fpf_exists {H : Type} [Fintype H] (he : Even (Fintype.card H)) :
    ∃ σ : Equiv.Perm H, (∀ x, σ (σ x) = x) ∧ (∀ x, σ x ≠ x) := by
  obtain ⟨m, hm⟩ := he
  let ψ : H ≃ Fin m ⊕ Fin m := (Fintype.equivFinOfCardEq hm).trans finSumFinEquiv.symm
  refine ⟨ψ.trans ((Equiv.sumComm _ _).trans ψ.symm), ?_, ?_⟩
  · intro x; simp
  · intro x hx
    simp only [Equiv.trans_apply] at hx
    have := congrArg ψ hx
    rw [Equiv.apply_symm_apply] at this
    rcases h : ψ x with y | y <;> rw [h] at this <;> simp at this

end OMA.P212380

namespace OMA.P212380
open SimpleGraph

lemma reach_step {H V : Type} (π : H → V) (σ : H → H) (x : H) :
    (gG π σ).Reachable (π x) (π (σ x)) := by
  by_cases h : π x = π (σ x)
  · rw [h]
  · exact Adj.reachable (by rw [gG, fromRel_adj]; exact ⟨h, Or.inl ⟨x, rfl, rfl⟩⟩)

lemma suff (k : ℕ) : ∀ (H : Type) [Fintype H] [DecidableEq H] (π : H → Fin (k + 1)),
    (1 ≤ k → ∀ i, ∃ x, π x = i) → Even (Fintype.card H) → 2 * (k + 1) ≤ Fintype.card H + 2 →
    ∃ σ : Equiv.Perm H, (∀ x, σ (σ x) = x) ∧ (∀ x, σ x ≠ x) ∧ (gG π σ).Connected := by
  induction k with
  | zero =>
    intro H _ _ π _ he _
    obtain ⟨σ, h1, h2⟩ := fpf_exists he
    refine ⟨σ, h1, h2, ?_⟩
    rw [connected_iff]
    refine ⟨fun u v => ?_, ⟨0⟩⟩
    rw [show u = v from Fin.ext (by omega)]
  | succ k ih =>
    intro H _ _ π hfib he hcard
    have hfib := hfib (by omega)
    set L : Fin (k + 2) := Fin.last (k + 1) with hL
    obtain ⟨a, ha⟩ := hfib L
    have claim : ∃ j : Fin (k + 1), ∃ b, π b = Fin.castSucc j ∧
        (1 ≤ k → ∃ c, c ≠ a ∧ c ≠ b ∧ (π c = L ∨ π c = Fin.castSucc j)) := by
      by_cases h : ∃ c, π c = L ∧ c ≠ a
      · obtain ⟨c, hc, hca⟩ := h
        obtain ⟨b, hb⟩ := hfib (Fin.castSucc 0)
        refine ⟨0, b, hb, fun _ => ⟨c, hca, ?_, Or.inl hc⟩⟩
        rintro rfl; rw [hc] at hb; exact Fin.castSucc_ne_last _ hb.symm
      by_cases h2 : ∃ j b c, π b = Fin.castSucc j ∧ π c = Fin.castSucc j ∧ c ≠ b
      · obtain ⟨j, b, c, hb, hc, hcb⟩ := h2
        refine ⟨j, b, hb, fun _ => ⟨c, ?_, hcb, Or.inr hc⟩⟩
        rintro rfl; rw [ha] at hc; exact Fin.castSucc_ne_last _ hc.symm
      by_cases hk : k = 0
      · obtain ⟨b, hb⟩ := hfib (Fin.castSucc 0)
        exact ⟨0, b, hb, fun h => by omega⟩
      exfalso
      have hinj : Function.Injective π := by
        intro x y hxy
        by_cases hx : π x = L
        · have hx' : x = a := by by_contra hne; exact h ⟨x, hx, hne⟩
          have hy' : y = a := by by_contra hne; exact h ⟨y, hxy ▸ hx, hne⟩
          rw [hx', hy']
        · have := Fin.exists_castSucc_eq.mpr hx
          obtain ⟨j, hj⟩ := this
          by_contra hne
          exact h2 ⟨j, x, y, hj.symm, hxy ▸ hj.symm, Ne.symm hne⟩
      have := Fintype.card_le_of_injective π hinj
      rw [Fintype.card_fin] at this
      omega
    obtain ⟨j, b, hb, hc⟩ := claim
    have hab : a ≠ b := by
      rintro rfl; rw [ha] at hb; exact Fin.castSucc_ne_last _ hb.symm
    let H' := {x : H // x ≠ a ∧ x ≠ b}
    have hcardH' : Fintype.card H' + 2 = Fintype.card H := by
      have e1 : Fintype.card H' = (Finset.univ.filter fun x : H => x ≠ a ∧ x ≠ b).card :=
        Fintype.card_subtype _
      have e2 : (Finset.univ.filter fun x : H => x ≠ a ∧ x ≠ b) = Finset.univ \ {a, b} := by
        ext x; simp
      rw [e1, e2, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_pair hab,
        Finset.card_univ]
      have : 2 ≤ Fintype.card H := by
        have := Finset.card_le_univ ({a, b} : Finset H)
        rwa [Finset.card_pair hab] at this
      omega
    let f : Fin (k + 2) → Fin (k + 1) := fun i => if h : i = L then j else i.castPred h
    have hfL : f L = j := by simp [f]
    have hfc : ∀ i : Fin (k + 1), f (Fin.castSucc i) = i := by
      intro i; have : Fin.castSucc i ≠ L := Fin.castSucc_ne_last i
      simp [f, this]
    let π' : H' → Fin (k + 1) := fun x => f (π x.1)
    have hfib' : 1 ≤ k → ∀ i, ∃ x, π' x = i := by
      intro hk1 i
      by_cases hij : i = j
      · obtain ⟨c, hca, hcb, hcc⟩ := hc hk1
        refine ⟨⟨c, hca, hcb⟩, ?_⟩
        rcases hcc with h | h <;> simp only [π', h, hfL, hfc, hij]
      · obtain ⟨y, hy⟩ := hfib (Fin.castSucc i)
        refine ⟨⟨y, ?_, ?_⟩, by simp only [π', hy, hfc]⟩
        · rintro rfl; rw [ha] at hy; exact Fin.castSucc_ne_last _ hy.symm
        · rintro rfl; rw [hb] at hy; exact hij (Fin.castSucc_injective _ hy).symm
    have he' : Even (Fintype.card H') := by
      have : Fintype.card H = Fintype.card H' + 2 := hcardH'.symm
      rw [this, Nat.even_add] at he; exact he.mpr even_two
    obtain ⟨σ', h1', h2', hc'⟩ := ih H' π' hfib' he' (by omega)
    let s : H → H := fun x =>
      if h : x = a then b else if h' : x = b then a else (σ' ⟨x, h, h'⟩).1
    have hs1 : ∀ x, s (s x) = x := by
      intro x
      by_cases hxa : x = a
      · subst hxa; simp [s, hab.symm]
      by_cases hxb : x = b
      · subst hxb; simp [s, hab]
      have hp := (σ' ⟨x, hxa, hxb⟩).2
      simp only [s, hxa, hxb, dif_neg, not_false_eq_true, hp.1, hp.2]
      rw [h1']
    have hs2 : ∀ x, s x ≠ x := by
      intro x
      by_cases hxa : x = a
      · subst hxa; simp [s, hab.symm]
      by_cases hxb : x = b
      · rw [hxb]; simp [s, hab, Ne.symm hab]
      simp only [s, hxa, hxb, dif_neg, not_false_eq_true]
      intro h
      exact h2' ⟨x, hxa, hxb⟩ (Subtype.ext h)
    let σ : Equiv.Perm H := Function.Involutive.toPerm s hs1
    refine ⟨σ, hs1, hs2, ?_⟩
    have hσ : ∀ x, σ x = s x := fun _ => rfl
    -- connectivity
    set G := gG π σ
    have hadjL : G.Reachable L (Fin.castSucc j) := by
      have := reach_step π σ a
      rwa [hσ, show s a = b by simp [s], ha, hb] at this
    have hv : ∀ v, G.Reachable v (Fin.castSucc (f v)) := by
      intro v
      by_cases hvL : v = L
      · rw [hvL, hfL]; exact hadjL
      · rw [show f v = v.castPred hvL by simp [f, hvL], Fin.castSucc_castPred]
    have hedge : ∀ u w, (gG π' σ').Adj u w → G.Reachable (Fin.castSucc u) (Fin.castSucc w) := by
      have key : ∀ x' : H', G.Reachable (Fin.castSucc (π' x')) (Fin.castSucc (π' (σ' x'))) := by
        intro x'
        have hsx : s x'.1 = (σ' x').1 := by
          simp only [s, x'.2.1, x'.2.2, dif_neg, not_false_eq_true] <;> rfl
        have r := reach_step π σ x'.1
        rw [hσ, hsx] at r
        exact ((hv _).symm.trans r).trans (hv _)
      intro u w huw
      rw [gG, fromRel_adj] at huw
      rcases huw.2 with ⟨x', rfl, rfl⟩ | ⟨x', rfl, rfl⟩
      · exact key x'
      · exact (key x').symm
    have hlift : ∀ u w, (gG π' σ').Reachable u w →
        G.Reachable (Fin.castSucc u) (Fin.castSucc w) := by
      intro u w ⟨p⟩
      induction p with
      | nil => rfl
      | cons hadj _ ihp => exact (hedge _ _ hadj).trans ihp
    rw [connected_iff]
    refine ⟨fun v w => ?_, ⟨0⟩⟩
    exact ((hv v).trans (hlift _ _ (hc'.preconnected _ _))).trans (hv w).symm

end OMA.P212380

theorem OMA.solution : type_of% @OMA.S_mo_212380.main := by
  intro k hk n hn
  have hcardS : Fintype.card (Σ i : Fin k, Fin (n i)) = ∑ i, n i := by
    simp [Fintype.card_sigma]
  have hG : ∀ σ : Equiv.Perm (Σ i : Fin k, Fin (n i)),
      OMA.S_mo_212380.gluingGraph n σ = OMA.P212380.gG Sigma.fst σ := fun _ => rfl
  constructor
  · rintro ⟨σ, h1, h2, hc⟩
    rw [hG] at hc
    obtain ⟨⟨r, hr⟩, hle⟩ := OMA.P212380.nec Sigma.fst σ h1 h2 hc
    rw [hcardS] at hr hle
    exact ⟨r + 1, by omega, by omega⟩
  · rintro ⟨g, hg, hkg⟩
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨σ, h1, h2, hc⟩ := OMA.P212380.suff k (Σ i : Fin (k + 1), Fin (n i)) Sigma.fst
      (fun _ i => ⟨⟨i, ⟨0, hn i⟩⟩, rfl⟩) (by rw [hcardS]; exact ⟨g - 1, by omega⟩)
      (by rw [hcardS]; omega)
    exact ⟨σ, h1, h2, by rw [hG]; exact hc⟩
