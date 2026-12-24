import OMAReductions.R_opg_diagonal_ramsey_numbers_R3
import Mathlib

open OMA.S_opg_diagonal_ramsey_numbers

private lemma top_isContained_of_clique {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (f : Fin m → V) (hf : ∀ i j : Fin m, i ≠ j → G.Adj (f i) (f j)) :
    (⊤ : SimpleGraph (Fin m)).IsContained G :=
  ⟨{ toHom := { toFun := f, map_rel' := fun {i j} h => hf i j h }
     injective' := fun i j hij => by
       by_contra hne
       have hadj := hf i j hne
       change f i = f j at hij
       rw [hij] at hadj
       exact G.loopless.irrefl _ hadj }⟩

private lemma compl_comap_of_injective {V W : Type*} {G : SimpleGraph W} {g : V → W}
    (hg : Function.Injective g) : (G.comap g)ᶜ = Gᶜ.comap g := by
  ext x y
  simp [SimpleGraph.compl_adj, hg.ne_iff]

private lemma clique_lift_comap {V : Type*} {G : SimpleGraph V} {k m : ℕ}
    {g : Fin m → V}
    (h : (⊤ : SimpleGraph (Fin k)).IsContained (G.comap g)) :
    (⊤ : SimpleGraph (Fin k)).IsContained G := by
  obtain ⟨f⟩ := h
  exact top_isContained_of_clique (fun i => g (f i)) (fun i j hij => f.toHom.map_rel hij)

private lemma clique_extend_comap {V : Type*} {G : SimpleGraph V} {k m : ℕ}
    {v₀ : V} {g : Fin m → V} (hg : ∀ i, G.Adj v₀ (g i))
    (h : (⊤ : SimpleGraph (Fin k)).IsContained (G.comap g)) :
    (⊤ : SimpleGraph (Fin (k + 1))).IsContained G := by
  obtain ⟨f⟩ := h
  refine top_isContained_of_clique (Fin.cases v₀ (fun i => g (f i))) (fun i j => ?_)
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · intro hne; exact absurd rfl hne
  · intro _; exact hg (f j)
  · intro _; exact (hg (f i)).symm
  · intro hne
    exact f.toHom.map_rel (show (⊤ : SimpleGraph (Fin k)).Adj i j from fun hij =>
      hne (congrArg Fin.succ hij))

private theorem ramsey_asym : ∀ s a b : ℕ, a + b = s →
    ∀ {N : ℕ}, (a + b).choose a ≤ N → ∀ C : SimpleGraph (Fin N),
    (⊤ : SimpleGraph (Fin (a + 1))).IsContained C ∨
    (⊤ : SimpleGraph (Fin (b + 1))).IsContained Cᶜ := by
  intro s
  induction s with
  | zero =>
    intro a b hab N hN C
    have ha : a = 0 := by omega
    subst ha
    have hpos : 0 < N := by
      have : 1 ≤ N := by simpa using hN
      omega
    exact Or.inl (top_isContained_of_clique (fun _ => ⟨0, hpos⟩)
      (fun i j hij => absurd (Fin.ext (by omega)) hij))
  | succ s ih =>
    intro a b hab N hN C
    cases a with
    | zero =>
      have hpos : 0 < N := by
        have : 1 ≤ N := by simpa using hN
        omega
      exact Or.inl (top_isContained_of_clique (fun _ => ⟨0, hpos⟩)
        (fun i j hij => absurd (Fin.ext (by omega)) hij))
    | succ a' =>
      cases b with
      | zero =>
        have hpos : 0 < N := by
          have : 1 ≤ N := by simpa using hN
          omega
        exact Or.inr (top_isContained_of_clique (fun _ => ⟨0, hpos⟩)
          (fun i j hij => absurd (Fin.ext (by omega)) hij))
      | succ b' =>
        classical
        have hsum : (a' + 1 + (b' + 1)).choose (a' + 1) =
            (a' + (b' + 1)).choose a' + ((a' + 1) + b').choose (a' + 1) := by
          have h1 : a' + 1 + (b' + 1) = s + 1 := by omega
          have h2 : a' + (b' + 1) = s := by omega
          have h3 : (a' + 1) + b' = s := by omega
          rw [h1, h2, h3, Nat.choose_succ_succ]
        have hpos1 : 1 ≤ (a' + (b' + 1)).choose a' := Nat.choose_pos (by omega)
        have hpos2 : 1 ≤ ((a' + 1) + b').choose (a' + 1) := Nat.choose_pos (by omega)
        have hN2 : 2 ≤ N := by omega
        let v₀ : Fin N := ⟨0, by omega⟩
        let S : Finset (Fin N) := Finset.univ.erase v₀
        let S₁ : Finset (Fin N) := S.filter (fun v => C.Adj v₀ v)
        let S₂ : Finset (Fin N) := S.filter (fun v => ¬ C.Adj v₀ v)
        have hScard : S.card = N - 1 := by
          simp [S]
        have hpart : S₁.card + S₂.card = N - 1 := by
          rw [← hScard]
          exact Finset.card_filter_add_card_filter_not (s := S) (p := fun v => C.Adj v₀ v)
        by_cases h1 : (a' + (b' + 1)).choose a' ≤ S₁.card
        · let g : Fin S₁.card → Fin N := fun i => (S₁.equivFin.symm i).1
          have hg_inj : Function.Injective g :=
            Subtype.val_injective.comp S₁.equivFin.symm.injective
          have hg_adj : ∀ i, C.Adj v₀ (g i) := fun i =>
            (Finset.mem_filter.mp (S₁.equivFin.symm i).2).2
          rcases ih a' (b' + 1) (by omega) h1 (C.comap g) with hL | hR
          · exact Or.inl (clique_extend_comap hg_adj hL)
          · rw [compl_comap_of_injective hg_inj] at hR
            exact Or.inr (clique_lift_comap hR)
        · have h2 : ((a' + 1) + b').choose (a' + 1) ≤ S₂.card := by omega
          let g : Fin S₂.card → Fin N := fun i => (S₂.equivFin.symm i).1
          have hg_inj : Function.Injective g :=
            Subtype.val_injective.comp S₂.equivFin.symm.injective
          have hg_cadj : ∀ i, Cᶜ.Adj v₀ (g i) := fun i => by
            have hmem := Finset.mem_filter.mp (S₂.equivFin.symm i).2
            have hne : g i ≠ v₀ := (Finset.mem_erase.mp hmem.1).1
            exact ⟨hne.symm, hmem.2⟩
          rcases ih (a' + 1) b' (by omega) h2 (C.comap g) with hL | hR
          · exact Or.inl (clique_lift_comap hL)
          · rw [compl_comap_of_injective hg_inj] at hR
            exact Or.inr (clique_extend_comap hg_cadj hR)

theorem OMA.solution : OMA.R_opg_diagonal_ramsey_numbers_R3.H2 := by
  intro k
  exact Nat.sInf_le (fun C => ramsey_asym (k + k) k k rfl (by simp [two_mul]) C)
