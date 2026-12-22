import OMAStatements.S_mo_379654
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_379654.main := by
  intro V _ G hG hne
  obtain ⟨m, T₁, T₂, T₃, S₁, S₂, S₃, h1, h2, h3, hcov, t1, t2, t3, rfl⟩ := hne
  haveI : Nonempty V := hG.nonempty
  constructor
  · obtain ⟨F₁, hTF₁, hF₁G, hF₁⟩ := hG.exists_isTree_le_of_le_of_isAcyclic h1 t1.2.1
    obtain ⟨F₂, hTF₂, hF₂G, hF₂⟩ := hG.exists_isTree_le_of_le_of_isAcyclic h2 t2.2.1
    obtain ⟨F₃, hTF₃, hF₃G, hF₃⟩ := hG.exists_isTree_le_of_le_of_isAcyclic h3 t3.2.1
    have hon : ∀ F : SimpleGraph V, F.IsTree → OMA.S_mo_379654.IsTreeOn F Set.univ :=
      fun F hF => ⟨Set.univ_nonempty, hF.isAcyclic, fun _ _ _ => ⟨trivial, trivial⟩,
        fun u _ v _ => hF.connected.preconnected u v⟩
    refine ⟨F₁, F₂, F₃, Set.univ, Set.univ, Set.univ, hF₁G, hF₂G, hF₃G,
      hcov.trans (sup_le_sup (sup_le_sup hTF₁ hTF₂) hTF₃), hon F₁ hF₁, hon F₂ hF₂, hon F₃ hF₃, ?_⟩
    rw [Set.ncard_univ]
    ring
  · rintro m ⟨U₁, U₂, U₃, R₁, R₂, R₃, -, -, -, -, -, -, -, rfl⟩
    have a := Set.ncard_le_card R₁
    have b := Set.ncard_le_card R₂
    have c := Set.ncard_le_card R₃
    omega
