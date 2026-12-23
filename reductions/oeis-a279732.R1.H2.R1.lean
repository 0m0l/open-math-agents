import OMAReductions.R_oeis_a279732_R1

/-!
Réduction du problème des retours de la suite A279732 de Rémy Sigrist.
Une graine est un bloc où toute trajectoire de coût pondéré atteint le bord
sans le dépasser. H1 transporte cette propriété finie jusqu'à un bloc de
la suite canonique. H2 demande des graines à des poids arbitrairement grands.
-/
namespace OMA.R_oeis_a279732_R1_H2_R1

/-- Localisation d'un retour nul à partir d'une seule graine de poids d. -/
def H1 : Prop :=
  ∃ A C r : ℕ → ℕ, A 0 = 0 ∧ C 0 = 0 ∧ r 0 = 0 ∧
    (∀ b u : ℕ, 0 < b → u ≤ b →
      let x := b * (b + 1) / 2 + u
      A x = b + A u ∧ C x = b + C u + A u) ∧
    (∀ j : ℕ, ∃ h : ℕ, j + 1 = h * (h + 1) / 2 + C (r j) + r (j + 1) ∧
      r (j + 1) ≤ h) ∧
    ∀ d K : ℕ, (let F := fun x => C x + d * A x
      (∀ x ≤ K, F x + d * (d + 1) + 1 ≤ K) ∧
      ∀ (h : ℕ) (x : ℕ → ℕ), (∀ i ≤ h, x i < K) →
        (∀ i < h, x (i + 1) + F (x i) = K + i) → h ≤ F (x h)) →
      let B := (fun k : ℕ => k * (k + 1) / 2 + k)^[d] K
      ∃ j : ℕ, d + K ≤ j ∧ B * (B + 1) / 2 ≤ j ∧ j < (B + 1) * (B + 2) / 2 ∧ r j = 0

/-- Existence de blocs forçants pour des poids non bornés. -/
def H2 : Prop :=
  ∀ A C : ℕ → ℕ, A 0 = 0 → C 0 = 0 →
    (∀ b u : ℕ, 0 < b → u ≤ b →
      let x := b * (b + 1) / 2 + u
      A x = b + A u ∧ C x = b + C u + A u) →
    ∀ N : ℕ, ∃ d K : ℕ, N < d ∧ (let F := fun x => C x + d * A x
      (∀ x ≤ K, F x + d * (d + 1) + 1 ≤ K) ∧
      ∀ (h : ℕ) (x : ℕ → ℕ), (∀ i ≤ h, x i < K) →
        (∀ i < h, x (i + 1) + F (x i) = K + i) → h ≤ F (x h))

theorem main : H1 → H2 → OMA.R_oeis_a279732_R1.H2 := by
  rintro ⟨A,C,r,hA,hC,hr,hcost,hstep,htransport⟩ hseeds
  refine ⟨A,C,r,hA,hC,hr,hcost,hstep,?_⟩
  intro N
  obtain ⟨d,K,hd,hs⟩ := hseeds A C hA hC hcost N
  obtain ⟨j,hj,_,_,hz⟩ := htransport d K hs
  exact ⟨j,by omega,hz⟩

end OMA.R_oeis_a279732_R1_H2_R1
