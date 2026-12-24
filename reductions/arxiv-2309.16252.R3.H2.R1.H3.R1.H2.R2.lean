import OMAReductions.R_arxiv_2309_16252_R3_H2_R1_H3_R1

/-!
# Lifting bounded conjugate generation across towers of nilpotent layers
-- Credit: @magnusbjorklof

H1 gives one list of conjugators for every supplement and every
normal series of height h in the same d-generated perfect group.
The factor at i is expressed as a quotient of a finite nilpotent
group by allowing the displayed kernel to lie inside the previous term.
H2 only needs generation modulo a series of uniformly bounded height.
The series itself can depend on the subgroup being tested.
-/

namespace OMA.R_arxiv_2309_16252_R3_H2_R1_H3_R1_H2_R2
open Function

def H1 : Prop :=
  ∀ (d h : ℕ) (G : Type) [Group G] [Finite G], commutator G = ⊤ →
    (∃ s : Finset G, s.card ≤ d ∧ Subgroup.closure (s : Set G) = ⊤) →
    ∃ c : Fin ((d+1)^h) → G, ∀ (K : Subgroup G) (N : ℕ → Subgroup G),
      N 0 = ⊥ → (∀ i, (N i).Normal) → (∀ i < h, N i ≤ N (i+1)) →
      (∀ i < h, ∃ (A : Type) (_ : Group A) (_ : Finite A) (_ : Group.IsNilpotent A)
        (p : N (i+1) →* A), Surjective p ∧ ∀ x : N (i+1), p x = 1 → (x : G) ∈ N i) →
      K ⊔ N h = ⊤ → (⨆ i, K.map (MulAut.conj (c i)).toMonoidHom) = ⊤

def H2 : Prop :=
  ∀ d r : ℕ, 2 ≤ d → 2 ≤ r → ∃ m h : ℕ,
    ∀ (G : Type) [Group G] [Finite G], commutator G = ⊤ →
    (∃ s : Finset G, s.card ≤ d ∧ Subgroup.closure (s : Set G) = ⊤) →
    ∃ (I : Type) (_ : Finite I) (S : I → Type) (_ : ∀ i, Group (S i))
      (_ : ∀ i, Finite (S i)) (_ : ∀ i, IsSimpleGroup (S i))
      (J : I → Type) (_ : ∀ i, Finite (J i)) (_ : ∀ i, Nonempty (J i))
      (p : G →* (∀ a : Σ i, J i, S a.1)),
      (∀ i, commutator (S i) = ⊤) ∧ (∀ i j, i ≠ j → ¬ Nonempty (S i ≃* S j)) ∧
      Surjective p ∧ ∀ K : Subgroup G, K.map p = ⊤ →
        (∃ v : Finset G, v.card ≤ r ∧ Subgroup.closure (v : Set G) = K) →
          ∃ (a : Fin m → G) (N : ℕ → Subgroup G),
            N 0 = ⊥ ∧ (∀ i, (N i).Normal) ∧ (∀ i < h, N i ≤ N (i+1)) ∧
            (∀ i < h, ∃ (A : Type) (_ : Group A) (_ : Finite A) (_ : Group.IsNilpotent A)
              (q : N (i+1) →* A), Surjective q ∧ ∀ x : N (i+1), q x = 1 → (x : G) ∈ N i) ∧
            (⨆ i, K.map (MulAut.conj (a i)).toMonoidHom) ⊔ N h = ⊤

theorem flatten {G : Type} [Group G] {K : Subgroup G} {m n : ℕ}
    (a : Fin m → G) (c : Fin n → G)
    (hc : (⨆ i, (⨆ j, K.map (MulAut.conj (a j)).toMonoidHom).map
      (MulAut.conj (c i)).toMonoidHom) = ⊤) :
    ∃ t : Fin (n*m) → G, (⨆ i, K.map (MulAut.conj (t i)).toMonoidHom) = ⊤ := by
  let t : Fin (n*m) → G := fun z =>
    c ((finProdFinEquiv (m := n) (n := m)).symm z).1 * a ((finProdFinEquiv (m := n) (n := m)).symm z).2
  refine ⟨t,top_unique ?_⟩
  rw [← hc]
  apply iSup_le
  intro i
  rw [Subgroup.map_iSup]
  apply iSup_le
  intro j
  refine le_trans ?_ (le_iSup (fun z => K.map (MulAut.conj (t z)).toMonoidHom)
    (finProdFinEquiv (i,j)))
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  exact ⟨x,hx,by simp only [t, Equiv.symm_apply_apply]; simp [MulAut.conj_apply, mul_assoc]⟩

theorem main : H1 → H2 → OMA.R_arxiv_2309_16252_R3_H2_R1_H3_R1.H2 := by
  intro lift residual d r hd hr
  obtain ⟨m,h,test⟩ := residual d r hd hr
  refine ⟨(d+1)^h*m,?_⟩
  intro G _ _ perf gen
  obtain ⟨I,fi,S,gS,fS,sS,J,fJ,nJ,p,sp,dist,surj,cov⟩ := test G perf gen
  refine ⟨I,fi,S,gS,fS,sS,J,fJ,nJ,p,sp,dist,surj,?_⟩
  intro K hk small
  obtain ⟨a,N,z,n,l,layers,full⟩ := cov K hk small
  obtain ⟨c,hc⟩ := lift d h G perf gen
  exact flatten a c (hc _ N z n l layers full)

end OMA.R_arxiv_2309_16252_R3_H2_R1_H3_R1_H2_R2
