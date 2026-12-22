import OMAReductions.R_arxiv_2309_16252_R3_H2_R1_H3_R1
import Mathlib

/-
Pass through the derived subgroup of the Frattini kernel. In the
metabelian case two uniform lifts handle both layers, even if neither
extension splits. The base product is separated according to whether it
is a quotient of a finite block of distinct prime-field SL₂ groups.
-/
namespace OMA.R_arxiv_2309_16252_R3_H2_R1_H3_R1_H3_R1

open Function MatrixGroups
open scoped commutatorElement

/-- Uniform lifting through an abelian normal subgroup. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Group.FG G], commutator G = ⊤ → ∀ d : ℕ,
    ∃ (Δ : Type) (_ : Group Δ), Group.FG Δ ∧ commutator Δ = ⊤ ∧
      ∀ (H Q : Type) [Group H] [Group Q], commutator H = ⊤ →
        (∃ g : Fin d → H, Subgroup.closure (Set.range g) = ⊤) →
        ∀ π : H →* Q, Surjective π → IsMulCommutative π.ker →
        ∀ ψ : G →* Q, Surjective ψ → ∃ f : Δ →* H, Surjective f

/-- Simultaneous quotients by all finite blocks of distinct prime fields. -/
def H2 : Prop :=
  ∃ (Γ : Type) (_ : Group Γ), Group.FG Γ ∧ commutator Γ = ⊤ ∧
    ∀ B : Finset {p : ℕ // p.Prime ∧ 5 ≤ p},
      ∃ f : Γ →* (∀ p : B, SL(2, ZMod p.val.val)), Surjective f

/-- The remaining two-generated semisimple products. -/
def H3 : Prop :=
  ∃ (Γ : Type) (_ : Group Γ), Group.FG Γ ∧ commutator Γ = ⊤ ∧
    ∀ (I : Type) [Finite I] (S : I → Type) [∀ i, Group (S i)]
      [∀ i, Finite (S i)] [∀ i, IsSimpleGroup (S i)],
      (∀ i, commutator (S i) = ⊤) → (∀ i j, i ≠ j → ¬ Nonempty (S i ≃* S j)) →
      (∃ g : Fin 2 → ∀ i, S i, Subgroup.closure (Set.range g) = ⊤) →
      (¬ ∃ B : Finset {p : ℕ // p.Prime ∧ 5 ≤ p},
        ∃ f : (∀ p : B, SL(2, ZMod p.val.val)) →* (∀ i, S i), Surjective f) →
      ∃ f : Γ →* (∀ i, S i), Surjective f

/-- The case in which the derived subgroup of the kernel is nonabelian. -/
def H4 : Prop :=
  ∃ (Γ : Type) (_ : Group Γ), Group.FG Γ ∧ commutator Γ = ⊤ ∧
    ∀ (L : Type) [Group L] [Finite L], commutator L = ⊤ →
      (∃ g : Fin 2 → L, Subgroup.closure (Set.range g) = ⊤) →
      ∀ (I : Type) [Finite I] (S : I → Type) [∀ i, Group (S i)]
        [∀ i, Finite (S i)] [∀ i, IsSimpleGroup (S i)],
        (∀ i, commutator (S i) = ⊤) → (∀ i j, i ≠ j → ¬ Nonempty (S i ≃* S j)) →
        ∀ q : L →* (∀ i, S i), Surjective q → q.ker ≤ frattini L →
          ¬ IsMulCommutative (⁅q.ker,q.ker⁆ : Subgroup L) →
          ∃ f : Γ →* L, Surjective f

lemma two_gens {L : Type} [Group L] (s : Finset L) (hs : s.card ≤ 2)
    (gen : Subgroup.closure (s : Set L) = ⊤) :
    ∃ g : Fin 2 → L, Subgroup.closure (Set.range g) = ⊤ := by
  let e := s.equivFin
  let g := fun i : Fin 2 => if h : i.val < s.card then (e.symm ⟨i.val,h⟩).val else 1
  refine ⟨g,top_unique ?_⟩
  rw [← gen]
  apply Subgroup.closure_mono
  intro x hx
  let y : s := ⟨x,hx⟩
  exact ⟨⟨(e y).val,(e y).isLt.trans_le hs⟩,by simp [g,(e y).isLt,y]⟩

lemma push_gens {L M : Type} [Group L] [Group M] (q : L →* M) (hq : Surjective q)
    (gen : ∃ g : Fin 2 → L, Subgroup.closure (Set.range g) = ⊤) :
    ∃ g : Fin 2 → M, Subgroup.closure (Set.range g) = ⊤ := by
  obtain ⟨g,hg⟩ := gen
  refine ⟨q ∘ g,?_⟩
  rw [Set.range_comp, ← MonoidHom.map_closure, hg, Subgroup.map_top_of_surjective q hq]

lemma prod_perf {A B : Type} [Group A] [Group B]
    (ha : commutator A = ⊤) (hb : commutator B = ⊤) : commutator (A × B) = ⊤ := by
  have h := Subgroup.commutator_prod_prod (⊤ : Subgroup A) ⊤ (⊤ : Subgroup B) ⊤
  simpa only [Subgroup.top_prod_top, ← commutator_def, ha, hb] using h

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2309_16252_R3_H2_R1_H3_R1.H3 := by
  classical
  intro transfer blocks rest deep
  obtain ⟨A,_,fgA,pa,ha⟩ := blocks
  obtain ⟨B,_,fgB,pb,hb⟩ := rest
  obtain ⟨C,_,fgC,pc,hc⟩ := deep
  let : Group.FG A := fgA
  let : Group.FG B := fgB
  let : Group.FG C := fgC
  obtain ⟨D,_,fgD,pd,hd⟩ := transfer (A × B) (prod_perf pa pb) 2
  let : Group.FG D := fgD
  obtain ⟨E,_,fgE,pe,he⟩ := transfer D pd 2
  let : Group.FG E := fgE
  refine ⟨E × C,inferInstance,inferInstance,prod_perf pe pc,?_⟩
  rintro L _ _ pl ⟨s,hs,gen⟩ ⟨I,_,S,_,_,_,ps,distinct,q,sq,fr⟩
  have gl := two_gens s hs gen
  let K := ⁅q.ker,q.ker⁆
  by_cases ab : IsMulCommutative K
  · have base : ∃ f : A × B →* (∀ i, S i), Surjective f := by
      by_cases cover : ∃ T : Finset {p : ℕ // p.Prime ∧ 5 ≤ p},
          ∃ f : (∀ p : T, SL(2, ZMod p.val.val)) →* (∀ i, S i), Surjective f
      · obtain ⟨T,f,hf⟩ := cover
        obtain ⟨g,hg⟩ := ha T
        exact ⟨(f.comp g).comp (MonoidHom.fst _ _),(hf.comp hg).comp Prod.fst_surjective⟩
      · obtain ⟨f,hf⟩ := hb I S ps distinct (push_gens q sq gl) cover
        exact ⟨f.comp (MonoidHom.snd _ _),hf.comp Prod.snd_surjective⟩
    obtain ⟨f,hf⟩ := base
    let r := QuotientGroup.mk' K
    have sr : Surjective r := QuotientGroup.mk'_surjective K
    have small : K ≤ q.ker := Subgroup.commutator_le_self _
    let u := QuotientGroup.lift K q small
    have su : Surjective u := QuotientGroup.lift_surjective_of_surjective K q sq small
    have pu : commutator (L ⧸ K) = ⊤ := by
      have h := map_commutator_eq L r
      rw [pl, Subgroup.map_top_of_surjective r sr, MonoidHom.range_eq_top.mpr sr] at h
      exact h.symm
    have au : IsMulCommutative u.ker := by
      unfold u
      rw [QuotientGroup.ker_lift, ← Subgroup.le_centralizer_iff_isMulCommutative,
        ← Subgroup.commutator_eq_bot_iff_le_centralizer, ← Subgroup.map_commutator,
        Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
    have ar : IsMulCommutative r.ker := by
      unfold r
      rw [QuotientGroup.ker_mk']
      exact ab
    obtain ⟨g,hg⟩ := hd _ _ pu (push_gens r sr gl) u su au f hf
    obtain ⟨v,hv⟩ := he _ _ pl gl r sr ar g hg
    exact ⟨v.comp (MonoidHom.fst _ _),hv.comp Prod.fst_surjective⟩
  · obtain ⟨v,hv⟩ := hc L pl gl I S ps distinct q sq fr ab
    exact ⟨v.comp (MonoidHom.snd _ _),hv.comp Prod.snd_surjective⟩

end OMA.R_arxiv_2309_16252_R3_H2_R1_H3_R1_H3_R1
