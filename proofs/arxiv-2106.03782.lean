import OMAStatements.S_arxiv_2106_03782
/- References:
Montserrat Casals-Ruiz, Ilya Kazachkov and Javier de la Nuez González, On the elementary theory of graph products of groups (2021), https://arxiv.org/abs/2106.03782
Otto Schreier, Die Untergruppen der freien Gruppen (1927), Nielsen–Schreier theorem, https://leanprover-community.github.io/mathlib4_docs/Mathlib/GroupTheory/FreeGroup/NielsenSchreier.html
-/
import Mathlib

namespace OMA.ArXiv210603782

open FirstOrder OMA.S_arxiv_2106_03782

def edgeWithIsolates : SimpleGraph (Fin 4) where
  Adj a b := (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)
  symm := ⟨by
    intro a b h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩⟩
  loopless := ⟨by
    intro a h
    rcases h with ⟨ha, hb⟩ | ⟨hb, ha⟩ <;> exact (by decide : (0 : Fin 4) ≠ 1) (ha.symm.trans hb)⟩

def isolates : Set (Fin 4) := {v | v = 2 ∨ v = 3}

theorem adj_two (v : Fin 4) : ¬ edgeWithIsolates.Adj 2 v := by
  simp [edgeWithIsolates]

theorem adj_three (v : Fin 4) : ¬ edgeWithIsolates.Adj 3 v := by
  simp [edgeWithIsolates]

theorem noRedundant_pair {V : Type} (G : SimpleGraph V) (A : Set V)
    (h : ∀ a : A, ∃ b : A, ∀ w : A, w ≠ a → w = b)
    (hn : ∀ a b : A, ¬ G.Adj a.val b.val) : NoRedundant G A := by
  intro a hr
  obtain ⟨b, hb⟩ := h a
  obtain ⟨W, hw, hW⟩ := hr.2
  apply hn a b
  refine (hW b).mp ?_
  intro w hmem
  exact Or.inl (hb w (hw w hmem)).symm

theorem redundant_isolated {V : Type} (G : SimpleGraph V) {a b c : V}
    (ha : ∀ v, ¬ G.Adj a v) (hb : ∀ v, ¬ G.Adj b v)
    (hba : b ≠ a) (hca : c ≠ a) (hcb : c ≠ b) : Redundant G a := by
  classical
  have hw : WitnessesLink G a {b, c} := by
    intro u
    constructor
    · intro h
      have hub : u = b := (h b (by simp)).resolve_right (hb u)
      subst u
      exact (hb c ((h c (by simp)).resolve_left (Ne.symm hcb)).symm).elim
    · intro h
      exact (ha u h).elim
  exact ⟨⟨{b, c}, fun w _ => ha w, hw⟩, {b, c}, by simpa using And.intro hba hca, hw⟩

def isolatesEquiv : isolates ≃ Bool where
  toFun x := decide (x.val = 3)
  invFun b := if b then ⟨3, Or.inr rfl⟩ else ⟨2, Or.inl rfl⟩
  left_inv := by
    rintro ⟨x, hx⟩
    rcases hx with (rfl | rfl) <;> rfl
  right_inv := by
    intro b
    cases b <;> rfl

theorem hasOther {V : Type} (A : Set V) (e : A ≃ Bool) (a : A) :
    ∃ b : A, ∀ w : A, w ≠ a → w = b := by
  refine ⟨e.symm (!(e a)), fun w hw => e.injective ?_⟩
  rw [e.apply_symm_apply]
  have h : e w ≠ e a := fun h => hw (e.injective h)
  cases h₀ : e a <;> cases h₁ : e w <;> simp_all

theorem coreIsolates : IsCore edgeWithIsolates isolates := by
  refine ⟨noRedundant_pair _ _ (hasOther _ isolatesEquiv) ?_, ?_⟩
  · rintro ⟨v, hv⟩ w
    rcases hv with rfl | rfl
    · exact adj_two _
    · exact adj_three _
  · intro B hB hn x hx
    by_contra h
    let a : B := ⟨2, hB (Or.inl rfl)⟩
    let b : B := ⟨3, hB (Or.inr rfl)⟩
    let c : B := ⟨x, hx⟩
    apply hn a
    apply redundant_isolated (b := b) (c := c)
    · exact fun v => adj_two v.val
    · exact fun v => adj_three v.val
    · intro hab
      exact (by decide : (3 : Fin 4) ≠ 2) (congrArg Subtype.val hab)
    · intro hac
      exact h (Or.inl (congrArg Subtype.val hac))
    · intro hbc
      exact h (Or.inr (congrArg Subtype.val hbc))

theorem coreEmpty : IsCore (⊥ : SimpleGraph Bool) Set.univ := by
  refine ⟨noRedundant_pair _ _ (hasOther _ (Equiv.Set.univ Bool)) (by simp), ?_⟩
  intro B _ _
  exact Set.subset_univ B

def coresIso : edgeWithIsolates.induce isolates ≃g (⊥ : SimpleGraph Bool).induce Set.univ where
  toEquiv := isolatesEquiv.trans (Equiv.Set.univ Bool).symm
  map_rel_iff' := by
    rintro ⟨v, hv⟩ w
    have hn : ¬ edgeWithIsolates.Adj v w.val := by
      rcases hv with rfl | rfl
      · exact adj_two _
      · exact adj_three _
    simp [SimpleGraph.induce, hn]

theorem freeGeneratorsSubsingleton {α : Type}
    (hc : ∀ a b : FreeGroup α, a * b = b * a) : Subsingleton α := by
  classical
  constructor
  intro a b
  have h := congrArg FreeGroup.toWord (hc (FreeGroup.of a) (FreeGroup.of b))
  exact (show a = b ∧ b = a by simpa [FreeGroup.toWord_mul, FreeGroup.reduce] using h).1

theorem cyclicOfFreeCommutative (G : Type) [Group G] [IsFreeGroup G]
    (hc : ∀ a b : G, a * b = b * a) : IsCyclic G := by
  let e := IsFreeGroup.mulEquiv G
  have : Subsingleton (IsFreeGroup.Generators G) := freeGeneratorsSubsingleton (fun a b => by
    apply e.injective
    simpa only [map_mul] using hc (e a) (e b))
  apply e.isCyclic.mp
  rcases isEmpty_or_nonempty (IsFreeGroup.Generators G) with h | h
  · infer_instance
  · obtain ⟨g⟩ := h
    let _ : Unique (IsFreeGroup.Generators G) := ⟨⟨g⟩, fun _ => Subsingleton.elim _ _⟩
    infer_instance

theorem squaresOfCommuting {G : Type} [Group G] [IsFreeGroup G]
    (x y : G) (hxy : x * y = y * x) :
    ∃ z : G, z * z = x ∨ z * z = y ∨ z * z = x * y := by
  let S : Set G := {x, y}
  let K := Subgroup.closure S
  have hS : ∀ a ∈ S, ∀ b ∈ S, a * b = b * a := by
    intro a ha b hb
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rfl
    · exact hxy
    · exact hxy.symm
    · rfl
  have : IsMulCommutative K := Subgroup.isMulCommutative_closure hS
  have : IsFreeGroup K := subgroupIsFreeOfIsFree K
  have : IsCyclic K := cyclicOfFreeCommutative K mul_comm'
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := K)
  obtain ⟨m, hm⟩ := hg ⟨x, Subgroup.subset_closure (by simp [S])⟩
  obtain ⟨n, hn⟩ := hg ⟨y, Subgroup.subset_closure (by simp [S])⟩
  have hm' : g.val ^ m = x := congrArg Subtype.val hm
  have hn' : g.val ^ n = y := congrArg Subtype.val hn
  have hs (k : ℤ) : g.val ^ k * g.val ^ k = g.val ^ (k + k) := (zpow_add _ _ _).symm
  by_cases hx : m % 2 = 0
  · exact ⟨g.val ^ (m / 2), Or.inl (by rw [hs, show m / 2 + m / 2 = m by omega, hm'])⟩
  by_cases hy : n % 2 = 0
  · exact ⟨g.val ^ (n / 2), Or.inr (Or.inl (by rw [hs, show n / 2 + n / 2 = n by omega, hn']))⟩
  refine ⟨g.val ^ ((m + n) / 2), Or.inr (Or.inr ?_)⟩
  rw [hs, show (m + n) / 2 + (m + n) / 2 = m + n by omega, zpow_add, hm', hn']

def edgeGen (v : Fin 4) : RAAG edgeWithIsolates := PresentedGroup.of v

theorem edgeCommutes : edgeGen 0 * edgeGen 1 = edgeGen 1 * edgeGen 0 := by
  have hr : (FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹) ∈
      relators edgeWithIsolates := ⟨0, 1, Or.inl ⟨rfl, rfl⟩, rfl⟩
  have hh := PresentedGroup.one_of_mem hr
  simp only [map_mul, map_inv] at hh
  change edgeGen 0 * edgeGen 1 * (edgeGen 0)⁻¹ * (edgeGen 1)⁻¹ = 1 at hh
  calc
    edgeGen 0 * edgeGen 1 =
        (edgeGen 0 * edgeGen 1 * (edgeGen 0)⁻¹ * (edgeGen 1)⁻¹) *
          (edgeGen 1 * edgeGen 0) := by group
    _ = edgeGen 1 * edgeGen 0 := by rw [hh, one_mul]

def coordinate (i : Fin 4) : RAAG edgeWithIsolates →* Multiplicative (ZMod 2) :=
  PresentedGroup.toGroup (f := fun j => Multiplicative.ofAdd (if i = j then 1 else 0)) (by
    rintro r ⟨u, v, _, rfl⟩
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    have h (a b : Multiplicative (ZMod 2)) : a * b * a⁻¹ * b⁻¹ = 1 := by
      rw [mul_right_comm a b a⁻¹]
      simp
    exact h _ _)

theorem coordinate_gen (i j : Fin 4) :
    coordinate i (edgeGen j) = Multiplicative.ofAdd (if i = j then 1 else 0) := by
  exact PresentedGroup.toGroup.of _

theorem coordinate_square (i : Fin 4) (z : RAAG edgeWithIsolates) :
    coordinate i (z * z) = 1 := by
  rw [map_mul]
  change (coordinate i z).toAdd + (coordinate i z).toAdd = 0
  rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

theorem noSquares (z : RAAG edgeWithIsolates) :
    ¬ (z * z = edgeGen 0 ∨ z * z = edgeGen 1 ∨ z * z = edgeGen 0 * edgeGen 1) := by
  rintro (h | h | h)
  · have he := congrArg (coordinate 0) h
    rw [coordinate_square, coordinate_gen] at he
    exact (by decide : (1 : Multiplicative (ZMod 2)) ≠ Multiplicative.ofAdd 1) he
  · have he := congrArg (coordinate 1) h
    rw [coordinate_square, coordinate_gen] at he
    exact (by decide : (1 : Multiplicative (ZMod 2)) ≠ Multiplicative.ofAdd 1) he
  · have he := congrArg (coordinate 0) h
    rw [coordinate_square, map_mul, coordinate_gen, coordinate_gen] at he
    exact (by decide : (1 : Multiplicative (ZMod 2)) ≠ Multiplicative.ofAdd 1) he

def vertexVar {n : ℕ} (i : Fin n) : groupLanguage.Term (Empty ⊕ Fin n) :=
  .var (.inr i)

def mulTerm {n : ℕ} (u v : groupLanguage.Term (Empty ⊕ Fin n)) :
    groupLanguage.Term (Empty ⊕ Fin n) :=
  .func GroupSymbol.mul ![u, v]

def xyCommutes : groupLanguage.BoundedFormula Empty 2 :=
  .equal (mulTerm (vertexVar 0) (vertexVar 1)) (mulTerm (vertexVar 1) (vertexVar 0))

def squareAlternatives : groupLanguage.BoundedFormula Empty 3 :=
  let x := vertexVar (n := 3) 0
  let y := vertexVar (n := 3) 1
  let sq := mulTerm (vertexVar (n := 3) 2) (vertexVar 2)
  .equal sq x ⊔ (.equal sq y ⊔ .equal sq (mulTerm x y))

def squareSentence : groupLanguage.Sentence :=
  (xyCommutes.imp squareAlternatives.ex).all.all

theorem realize_squareSentence (G : Type) [Group G] :
    letI := groupStructure G
    (G ⊨ squareSentence) ↔
      ∀ x y : G, x * y = y * x → ∃ z : G, z * z = x ∨ z * z = y ∨ z * z = x * y := by
  let _ := groupStructure G
  change Language.BoundedFormula.Realize squareSentence default default ↔ _
  simp only [squareSentence, Language.BoundedFormula.realize_all,
    Language.BoundedFormula.realize_imp, Language.BoundedFormula.realize_ex,
    xyCommutes, squareAlternatives, Language.BoundedFormula.realize_sup]
  rfl

def freeToEmpty : FreeGroup Bool →* RAAG (⊥ : SimpleGraph Bool) :=
  FreeGroup.lift PresentedGroup.of

def emptyToFree : RAAG (⊥ : SimpleGraph Bool) →* FreeGroup Bool :=
  PresentedGroup.toGroup (f := FreeGroup.of) (by
    rintro r ⟨u, v, huv, _⟩
    exact huv.elim)

theorem isFreeEmpty : IsFreeGroup (RAAG (⊥ : SimpleGraph Bool)) := by
  apply IsFreeGroup.ofMulEquiv (G := FreeGroup Bool)
  have hleft : emptyToFree.comp freeToEmpty = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro i
    simp [MonoidHom.comp_apply, freeToEmpty, emptyToFree, PresentedGroup.toGroup.of]
  have hright : freeToEmpty.comp emptyToFree = MonoidHom.id _ := by
    apply PresentedGroup.ext
    intro i
    simp [MonoidHom.comp_apply, freeToEmpty, emptyToFree, PresentedGroup.toGroup.of]
  exact {
    toFun := freeToEmpty
    invFun := emptyToFree
    left_inv := fun a => DFunLike.congr_fun hleft a
    right_inv := fun a => DFunLike.congr_fun hright a
    map_mul' := map_mul freeToEmpty
  }

end OMA.ArXiv210603782

open FirstOrder OMA.S_arxiv_2106_03782 OMA.ArXiv210603782 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2106_03782.main) := by
  intro h
  have hEq := (h (Fin 4) Bool edgeWithIsolates (⊥ : SimpleGraph Bool)).mpr
    ⟨isolates, Set.univ, coreIsolates, coreEmpty, ⟨coresIso⟩⟩
  let _ := groupStructure (RAAG edgeWithIsolates)
  let _ := groupStructure (RAAG (⊥ : SimpleGraph Bool))
  have := isFreeEmpty
  have hTrue : squareSentence ∈ groupLanguage.completeTheory (RAAG (⊥ : SimpleGraph Bool)) :=
    Language.mem_completeTheory.mpr
      ((realize_squareSentence _).mpr squaresOfCommuting)
  change groupLanguage.completeTheory (RAAG edgeWithIsolates) =
    groupLanguage.completeTheory (RAAG (⊥ : SimpleGraph Bool)) at hEq
  rw [← hEq] at hTrue
  obtain ⟨z, hz⟩ := (realize_squareSentence _).mp (Language.mem_completeTheory.mp hTrue)
    (edgeGen 0) (edgeGen 1) edgeCommutes
  exact noSquares z hz
