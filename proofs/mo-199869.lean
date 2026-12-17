import OMAStatements.S_mo_199869
import Mathlib

/-!
# Proof of MO-199869: Partitioning a 1-impediment

Source: https://mathoverflow.net/questions/199869
Credit: @Andyi955

We prove a stronger result: if Γ = (M, W, K) is a 1-impediment and M = M₁ ⊔ M₂, W = W₁ ⊔ W₂
are partitions, then at least one of the induced subgraphs Γ₁ = (M₁, W₁, K₁) or
Γ₂ = (M₂, W₂, K₂) contains a 1-impediment (hence a κ-impediment with κ = 1 ≤ ℵ₀).

Proof outline:
1. Any critical bipartite graph with bijective espousal h : M ≃ W admits no infinite simple
   directed path w₀, w₁, ... with (h⁻¹(wₙ), wₙ₊₁) ∈ K.
2. By Zorn's lemma on critical matchings (sets of edges S ⊆ M × W), every bipartite graph Γ
   has a maximal critical subset C* such that deleting (C*, W[C*]) yields a quotient Γ* with
   no nonempty critical subset, preserving unhinderedness (absence of 1-impediments).
3. Deleting any single right vertex w₀ from an unhindered bipartite graph with no nonempty
   critical subset preserves unhinderedness.
4. Any nonempty directed graph (V, E) whose bipartite double (V, V, E) is unhindered and has
   no nonempty critical subset contains an infinite simple directed path, constructed by
   inductively deleting right vertices and taking maximal critical subsets.
5. Assuming Γ₁ and Γ₂ are both unhindered, passing to their quotients Γ₁*, Γ₂* and tracing
   alternating chains between the combined critical matching and the bijective espousal of
   Γ \ {a} produces a nonempty directed graph on W* = (W₁[C₁*] ⊔ W₂[C₂*])ᶜ whose bipartite
   double is unhindered with no nonempty critical subset. Step 4 yields an infinite simple
   directed path in W*, which lifts to an infinite simple directed path for Γ \ {a},
   contradicting Step 1.
-/

namespace OMA_mo_199869_Proof

open OMA.S_mo_199869

universe u

private lemma val_eq {α : Type u} {p : α → Prop} {a b : Subtype p} (h : a = b)
    {x y : α} (hx : a.1 = x := by rfl) (hy : b.1 = y := by rfl) : x = y :=
  hx.symm.trans ((congrArg Subtype.val h).trans hy)

private def Unhindered {M W : Type u} (Γ : BipartiteGraph M W) : Prop :=
  ¬ ContainsImpediment Γ 1

private def NoNonemptyCritical {M W : Type u} (Γ : BipartiteGraph M W) : Prop :=
  ∀ C : Set M, C.Nonempty → ¬ IsCritical (restrict Γ C)

private lemma isCritical_of_equiv {M₁ W₁ M₂ W₂ : Type u}
    {Γ₁ : BipartiteGraph M₁ W₁} {Γ₂ : BipartiteGraph M₂ W₂}
    (eM : M₁ ≃ M₂) (eW : W₁ ≃ W₂)
    (hK : ∀ m w, Γ₁.K m w ↔ Γ₂.K (eM m) (eW w))
    (h : IsCritical Γ₁) : IsCritical Γ₂ := by
  refine ⟨?_, ?_⟩
  · rcases h.1 with ⟨f, hfinj, hfK⟩
    refine ⟨fun m => eW (f (eM.symm m)), ?_, ?_⟩
    · intro x y hxy
      exact eM.symm.injective (hfinj (eW.injective hxy))
    · intro m
      have := (hK (eM.symm m) (f (eM.symm m))).1 (hfK (eM.symm m))
      simpa using this
  · intro g ⟨hginj, hgK⟩ w
    let f : M₁ → W₁ := fun m => eW.symm (g (eM m))
    have hf : IsEspousal Γ₁ f := by
      refine ⟨?_, ?_⟩
      · intro x y hxy
        exact eM.injective (hginj (eW.symm.injective hxy))
      · intro m
        have := hgK (eM m)
        exact (hK m (eW.symm (g (eM m)))).2 (by simpa using this)
    rcases h.2 f hf (eW.symm w) with ⟨m, hm⟩
    exact ⟨eM m, by simpa [f] using congrArg eW hm⟩

private lemma isCritical_empty {M W : Type u} (Γ : BipartiteGraph M W)
    [IsEmpty M] [IsEmpty W] : IsCritical Γ := by
  refine ⟨⟨isEmptyElim, fun m => isEmptyElim m, fun m => isEmptyElim m⟩, ?_⟩
  intro _ _ w
  exact isEmptyElim w

private lemma exists_unique_of_mk_eq_one {α : Type u} {A : Set α}
    (hA : Cardinal.mk A = 1) : ∃ a : α, A = {a} := by
  have heq : Cardinal.mk A = Cardinal.mk PUnit.{u + 1} := by simpa using hA
  rcases Cardinal.eq.1 heq with ⟨e⟩
  let a : α := (e.symm PUnit.unit).1
  have ha : a ∈ A := (e.symm PUnit.unit).2
  refine ⟨a, Set.ext fun x => ⟨fun hx => ?_, fun hx => by rwa [Set.mem_singleton_iff.1 hx]⟩⟩
  have h1 : e ⟨x, hx⟩ = PUnit.unit := Subsingleton.elim _ _
  have h2 : (⟨x, hx⟩ : A) = e.symm PUnit.unit := by
    rw [← h1, Equiv.symm_apply_apply]
  exact congrArg Subtype.val h2

private lemma mk_singleton_eq_one {α : Type u} (a : α) :
    Cardinal.mk ({a} : Set α) = 1 := by
  simp

private lemma containsOneImpediment_of_induce {M W : Type u} {Γ : BipartiteGraph M W}
    {X : Set M} {x : M} (hx : x ∈ X)
    (hcrit : IsCritical (induce Γ (X \ {x}) (nbhd Γ X))) :
    ContainsImpediment Γ 1 := by
  refine ⟨X, {⟨x, hx⟩}, mk_singleton_eq_one _, ?_⟩
  let eM : (X \ {x} : Set M) ≃ (({⟨x, hx⟩} : Set X)ᶜ : Set X) :=
    { toFun := fun m => ⟨⟨m.1, m.2.1⟩, fun h => m.2.2 (by simpa using congrArg Subtype.val h)⟩
      invFun := fun m => ⟨m.1.1, m.1.2, fun h => m.2 (by ext; simpa using h)⟩
      left_inv := fun m => by ext; rfl
      right_inv := fun m => by ext; rfl }
  exact isCritical_of_equiv eM (Equiv.refl _) (fun _ _ => Iff.rfl) hcrit

private lemma containsOneImpediment_elim {M W : Type u} {Γ : BipartiteGraph M W}
    (h : ContainsImpediment Γ 1) :
    ∃ (X : Set M) (x : M), x ∈ X ∧ IsCritical (induce Γ (X \ {x}) (nbhd Γ X)) := by
  rcases h with ⟨X, A, hA, hcrit⟩
  rcases exists_unique_of_mk_eq_one hA with ⟨⟨x, hx⟩, rfl⟩
  refine ⟨X, x, hx, ?_⟩
  let eM : (({⟨x, hx⟩} : Set X)ᶜ : Set X) ≃ (X \ {x} : Set M) :=
    { toFun := fun m => ⟨m.1.1, m.1.2, fun h => m.2 (by ext; simpa using h)⟩
      invFun := fun m => ⟨⟨m.1, m.2.1⟩, fun h => m.2.2 (by simpa using congrArg Subtype.val h)⟩
      left_inv := fun m => by ext; rfl
      right_inv := fun m => by ext; rfl }
  exact isCritical_of_equiv eM (Equiv.refl _) (fun _ _ => Iff.rfl) hcrit

private lemma unhindered_of_equiv {M₁ W₁ M₂ W₂ : Type u}
    {Γ₁ : BipartiteGraph M₁ W₁} {Γ₂ : BipartiteGraph M₂ W₂}
    (eM : M₁ ≃ M₂) (eW : W₁ ≃ W₂)
    (hK : ∀ m w, Γ₁.K m w ↔ Γ₂.K (eM m) (eW w))
    (h : Unhindered Γ₁) : Unhindered Γ₂ := by
  intro himp
  rcases containsOneImpediment_elim himp with ⟨X, x, hx, hcrit⟩
  apply h
  let X' : Set M₁ := eM.symm '' X
  have hx' : eM.symm x ∈ X' := ⟨x, hx, rfl⟩
  apply containsOneImpediment_of_induce (X := X') (x := eM.symm x) hx'
  let eMX : (X \ {x} : Set M₂) ≃ (X' \ {eM.symm x} : Set M₁) :=
    { toFun := fun m => ⟨eM.symm m.1, ⟨m.1, m.2.1, rfl⟩,
        fun h => m.2.2 (by
          have heq : eM.symm m.1 = eM.symm x := h
          exact eM.symm.injective heq)⟩
      invFun := fun m => ⟨eM m.1,
        by rcases m.2.1 with ⟨y, hy, hy'⟩; rw [← hy', Equiv.apply_symm_apply]; exact hy,
        fun h => m.2.2 (by
          have heq : eM m.1 = x := h
          exact eM.injective (by simpa using heq))⟩
      left_inv := fun m => by ext; simp
      right_inv := fun m => by ext; simp }
  let eWX : nbhd Γ₂ X ≃ nbhd Γ₁ X' :=
    { toFun := fun w => ⟨eW.symm w.1, by
        rcases w.2 with ⟨m, hm, hKm⟩
        refine ⟨eM.symm m, ⟨m, hm, rfl⟩, (hK (eM.symm m) (eW.symm w.1)).2 ?_⟩
        simpa using hKm⟩
      invFun := fun w => ⟨eW w.1, by
        rcases w.2 with ⟨m, ⟨y, hy, rfl⟩, hKm⟩
        refine ⟨y, hy, ?_⟩
        have := (hK (eM.symm y) w.1).1 hKm
        simpa using this⟩
      left_inv := fun w => by ext; simp
      right_inv := fun w => by ext; simp }
  exact isCritical_of_equiv eMX eWX (fun m w => by
    change Γ₂.K m.1 w.1 ↔ Γ₁.K (eM.symm m.1) (eW.symm w.1)
    have := hK (eM.symm m.1) (eW.symm w.1)
    simpa using this.symm) hcrit

private lemma noNonemptyCritical_of_equiv {M₁ W₁ M₂ W₂ : Type u}
    {Γ₁ : BipartiteGraph M₁ W₁} {Γ₂ : BipartiteGraph M₂ W₂}
    (eM : M₁ ≃ M₂) (eW : W₁ ≃ W₂)
    (hK : ∀ m w, Γ₁.K m w ↔ Γ₂.K (eM m) (eW w))
    (h : NoNonemptyCritical Γ₁) : NoNonemptyCritical Γ₂ := by
  intro C hCne hcrit
  let C' : Set M₁ := eM.symm '' C
  apply h C' (hCne.image _)
  let eMC : C ≃ C' :=
    { toFun := fun m => ⟨eM.symm m.1, ⟨m.1, m.2, rfl⟩⟩
      invFun := fun m => ⟨eM m.1, by
        rcases m.2 with ⟨y, hy, hy'⟩; rw [← hy', Equiv.apply_symm_apply]; exact hy⟩
      left_inv := fun m => by ext; simp
      right_inv := fun m => by ext; simp }
  let eWC : nbhd Γ₂ C ≃ nbhd Γ₁ C' :=
    { toFun := fun w => ⟨eW.symm w.1, by
        rcases w.2 with ⟨m, hm, hKm⟩
        refine ⟨eM.symm m, ⟨m, hm, rfl⟩, (hK (eM.symm m) (eW.symm w.1)).2 ?_⟩
        simpa using hKm⟩
      invFun := fun w => ⟨eW w.1, by
        rcases w.2 with ⟨m, ⟨y, hy, rfl⟩, hKm⟩
        refine ⟨y, hy, ?_⟩
        have := (hK (eM.symm y) w.1).1 hKm
        simpa using this⟩
      left_inv := fun w => by ext; simp
      right_inv := fun w => by ext; simp }
  exact isCritical_of_equiv eMC eWC (fun m w => by
    change Γ₂.K m.1 w.1 ↔ Γ₁.K (eM.symm m.1) (eW.symm w.1)
    have := hK (eM.symm m.1) (eW.symm w.1)
    simpa using this.symm) hcrit

private lemma exists_neighbor_of_unhindered {M W : Type u} {Γ : BipartiteGraph M W}
    (hunh : Unhindered Γ) (m : M) : ∃ w : W, Γ.K m w := by
  by_contra hno
  push Not at hno
  apply hunh
  apply containsOneImpediment_of_induce (X := {m}) (x := m) (Set.mem_singleton m)
  have : IsEmpty (({m} \ {m} : Set M)) := ⟨fun ⟨_, hm, hnm⟩ => hnm hm⟩
  have : IsEmpty (nbhd Γ {m}) := ⟨fun ⟨w, m', hm', hK⟩ => by
    rw [Set.mem_singleton_iff.1 hm'] at hK
    exact hno w hK⟩
  exact isCritical_empty _

private lemma not_espousable_of_one_impediment {M W : Type u} {Γ : BipartiteGraph M W}
    (himp : IsImpediment Γ 1) : ¬ IsEspousable Γ := by
  rcases himp with ⟨A, hA, hcrit⟩
  rcases exists_unique_of_mk_eq_one hA with ⟨a, rfl⟩
  rintro ⟨f, hfinj, hfK⟩
  let f' : (({a}ᶜ : Set M)) → W := fun m => f m.1
  have hf' : IsEspousal (deleteLeft Γ {a}) f' :=
    ⟨fun x y hxy => Subtype.ext (hfinj hxy), fun m => hfK m.1⟩
  rcases hcrit.2 f' hf' (f a) with ⟨⟨m, hm⟩, hfm⟩
  have hma : m = a := hfinj hfm
  exact hm (by simp [hma])

private lemma critical_bijection {M W : Type u} {Γ : BipartiteGraph M W}
    (hcrit : IsCritical Γ) : ∃ h : M ≃ W, ∀ m, Γ.K m (h m) := by
  rcases hcrit.1 with ⟨f, hfinj, hfK⟩
  have hfsurj : Function.Surjective f := hcrit.2 f ⟨hfinj, hfK⟩
  exact ⟨Equiv.ofBijective f ⟨hfinj, hfsurj⟩, fun m => hfK m⟩

/-- Step 1: A critical bipartite graph with bijective espousal `h` admits no infinite
injective alternating path `w₀, w₁, ...` with `(h⁻¹(wₙ), wₙ₊₁) ∈ K`. -/
private lemma no_inf_path_of_critical {M W : Type u} {Γ : BipartiteGraph M W}
    (hcrit : IsCritical Γ) (h : M ≃ W) (hh : ∀ m, Γ.K m (h m))
    (w : ℕ → W) (hwinj : Function.Injective w)
    (hwK : ∀ n, Γ.K (h.symm (w n)) (w (n + 1))) : False := by
  classical
  let g : M → W := fun m =>
    if hex : ∃ n, h m = w n then w (Classical.choose hex + 1) else h m
  have hg : IsEspousal Γ g := by
    refine ⟨?_, ?_⟩
    · intro m₁ m₂ hm
      simp only [g] at hm
      split_ifs at hm with h₁ h₂ h₃
      · have hne : Classical.choose h₁ + 1 = Classical.choose h₂ + 1 := hwinj hm
        have hch : Classical.choose h₁ = Classical.choose h₂ := Nat.succ.inj hne
        have : h m₁ = h m₂ := by
          rw [Classical.choose_spec h₁, Classical.choose_spec h₂, hch]
        exact h.injective this
      · exact False.elim (h₂ ⟨Classical.choose h₁ + 1, hm.symm⟩)
      · exact False.elim (h₁ ⟨Classical.choose h₃ + 1, hm⟩)
      · exact h.injective hm
    · intro m
      simp only [g]
      split_ifs with hex
      · let n := Classical.choose hex
        have hspec : h m = w n := Classical.choose_spec hex
        have hm' : m = h.symm (w n) := by rw [← hspec, Equiv.symm_apply_apply]
        have hKn := hwK n
        rwa [← hm'] at hKn
      · exact hh m
  rcases hcrit.2 g hg (w 0) with ⟨m, hm⟩
  simp only [g] at hm
  split_ifs at hm with hex
  · exact Nat.succ_ne_zero _ (hwinj hm)
  · exact hex ⟨0, hm⟩

/-- A critical matching is a set of edges `S ⊆ M × W` forming a partial bijection whose left
projection `Prod.fst '' S` induces a critical subgraph of `Γ`. -/
private def IsCritMatch {M W : Type u} (Γ : BipartiteGraph M W) (S : Set (M × W)) : Prop :=
  (∀ p ∈ S, Γ.K p.1 p.2) ∧
  (∀ p ∈ S, ∀ q ∈ S, p.1 = q.1 → p.2 = q.2) ∧
  (∀ p ∈ S, ∀ q ∈ S, p.2 = q.2 → p.1 = q.1) ∧
  IsCritical (restrict Γ (Prod.fst '' S))

/-- Helper: extending a critical subset `C` by a critical subset `D` in the quotient
`induce Γ Cᶜ (nbhd Γ C)ᶜ` yields a critical subset `C ∪ D` of `Γ`. -/
private lemma isCritical_union_quotient {M W : Type u} {Γ : BipartiteGraph M W}
    {C D : Set M}
    (hC : IsCritical (restrict Γ C))
    (hD : IsCritical (induce Γ D (nbhd Γ D \ nbhd Γ C)))
    (hdisj : Disjoint C D) :
    IsCritical (induce Γ (C ∪ D) (nbhd Γ (C ∪ D))) := by
  classical
  have hnbhd : nbhd Γ (C ∪ D) = nbhd Γ C ∪ (nbhd Γ D \ nbhd Γ C) := by
    ext w
    simp only [nbhd, Set.mem_ofPred_eq, Set.mem_union, Set.mem_sdiff]
    constructor
    · rintro ⟨m, hm | hm, hK⟩
      · exact Or.inl ⟨m, hm, hK⟩
      · by_cases hw : ∃ m' ∈ C, Γ.K m' w
        · exact Or.inl hw
        · exact Or.inr ⟨⟨m, hm, hK⟩, hw⟩
    · rintro (⟨m, hm, hK⟩ | ⟨⟨m, hm, hK⟩, _⟩)
      · exact ⟨m, Or.inl hm, hK⟩
      · exact ⟨m, Or.inr hm, hK⟩
  refine ⟨?_, ?_⟩
  · rcases hC.1 with ⟨f₁, hf₁inj, hf₁K⟩
    rcases hD.1 with ⟨f₂, hf₂inj, hf₂K⟩
    let f : (C ∪ D : Set M) → nbhd Γ (C ∪ D) := fun m =>
      if hm : m.1 ∈ C then
        ⟨(f₁ ⟨m.1, hm⟩).1, by rw [hnbhd]; exact Or.inl (f₁ ⟨m.1, hm⟩).2⟩
      else
        ⟨(f₂ ⟨m.1, m.2.resolve_left hm⟩).1, by
          rw [hnbhd]; exact Or.inr (f₂ ⟨m.1, m.2.resolve_left hm⟩).2⟩
    refine ⟨f, ?_, ?_⟩
    · intro x y hxy
      have hval := congrArg Subtype.val hxy
      simp only [f] at hval
      split_ifs at hval with hx hy hy2
      · have heq : (⟨x.1, hx⟩ : C) = ⟨y.1, hy⟩ := hf₁inj (Subtype.ext hval)
        exact Subtype.ext (val_eq heq)
      · exfalso
        have h1 := (f₁ ⟨x.1, hx⟩).2
        have h2 := (f₂ ⟨y.1, y.2.resolve_left hy⟩).2.2
        rw [hval] at h1
        exact h2 h1
      · exfalso
        have h1 := (f₁ ⟨y.1, hy2⟩).2
        have h2 := (f₂ ⟨x.1, x.2.resolve_left hx⟩).2.2
        rw [← hval] at h1
        exact h2 h1
      · have heq : (⟨x.1, x.2.resolve_left hx⟩ : D) = ⟨y.1, y.2.resolve_left hy2⟩ :=
          hf₂inj (Subtype.ext hval)
        exact Subtype.ext (val_eq heq)
    · intro m
      simp only [f, induce]
      split_ifs with hm
      · exact hf₁K ⟨m.1, hm⟩
      · exact hf₂K ⟨m.1, m.2.resolve_left hm⟩
  · intro g ⟨hginj, hgK⟩ w
    let g₁ : C → nbhd Γ C := fun m =>
      ⟨(g ⟨m.1, Or.inl m.2⟩).1, ⟨m.1, m.2, hgK ⟨m.1, Or.inl m.2⟩⟩⟩
    have hg₁ : IsEspousal (restrict Γ C) g₁ := by
      refine ⟨fun x y hxy => ?_, fun m => hgK ⟨m.1, Or.inl m.2⟩⟩
      have hval : (g ⟨x.1, Or.inl x.2⟩).1 = (g ⟨y.1, Or.inl y.2⟩).1 := val_eq hxy
      exact Subtype.ext (val_eq (hginj (Subtype.ext hval)))
    have hg₁surj := hC.2 g₁ hg₁
    have hw' : w.1 ∈ nbhd Γ C ∨ w.1 ∈ nbhd Γ D \ nbhd Γ C :=
      (Set.ext_iff.1 hnbhd w.1).1 w.2
    rcases hw' with hwC | hwD
    · rcases hg₁surj ⟨w.1, hwC⟩ with ⟨m, hm⟩
      exact ⟨⟨m.1, Or.inl m.2⟩, Subtype.ext (val_eq hm)⟩
    · have hgD_mem : ∀ m : D, (g ⟨m.1, Or.inr m.2⟩).1 ∈ nbhd Γ D \ nbhd Γ C := by
        intro m
        refine ⟨⟨m.1, m.2, hgK ⟨m.1, Or.inr m.2⟩⟩, fun hmemC => ?_⟩
        rcases hg₁surj ⟨(g ⟨m.1, Or.inr m.2⟩).1, hmemC⟩ with ⟨m', hm'⟩
        have hval : (g ⟨m'.1, Or.inl m'.2⟩).1 = (g ⟨m.1, Or.inr m.2⟩).1 := val_eq hm'
        have hm'm : m'.1 = m.1 := val_eq (hginj (Subtype.ext hval))
        exact Set.disjoint_left.1 hdisj m'.2 (hm'm ▸ m.2)
      let g₂ : D → (nbhd Γ D \ nbhd Γ C : Set W) := fun m =>
        ⟨(g ⟨m.1, Or.inr m.2⟩).1, hgD_mem m⟩
      have hg₂ : IsEspousal (induce Γ D (nbhd Γ D \ nbhd Γ C)) g₂ := by
        refine ⟨fun x y hxy => ?_, fun m => hgK ⟨m.1, Or.inr m.2⟩⟩
        have hval : (g ⟨x.1, Or.inr x.2⟩).1 = (g ⟨y.1, Or.inr y.2⟩).1 := val_eq hxy
        exact Subtype.ext (val_eq (hginj (Subtype.ext hval)))
      rcases hD.2 g₂ hg₂ ⟨w.1, hwD⟩ with ⟨m, hm⟩
      exact ⟨⟨m.1, Or.inr m.2⟩, Subtype.ext (val_eq hm)⟩

/-- Step 2: By Zorn's lemma, every bipartite graph `Γ` admits a critical subset `C*` with
bijective espousal `f*` onto `W[C*]` such that the quotient `Γ* = induce Γ C*ᶜ (nbhd Γ C*)ᶜ`
has no nonempty critical subset (and remains unhindered if `Γ` is unhindered). -/
private lemma exists_max_critical {M W : Type u} (Γ : BipartiteGraph M W) :
    ∃ (C : Set M) (f : C ≃ nbhd Γ C),
      (∀ m, Γ.K m.1 (f m).1) ∧
      NoNonemptyCritical (induce Γ Cᶜ (nbhd Γ C)ᶜ) ∧
      (Unhindered Γ → Unhindered (induce Γ Cᶜ (nbhd Γ C)ᶜ)) := by
  classical
  let Fam : Set (Set (M × W)) := {S | IsCritMatch Γ S}
  have hchain : ∀ c ⊆ Fam, IsChain (· ⊆ ·) c → ∃ ub ∈ Fam, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hch
    refine ⟨⋃₀ c, ?_, fun s hs => Set.subset_sUnion_of_mem hs⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro p ⟨S, hSc, hpS⟩
      exact (hc hSc).1 p hpS
    · rintro p ⟨S₁, hS₁, hp⟩ q ⟨S₂, hS₂, hq⟩ h1
      rcases hch.total hS₁ hS₂ with hsub | hsub
      · exact (hc hS₂).2.1 p (hsub hp) q hq h1
      · exact (hc hS₁).2.1 p hp q (hsub hq) h1
    · rintro p ⟨S₁, hS₁, hp⟩ q ⟨S₂, hS₂, hq⟩ h2
      rcases hch.total hS₁ hS₂ with hsub | hsub
      · exact (hc hS₂).2.2.1 p (hsub hp) q hq h2
      · exact (hc hS₁).2.2.1 p hp q (hsub hq) h2
    · let U := ⋃₀ c
      have hU_K : ∀ p ∈ U, Γ.K p.1 p.2 := fun p ⟨S, hSc, hpS⟩ => (hc hSc).1 p hpS
      have hU_inj : ∀ p ∈ U, ∀ q ∈ U, p.2 = q.2 → p.1 = q.1 := by
        rintro p ⟨S₁, hS₁, hp⟩ q ⟨S₂, hS₂, hq⟩ h2
        rcases hch.total hS₁ hS₂ with hsub | hsub
        · exact (hc hS₂).2.2.1 p (hsub hp) q hq h2
        · exact (hc hS₁).2.2.1 p hp q (hsub hq) h2
      refine ⟨?_, ?_⟩
      · let f : (Prod.fst '' U : Set M) → nbhd Γ (Prod.fst '' U) := fun m =>
          let p := Classical.choose m.2
          have hp : p ∈ U ∧ p.1 = m.1 := Classical.choose_spec m.2
          ⟨p.2, ⟨p.1, ⟨p, hp.1, rfl⟩, hU_K p hp.1⟩⟩
        refine ⟨f, ?_, ?_⟩
        · intro x y hxy
          have hx := Classical.choose_spec x.2
          have hy := Classical.choose_spec y.2
          have h2 : (Classical.choose x.2).2 = (Classical.choose y.2).2 := congrArg Subtype.val hxy
          have h1 := hU_inj _ hx.1 _ hy.1 h2
          exact Subtype.ext (by rw [← hx.2, ← hy.2, h1])
        · intro m
          have hm := Classical.choose_spec m.2
          have hK : Γ.K (Classical.choose m.2).1 (Classical.choose m.2).2 := hU_K _ hm.1
          rw [hm.2] at hK
          exact hK
      · intro g ⟨hginj, hgK⟩ w
        rcases w.2 with ⟨m, ⟨p, ⟨S, hSc, hpS⟩, rfl⟩, hKm⟩
        have hSsub : Prod.fst '' S ⊆ Prod.fst '' U :=
          Set.image_mono (Set.subset_sUnion_of_mem hSc)
        let gS : (Prod.fst '' S : Set M) → nbhd Γ (Prod.fst '' S) := fun x =>
          ⟨(g ⟨x.1, hSsub x.2⟩).1, ⟨x.1, x.2, hgK ⟨x.1, hSsub x.2⟩⟩⟩
        have hgS : IsEspousal (restrict Γ (Prod.fst '' S)) gS := by
          refine ⟨fun x y hxy => ?_, fun x => hgK ⟨x.1, hSsub x.2⟩⟩
          have hval : (g ⟨x.1, hSsub x.2⟩).1 = (g ⟨y.1, hSsub y.2⟩).1 := val_eq hxy
          exact Subtype.ext (val_eq (hginj (Subtype.ext hval)))
        have hwS : w.1 ∈ nbhd Γ (Prod.fst '' S) := ⟨p.1, ⟨p, hpS, rfl⟩, hKm⟩
        rcases (hc hSc).2.2.2.2 gS hgS ⟨w.1, hwS⟩ with ⟨x, hx⟩
        exact ⟨⟨x.1, hSsub x.2⟩, Subtype.ext (val_eq hx)⟩
  rcases zorn_subset Fam hchain with ⟨S, hSFam, hSmax⟩
  let C : Set M := Prod.fst '' S
  rcases critical_bijection hSFam.2.2.2 with ⟨f, hfK⟩
  refine ⟨C, f, hfK, ?_, ?_⟩
  · intro D hDne hDcrit
    let D' : Set M := Subtype.val '' D
    have hdisj : Disjoint C D' := by
      rw [Set.disjoint_left]
      rintro m hmC ⟨⟨m', hm'⟩, _, rfl⟩
      exact hm' hmC
    have hD'_sub : ∀ m ∈ D', ∃ hm : m ∈ Cᶜ, ⟨m, hm⟩ ∈ D := by
      rintro m ⟨⟨m', hm'⟩, hmD, rfl⟩
      exact ⟨hm', hmD⟩
    have hnbhd_eq : ∀ w : W, w ∈ nbhd Γ D' \ nbhd Γ C ↔
        ∃ hm : w ∈ (nbhd Γ C)ᶜ, ⟨w, hm⟩ ∈ nbhd (induce Γ Cᶜ (nbhd Γ C)ᶜ) D := by
      intro w
      constructor
      · rintro ⟨⟨m, ⟨⟨m', hm'⟩, hmD, rfl⟩, hK⟩, hnotC⟩
        exact ⟨hnotC, ⟨⟨m', hm'⟩, hmD, hK⟩⟩
      · rintro ⟨hnotC, ⟨⟨m', hm'⟩, hmD, hK⟩⟩
        exact ⟨⟨m', ⟨⟨m', hm'⟩, hmD, rfl⟩, hK⟩, hnotC⟩
    let eM : D ≃ D' :=
      { toFun := fun m => ⟨m.1.1, ⟨m.1, m.2, rfl⟩⟩
        invFun := fun m => ⟨⟨m.1, (hD'_sub m.1 m.2).1⟩, (hD'_sub m.1 m.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let eW : nbhd (induce Γ Cᶜ (nbhd Γ C)ᶜ) D ≃ (nbhd Γ D' \ nbhd Γ C : Set W) :=
      { toFun := fun w => ⟨w.1.1, (hnbhd_eq w.1.1).2 ⟨w.1.2, w.2⟩⟩
        invFun := fun w => ⟨⟨w.1, ((hnbhd_eq w.1).1 w.2).1⟩, ((hnbhd_eq w.1).1 w.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hD'crit : IsCritical (induce Γ D' (nbhd Γ D' \ nbhd Γ C)) :=
      isCritical_of_equiv eM eW (fun _ _ => Iff.rfl) hDcrit
    have hUcrit : IsCritical (induce Γ (C ∪ D') (nbhd Γ (C ∪ D'))) :=
      isCritical_union_quotient hSFam.2.2.2 hD'crit hdisj
    rcases critical_bijection hD'crit with ⟨fD, hfDK⟩
    let SD : Set (M × W) := {p | ∃ m : D', p = (m.1, (fD m).1)}
    let S' : Set (M × W) := S ∪ SD
    have hfst : Prod.fst '' S' = C ∪ D' := by
      ext m
      simp only [S', Set.image_union, Set.mem_union, C]
      refine or_congr_right ⟨?_, ?_⟩
      · rintro ⟨p, ⟨x, rfl⟩, rfl⟩; exact x.2
      · intro hm; exact ⟨(m, (fD ⟨m, hm⟩).1), ⟨⟨m, hm⟩, rfl⟩, rfl⟩
    have hS'_mem : S' ∈ Fam := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro p (hpS | ⟨m, rfl⟩)
        · exact hSFam.1 p hpS
        · exact hfDK m
      · rintro p (hpS | ⟨m₁, rfl⟩) q (hqS | ⟨m₂, rfl⟩) h1
        · exact hSFam.2.1 p hpS q hqS h1
        · exact False.elim (Set.disjoint_left.1 hdisj ⟨p, hpS, rfl⟩ (h1 ▸ m₂.2))
        · exact False.elim (Set.disjoint_left.1 hdisj ⟨q, hqS, rfl⟩ (h1.symm ▸ m₁.2))
        · exact congrArg (fun x : D' => (fD x).1) (Subtype.ext h1)
      · rintro p (hpS | ⟨m₁, rfl⟩) q (hqS | ⟨m₂, rfl⟩) h2
        · exact hSFam.2.2.1 p hpS q hqS h2
        · exfalso
          have hmemC : p.2 ∈ nbhd Γ C := ⟨p.1, ⟨p, hpS, rfl⟩, hSFam.1 p hpS⟩
          rw [h2] at hmemC
          exact (fD m₂).2.2 hmemC
        · exfalso
          have hmemC : q.2 ∈ nbhd Γ C := ⟨q.1, ⟨q, hqS, rfl⟩, hSFam.1 q hqS⟩
          rw [← h2] at hmemC
          exact (fD m₁).2.2 hmemC
        · exact congrArg Subtype.val (fD.injective (Subtype.ext h2))
      · rw [hfst]
        exact hUcrit
    have hSsub : S' ⊆ S := hSmax hS'_mem Set.subset_union_left
    rcases hDne with ⟨m, hmD⟩
    have hmD' : m.1 ∈ D' := ⟨m, hmD, rfl⟩
    have hpS : (m.1, (fD ⟨m.1, hmD'⟩).1) ∈ S := hSsub (Or.inr ⟨⟨m.1, hmD'⟩, rfl⟩)
    exact m.2 ⟨(m.1, (fD ⟨m.1, hmD'⟩).1), hpS, rfl⟩
  · intro hunh himp
    rcases containsOneImpediment_elim himp with ⟨X, x, hxX, hXcrit⟩
    let X' : Set M := Subtype.val '' X
    have hx' : x.1 ∈ X' := ⟨x, hxX, rfl⟩
    let D' : Set M := X' \ {x.1}
    have hX'_sub : ∀ m ∈ X', ∃ hm : m ∈ Cᶜ, ⟨m, hm⟩ ∈ X := by
      rintro m ⟨⟨m', hm'⟩, hmX, rfl⟩
      exact ⟨hm', hmX⟩
    have hdisj : Disjoint C D' := by
      rw [Set.disjoint_left]
      rintro m hmC ⟨⟨⟨m', hm'⟩, _, rfl⟩, _⟩
      exact hm' hmC
    have hdisjX : Disjoint C X' := by
      rw [Set.disjoint_left]
      rintro m hmC ⟨⟨m', hm'⟩, _, rfl⟩
      exact hm' hmC
    have hnbhd_eq : ∀ w : W, w ∈ nbhd Γ X' \ nbhd Γ C ↔
        ∃ hm : w ∈ (nbhd Γ C)ᶜ, ⟨w, hm⟩ ∈ nbhd (induce Γ Cᶜ (nbhd Γ C)ᶜ) X := by
      intro w
      constructor
      · rintro ⟨⟨m, ⟨⟨m', hm'⟩, hmX, rfl⟩, hK⟩, hnotC⟩
        exact ⟨hnotC, ⟨⟨m', hm'⟩, hmX, hK⟩⟩
      · rintro ⟨hnotC, ⟨⟨m', hm'⟩, hmX, hK⟩⟩
        exact ⟨⟨m', ⟨⟨m', hm'⟩, hmX, rfl⟩, hK⟩, hnotC⟩
    let eM : (X \ {x} : Set (Cᶜ : Set M)) ≃ D' :=
      { toFun := fun m => ⟨m.1.1, ⟨m.1, m.2.1, rfl⟩, fun h => m.2.2 (Subtype.ext h)⟩
        invFun := fun m => ⟨⟨m.1, (hX'_sub m.1 m.2.1).1⟩, (hX'_sub m.1 m.2.1).2,
          fun h => m.2.2 (congrArg Subtype.val h)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let eW : nbhd (induce Γ Cᶜ (nbhd Γ C)ᶜ) X ≃ (nbhd Γ X' \ nbhd Γ C : Set W) :=
      { toFun := fun w => ⟨w.1.1, (hnbhd_eq w.1.1).2 ⟨w.1.2, w.2⟩⟩
        invFun := fun w => ⟨⟨w.1, ((hnbhd_eq w.1).1 w.2).1⟩, ((hnbhd_eq w.1).1 w.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hD'Xcrit : IsCritical (induce Γ D' (nbhd Γ X' \ nbhd Γ C)) :=
      isCritical_of_equiv eM eW (fun _ _ => Iff.rfl) hXcrit
    have hnbhd_DX : nbhd Γ D' \ nbhd Γ C = nbhd Γ X' \ nbhd Γ C := by
      apply Set.Subset.antisymm
      · exact Set.sdiff_subset_sdiff_left (fun w ⟨m, hm, hK⟩ => ⟨m, hm.1, hK⟩)
      · intro w hw
        rcases critical_bijection hD'Xcrit with ⟨fDX, hfDX⟩
        have hK : Γ.K (fDX.symm ⟨w, hw⟩).1 (fDX (fDX.symm ⟨w, hw⟩)).1 :=
          hfDX (fDX.symm ⟨w, hw⟩)
        rw [Equiv.apply_symm_apply] at hK
        exact ⟨⟨(fDX.symm ⟨w, hw⟩).1, (fDX.symm ⟨w, hw⟩).2, hK⟩, hw.2⟩
    have hD'crit : IsCritical (induce Γ D' (nbhd Γ D' \ nbhd Γ C)) := by
      rw [hnbhd_DX]
      exact hD'Xcrit
    have hUcrit : IsCritical (induce Γ (C ∪ D') (nbhd Γ (C ∪ D'))) :=
      isCritical_union_quotient hSFam.2.2.2 hD'crit hdisj
    have hCD_eq : C ∪ D' = (C ∪ X') \ {x.1} := by
      ext m
      simp only [D', Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro (hmC | ⟨hmX, hne⟩)
        · exact ⟨Or.inl hmC, fun h => Set.disjoint_left.1 hdisjX hmC (h ▸ hx')⟩
        · exact ⟨Or.inr hmX, hne⟩
      · rintro ⟨hmC | hmX, hne⟩
        · exact Or.inl hmC
        · exact Or.inr ⟨hmX, hne⟩
    have hnbhd_eq2 : nbhd Γ (C ∪ D') = nbhd Γ (C ∪ X') := by
      ext w
      constructor
      · rintro ⟨m, hm, hK⟩
        rw [hCD_eq] at hm
        exact ⟨m, hm.1, hK⟩
      · rintro ⟨m, hmC | hmX, hK⟩
        · exact ⟨m, Or.inl hmC, hK⟩
        · by_cases hwC : w ∈ nbhd Γ C
          · rcases hwC with ⟨m', hm', hK'⟩
            exact ⟨m', Or.inl hm', hK'⟩
          · have hw' : w ∈ nbhd Γ D' \ nbhd Γ C := by
              rw [hnbhd_DX]
              exact ⟨⟨m, hmX, hK⟩, hwC⟩
            rcases hw'.1 with ⟨m', hm', hK'⟩
            exact ⟨m', Or.inr hm', hK'⟩
    apply hunh
    apply containsOneImpediment_of_induce (X := C ∪ X') (x := x.1) (Or.inr hx')
    rw [← hCD_eq, ← hnbhd_eq2]
    exact hUcrit

/-- Reachability from `x` via alternating steps `(u, h(v)) ∈ K` in `X`. -/
private inductive AltReach {M W : Type u} (Γ : BipartiteGraph M W) (X : Set M) (x : X)
    (h : (({x}ᶜ : Set X)) → W) : X → Prop
  | base : AltReach Γ X x h x
  | step {u v : X} : AltReach Γ X x h u → (hv : v ≠ x) → Γ.K u.1 (h ⟨v, hv⟩) →
      AltReach Γ X x h v

private lemma altReach_exists_chain {M W : Type u} {Γ : BipartiteGraph M W} {X : Set M} {x : X}
    {h : (({x}ᶜ : Set X)) → W} {y : X} (hreach : AltReach Γ X x h y) :
    ∃ (k : ℕ) (u : ℕ → X), u 0 = x ∧ u k = y ∧
      ∀ j < k, ∃ hj : u (j + 1) ≠ x, Γ.K (u j).1 (h ⟨u (j + 1), hj⟩) := by
  induction hreach with
  | base =>
    exact ⟨0, fun _ => x, rfl, rfl, fun j hj => by omega⟩
  | @step u v _ hv hK ih =>
    rcases ih with ⟨k, seq, h0, hk, hstep⟩
    refine ⟨k + 1, fun j => if j ≤ k then seq j else v, ?_, ?_, ?_⟩
    · simp [h0]
    · simp
    · intro j hj
      by_cases hjk : j < k
      · have h1 : j ≤ k := Nat.le_of_lt hjk
        have h2 : j + 1 ≤ k := hjk
        simp only [h1, h2, ↓reduceIte]
        exact hstep j hjk
      · have hjkeq : j = k := by omega
        have h1 : j ≤ k := by omega
        have h2 : ¬ (j + 1 ≤ k) := by omega
        simp only [h1, h2, ↓reduceIte]
        have hseqj : seq j = u := by rw [hjkeq, hk]
        exact ⟨hv, by rw [hseqj]; exact hK⟩

private lemma altReach_exists_simple_chain {M W : Type u} {Γ : BipartiteGraph M W} {X : Set M}
    {x : X} {h : (({x}ᶜ : Set X)) → W} {y : X} (hreach : AltReach Γ X x h y) :
    ∃ (k : ℕ) (u : ℕ → X), u 0 = x ∧ u k = y ∧
      (∀ i j, i ≤ k → j ≤ k → u i = u j → i = j) ∧
      ∀ j < k, ∃ hj : u (j + 1) ≠ x, Γ.K (u j).1 (h ⟨u (j + 1), hj⟩) := by
  classical
  have hex : ∃ k : ℕ, ∃ u : ℕ → X, u 0 = x ∧ u k = y ∧
      ∀ j < k, ∃ hj : u (j + 1) ≠ x, Γ.K (u j).1 (h ⟨u (j + 1), hj⟩) :=
    altReach_exists_chain hreach
  let k := Nat.find hex
  rcases Nat.find_spec hex with ⟨u, h0, hk, hstep⟩
  refine ⟨k, u, h0, hk, ?_, hstep⟩
  intro i j hi hj huij
  by_contra hne
  wlog hilt : i < j generalizing i j
  · exact this j i hj hi huij.symm (Ne.symm hne) (by omega)
  let d := j - i
  let k' := k - d
  have hk'lt : k' < k := by omega
  let u' : ℕ → X := fun t => if t < i then u t else u (t + d)
  have hu' : ∃ u'' : ℕ → X, u'' 0 = x ∧ u'' k' = y ∧
      ∀ t < k', ∃ ht : u'' (t + 1) ≠ x, Γ.K (u'' t).1 (h ⟨u'' (t + 1), ht⟩) := by
    refine ⟨u', ?_, ?_, ?_⟩
    · by_cases hi0 : i = 0
      · subst hi0
        simp only [u', not_lt_zero, ↓reduceIte, zero_add]
        have hdeq : d = j := by omega
        rw [hdeq, ← huij, h0]
      · simp [u', Nat.pos_of_ne_zero hi0, h0]
    · have hk'ge : ¬ (k' < i) := by omega
      simp only [u', hk'ge, ↓reduceIte]
      have : k' + d = k := by omega
      rw [this, hk]
    · intro t ht
      by_cases hti : t + 1 < i
      · have ht1 : t < i := by omega
        have hu1 : u' t = u t := if_pos ht1
        have hu2 : u' (t + 1) = u (t + 1) := if_pos hti
        rcases hstep t (by omega) with ⟨hneq, hK⟩
        refine ⟨by rwa [hu2], ?_⟩
        have hsub : (⟨u' (t + 1), by rwa [hu2]⟩ : ({x}ᶜ : Set X)) = ⟨u (t + 1), hneq⟩ :=
          Subtype.ext hu2
        rw [hu1, hsub]
        exact hK
      · by_cases hti2 : t < i
        · have ht1eq : t + 1 = i := by omega
          have htd : t + 1 + d = j := by omega
          have hu1 : u' t = u t := if_pos hti2
          have hu2 : u' (t + 1) = u j := by simp only [u', hti, ↓reduceIte, htd]
          rcases hstep t (by omega) with ⟨hneq, hK⟩
          have hu2' : u' (t + 1) = u (t + 1) := by rw [hu2, ← huij, ht1eq]
          refine ⟨by rwa [hu2'], ?_⟩
          have hsub : (⟨u' (t + 1), by rwa [hu2']⟩ : ({x}ᶜ : Set X)) = ⟨u (t + 1), hneq⟩ :=
            Subtype.ext hu2'
          rw [hu1, hsub]
          exact hK
        · have hu1 : u' t = u (t + d) := if_neg hti2
          have htd1 : t + 1 + d = (t + d) + 1 := by omega
          have hu2 : u' (t + 1) = u ((t + d) + 1) := by simp only [u', hti, ↓reduceIte, htd1]
          rcases hstep (t + d) (by omega) with ⟨hneq, hK⟩
          refine ⟨by rwa [hu2], ?_⟩
          have hsub : (⟨u' (t + 1), by rwa [hu2]⟩ : ({x}ᶜ : Set X)) = ⟨u ((t + d) + 1), hneq⟩ :=
            Subtype.ext hu2
          rw [hu1, hsub]
          exact hK
  exact Nat.find_min hex hk'lt hu'

/-- Step 3 (Lemma A'): Deleting any single right vertex `w₀` from an unhindered bipartite
graph `Γ` with no nonempty critical subset preserves unhinderedness. -/
private lemma unhindered_delete_right {M W : Type u} {Γ : BipartiteGraph M W}
    (hunh : Unhindered Γ) (hnocrit : NoNonemptyCritical Γ) (w₀ : W) :
    Unhindered (induce Γ Set.univ {w₀}ᶜ) := by
  classical
  let Γ' := induce Γ Set.univ {w₀}ᶜ
  intro himp
  rcases containsOneImpediment_elim himp with ⟨X', x', hx'X', hX'crit⟩
  let X : Set M := Subtype.val '' X'
  let x : M := x'.1
  have hxX : x ∈ X := ⟨x', hx'X', rfl⟩
  have hnbhd'_eq : ∀ S : Set (Set.univ : Set M), ∀ w : W,
      w ∈ nbhd Γ (Subtype.val '' S) \ {w₀} ↔
      ∃ hw : w ≠ w₀, ⟨w, hw⟩ ∈ nbhd Γ' S := by
    intro S w
    constructor
    · rintro ⟨⟨m, ⟨⟨m', hm'⟩, hmS, rfl⟩, hK⟩, hw0⟩
      exact ⟨hw0, ⟨⟨m', hm'⟩, hmS, hK⟩⟩
    · rintro ⟨hw0, ⟨⟨m', hm'⟩, hmS, hK⟩⟩
      exact ⟨⟨m', ⟨⟨m', hm'⟩, hmS, rfl⟩, hK⟩, hw0⟩
  have hX'_sub : ∀ m ∈ X, ⟨m, trivial⟩ ∈ X' := by
    rintro m ⟨⟨m', _⟩, hmX', rfl⟩; exact hmX'
  let eMX : (X' \ {x'} : Set (Set.univ : Set M)) ≃ (X \ {x} : Set M) :=
    { toFun := fun m => ⟨m.1.1, ⟨m.1, m.2.1, rfl⟩, fun h => m.2.2 (Subtype.ext h)⟩
      invFun := fun m => ⟨⟨m.1, trivial⟩, hX'_sub m.1 m.2.1,
        fun h => m.2.2 (congrArg Subtype.val h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eWX : nbhd Γ' X' ≃ (nbhd Γ X \ {w₀} : Set W) :=
    { toFun := fun w => ⟨w.1.1, (hnbhd'_eq X' w.1.1).2 ⟨w.1.2, w.2⟩⟩
      invFun := fun w => ⟨⟨w.1, ((hnbhd'_eq X' w.1).1 w.2).1⟩, ((hnbhd'_eq X' w.1).1 w.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hXcrit : IsCritical (induce Γ (X \ {x}) (nbhd Γ X \ {w₀})) :=
    isCritical_of_equiv eMX eWX (fun _ _ => Iff.rfl) hX'crit
  by_cases hw0X : w₀ ∈ nbhd Γ X
  · -- Case 2: w₀ ∈ W[X]. Take alternating reachability closure Y ⊆ X from x.
    rcases critical_bijection hXcrit with ⟨h₀, hh₀⟩
    let eXsub : (({⟨x, hxX⟩}ᶜ : Set X)) ≃ (X \ {x} : Set M) :=
      { toFun := fun m => ⟨m.1.1, m.1.2, fun h => m.2 (Subtype.ext h)⟩
        invFun := fun m => ⟨⟨m.1, m.2.1⟩, fun h => m.2.2 (congrArg Subtype.val h)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let hX : (({⟨x, hxX⟩}ᶜ : Set X)) ≃ (nbhd Γ X \ {w₀} : Set W) := eXsub.trans h₀
    have hhX : ∀ m, Γ.K m.1.1 (hX m).1 := fun m => hh₀ (eXsub m)
    let Ysub : Set X := {u : X | AltReach Γ X ⟨x, hxX⟩ (fun m => (hX m).1) u}
    let Y : Set M := Subtype.val '' Ysub
    have hxYsub : ⟨x, hxX⟩ ∈ Ysub := AltReach.base
    have hxY : x ∈ Y := ⟨⟨x, hxX⟩, hxYsub, rfl⟩
    have hYsubX : Y ⊆ X := fun _ ⟨u, _, hu⟩ => hu ▸ u.2
    have hWY' : ∀ w : (nbhd Γ X \ {w₀} : Set W),
        w.1 ∈ nbhd Γ Y \ {w₀} ↔ (hX.symm w).1 ∈ Ysub := by
      intro w
      constructor
      · rintro ⟨⟨m, ⟨u, huY, rfl⟩, hK⟩, _⟩
        have hv : (hX.symm w).1 ≠ ⟨x, hxX⟩ := (hX.symm w).2
        have hK' : Γ.K u.1 (hX ⟨(hX.symm w).1, hv⟩).1 := by
          have : hX ⟨(hX.symm w).1, hv⟩ = w := by convert hX.apply_symm_apply w
          rwa [this]
        exact AltReach.step huY hv hK'
      · intro huY
        refine ⟨⟨(hX.symm w).1.1, ⟨(hX.symm w).1, huY, rfl⟩, ?_⟩, w.2.2⟩
        have := hhX (hX.symm w)
        simpa using this
    have hY'crit : IsCritical (induce Γ (Y \ {x}) (nbhd Γ Y \ {w₀})) := by
      let fY : (Y \ {x} : Set M) → (nbhd Γ Y \ {w₀} : Set W) := fun m =>
        let mX : ({⟨x, hxX⟩}ᶜ : Set X) := ⟨⟨m.1, hYsubX m.2.1⟩, fun h => m.2.2 (val_eq h)⟩
        ⟨(hX mX).1, (hWY' (hX mX)).2 (by
          rw [Equiv.symm_apply_apply]
          rcases m.2.1 with ⟨u, hu, hu'⟩
          have heq : u = mX.1 := Subtype.ext hu'
          exact heq ▸ hu)⟩
      refine ⟨⟨fY, ?_, ?_⟩, ?_⟩
      · intro a b hab
        have hval : hX ⟨⟨a.1, hYsubX a.2.1⟩, fun h => a.2.2 (val_eq h)⟩ =
            hX ⟨⟨b.1, hYsubX b.2.1⟩, fun h => b.2.2 (val_eq h)⟩ :=
          Subtype.ext (val_eq hab)
        have := hX.injective hval
        exact Subtype.ext (congrArg (fun z : ({⟨x, hxX⟩}ᶜ : Set X) => z.1.1) this)
      · intro m
        exact hhX ⟨⟨m.1, hYsubX m.2.1⟩, fun h => m.2.2 (val_eq h)⟩
      · intro g ⟨hginj, hgK⟩ w
        have hYnbhd_sub : nbhd Γ Y \ {w₀} ⊆ nbhd Γ X \ {w₀} :=
          Set.sdiff_subset_sdiff_left (fun z ⟨u, hu, hK⟩ => ⟨u, hYsubX hu, hK⟩)
        let gext : (X \ {x} : Set M) → (nbhd Γ X \ {w₀} : Set W) := fun m =>
          if hm : m.1 ∈ Y then ⟨(g ⟨m.1, hm, m.2.2⟩).1, hYnbhd_sub (g ⟨m.1, hm, m.2.2⟩).2⟩
          else h₀ m
        have hgext : IsEspousal (induce Γ (X \ {x}) (nbhd Γ X \ {w₀})) gext := by
          refine ⟨?_, ?_⟩
          · intro a b hab
            have hval := val_eq hab
            simp only [gext] at hval
            split_ifs at hval with ha hb hb2
            · have heq : (⟨a.1, ha, a.2.2⟩ : (Y \ {x} : Set M)) = ⟨b.1, hb, b.2.2⟩ :=
                hginj (Subtype.ext hval)
              exact Subtype.ext (val_eq heq)
            · exfalso
              have hmem : (h₀ b).1 ∈ nbhd Γ Y \ {w₀} := by
                rw [← hval]; exact (g ⟨a.1, ha, a.2.2⟩).2
              have hreach : (hX.symm (h₀ b)).1 ∈ Ysub := (hWY' (h₀ b)).1 hmem
              have heq : (hX.symm (h₀ b)).1 = ⟨b.1, b.2.1⟩ := by
                change (eXsub.symm (h₀.symm (h₀ b))).1 = ⟨b.1, b.2.1⟩
                simp [eXsub]
              rw [heq] at hreach
              exact hb ⟨⟨b.1, b.2.1⟩, hreach, rfl⟩
            · exfalso
              have hmem : (h₀ a).1 ∈ nbhd Γ Y \ {w₀} := by
                rw [hval]; exact (g ⟨b.1, hb2, b.2.2⟩).2
              have hreach : (hX.symm (h₀ a)).1 ∈ Ysub := (hWY' (h₀ a)).1 hmem
              have heq : (hX.symm (h₀ a)).1 = ⟨a.1, a.2.1⟩ := by
                change (eXsub.symm (h₀.symm (h₀ a))).1 = ⟨a.1, a.2.1⟩
                simp [eXsub]
              rw [heq] at hreach
              exact ha ⟨⟨a.1, a.2.1⟩, hreach, rfl⟩
            · exact h₀.injective (Subtype.ext hval)
          · intro m
            simp only [gext, induce]
            split_ifs with hm
            · exact hgK ⟨m.1, hm, m.2.2⟩
            · exact hh₀ m
        rcases hXcrit.2 gext hgext ⟨w.1, hYnbhd_sub w.2⟩ with ⟨m, hm⟩
        by_cases hmY : m.1 ∈ Y
        · refine ⟨⟨m.1, hmY, m.2.2⟩, Subtype.ext ?_⟩
          have := congrArg Subtype.val hm
          simpa [gext, hmY] using this
        · exfalso
          have hval : (h₀ m).1 = w.1 := by
            have := congrArg Subtype.val hm
            simpa [gext, hmY] using this
          have hreach : (hX.symm (h₀ m)).1 ∈ Ysub := (hWY' (h₀ m)).1 (hval ▸ w.2)
          have heq : (hX.symm (h₀ m)).1 = ⟨m.1, m.2.1⟩ := by
            change (eXsub.symm (h₀.symm (h₀ m))).1 = ⟨m.1, m.2.1⟩
            simp [eXsub]
          rw [heq] at hreach
          exact hmY ⟨⟨m.1, m.2.1⟩, hreach, rfl⟩
    by_cases hw0Y : w₀ ∈ nbhd Γ Y
    · -- Subcase 2b: w₀ ∈ W[Y], so (Y, W[Y]) is a nonempty critical subset of Γ!
      apply hnocrit Y ⟨x, hxY⟩
      rcases critical_bijection hY'crit with ⟨hY, hhY⟩
      refine ⟨?_, ?_⟩
      · rcases hw0Y with ⟨y, ⟨yX, hyX, rfl⟩, hKy0⟩
        rcases altReach_exists_simple_chain hyX with ⟨k, u, hu0, huk, hunodup, hustep⟩
        have hu_mem : ∀ j ≤ k, u j ∈ Ysub := by
          intro j hj
          induction j with
          | zero => rw [hu0]; exact AltReach.base
          | succ j ih =>
            rcases hustep j (by omega) with ⟨hj1, hKj⟩
            exact AltReach.step (ih (by omega)) hj1 hKj
        have hu_ne : ∀ j, 0 < j → j ≤ k → u j ≠ ⟨x, hxX⟩ := by
          intro j hj0 hjk hxeq
          have := hunodup j 0 hjk (Nat.zero_le k) (hxeq.trans hu0.symm)
          omega
        let hY' : (Y \ {x} : Set M) → (nbhd Γ Y \ {w₀} : Set W) := fun m =>
          let mX : ({⟨x, hxX⟩}ᶜ : Set X) := ⟨⟨m.1, hYsubX m.2.1⟩, fun h => m.2.2 (val_eq h)⟩
          ⟨(hX mX).1, (hWY' (hX mX)).2 (by
            rw [Equiv.symm_apply_apply]
            rcases m.2.1 with ⟨v, hv, hv'⟩
            have heq : v = mX.1 := Subtype.ext hv'
            exact heq ▸ hv)⟩
        let h'' : Y → nbhd Γ Y := fun m =>
          if hex : ∃ j ≤ k, (u j).1 = m.1 then
            let j := Classical.choose hex
            if hjk : j < k then
              let hj1 : u (j + 1) ≠ ⟨x, hxX⟩ := hu_ne (j + 1) (Nat.succ_pos j) hjk
              let wj := hX ⟨u (j + 1), hj1⟩
              ⟨wj.1, ((hWY' wj).2 (by rw [Equiv.symm_apply_apply]; exact hu_mem (j + 1) hjk)).1⟩
            else
              ⟨w₀, ⟨yX.1, ⟨yX, hyX, rfl⟩, hKy0⟩⟩
          else
            have hne : m.1 ≠ x := fun h => hex ⟨0, Nat.zero_le k, by rw [hu0, h]⟩
            ⟨(hY' ⟨m.1, m.2, hne⟩).1, (hY' ⟨m.1, m.2, hne⟩).2.1⟩
        refine ⟨h'', ?_, ?_⟩
        · intro a b hab
          have hval := val_eq hab
          simp only [h''] at hval
          by_cases ha : ∃ j ≤ k, (u j).1 = a.1 <;> by_cases hb : ∃ j ≤ k, (u j).1 = b.1
          · simp only [ha, hb, ↓reduceDIte] at hval
            by_cases hjak : Classical.choose ha < k <;> by_cases hjbk : Classical.choose hb < k
            · simp only [hjak, hjbk, ↓reduceDIte] at hval
              have h1 := hX.injective (Subtype.ext hval)
              have h2 : u (Classical.choose ha + 1) = u (Classical.choose hb + 1) := val_eq h1
              have h3 := hunodup _ _ hjak hjbk h2
              have h4 : Classical.choose ha = Classical.choose hb := Nat.succ.inj h3
              exact Subtype.ext (by
                rw [← (Classical.choose_spec ha).2, ← (Classical.choose_spec hb).2, h4])
            · simp only [hjak, hjbk, ↓reduceDIte] at hval
              exact False.elim ((hX ⟨u (Classical.choose ha + 1), hu_ne _ (Nat.succ_pos _) hjak⟩).2.2 hval)
            · simp only [hjak, hjbk, ↓reduceDIte] at hval
              exact False.elim ((hX ⟨u (Classical.choose hb + 1), hu_ne _ (Nat.succ_pos _) hjbk⟩).2.2 hval.symm)
            · have haeq : Classical.choose ha = k := by
                have := (Classical.choose_spec ha).1; omega
              have hbeq : Classical.choose hb = k := by
                have := (Classical.choose_spec hb).1; omega
              exact Subtype.ext (by
                rw [← (Classical.choose_spec ha).2, ← (Classical.choose_spec hb).2, haeq, hbeq])
          · simp only [ha, hb, ↓reduceDIte] at hval
            by_cases hjak : Classical.choose ha < k
            · simp only [hjak, ↓reduceDIte] at hval
              have h1 := hX.injective (Subtype.ext hval)
              have h2 : (u (Classical.choose ha + 1)).1 = b.1 :=
                congrArg (fun z : ({⟨x, hxX⟩}ᶜ : Set X) => z.1.1) h1
              exact False.elim (hb ⟨Classical.choose ha + 1, hjak, h2⟩)
            · simp only [hjak, ↓reduceDIte] at hval
              exact False.elim ((hY' ⟨b.1, b.2, fun h => hb ⟨0, Nat.zero_le k, by rw [hu0, h]⟩⟩).2.2 hval.symm)
          · simp only [ha, hb, ↓reduceDIte] at hval
            by_cases hjbk : Classical.choose hb < k
            · simp only [hjbk, ↓reduceDIte] at hval
              have h1 := hX.injective (Subtype.ext hval)
              have h2 : a.1 = (u (Classical.choose hb + 1)).1 :=
                congrArg (fun z : ({⟨x, hxX⟩}ᶜ : Set X) => z.1.1) h1
              exact False.elim (ha ⟨Classical.choose hb + 1, hjbk, h2.symm⟩)
            · simp only [hjbk, ↓reduceDIte] at hval
              exact False.elim ((hY' ⟨a.1, a.2, fun h => ha ⟨0, Nat.zero_le k, by rw [hu0, h]⟩⟩).2.2 hval)
          · simp only [ha, hb, ↓reduceDIte] at hval
            have h1 := hX.injective (Subtype.ext hval)
            exact Subtype.ext (congrArg (fun z : ({⟨x, hxX⟩}ᶜ : Set X) => z.1.1) h1)
        · intro m
          simp only [h'', restrict]
          split_ifs with hex hjk
          · have hspec := Classical.choose_spec hex
            rcases hustep (Classical.choose hex) hjk with ⟨_, hK⟩
            rw [hspec.2] at hK
            exact hK
          · have hspec := Classical.choose_spec hex
            have hjeq : Classical.choose hex = k := by omega
            have hmy : yX.1 = m.1 := by rw [← huk, ← hjeq, hspec.2]
            rw [← hmy]
            exact hKy0
          · exact hhX ⟨⟨m.1, hYsubX m.2⟩, fun h => hex ⟨0, Nat.zero_le k, by rw [hu0, congrArg Subtype.val h]⟩⟩
      · intro g ⟨hginj, hgK⟩ v
        by_contra hvnot
        by_cases hv0 : v.1 = w₀
        · have hg_ne : ∀ m : Y, (g m).1 ≠ w₀ := fun m hm =>
            hvnot ⟨m, Subtype.ext (hm.trans hv0.symm)⟩
          let g' : (Y \ {x} : Set M) → (nbhd Γ Y \ {w₀} : Set W) := fun m =>
            ⟨(g ⟨m.1, m.2.1⟩).1, (g ⟨m.1, m.2.1⟩).2, hg_ne ⟨m.1, m.2.1⟩⟩
          have hg' : IsEspousal (induce Γ (Y \ {x}) (nbhd Γ Y \ {w₀})) g' := by
            refine ⟨fun a b hab => ?_, fun m => hgK ⟨m.1, m.2.1⟩⟩
            have hval : (g ⟨a.1, a.2.1⟩).1 = (g ⟨b.1, b.2.1⟩).1 := val_eq hab
            exact Subtype.ext (val_eq (hginj (Subtype.ext hval)))
          rcases hY'crit.2 g' hg' ⟨(g ⟨x, hxY⟩).1, (g ⟨x, hxY⟩).2, hg_ne ⟨x, hxY⟩⟩ with ⟨m, hm⟩
          have hval : (g ⟨m.1, m.2.1⟩).1 = (g ⟨x, hxY⟩).1 := val_eq hm
          exact m.2.2 (val_eq (hginj (Subtype.ext hval)))
        · let step : nbhd Γ Y → nbhd Γ Y := fun z =>
            if hz : z.1 = w₀ then z
            else
              let p := hY.symm ⟨z.1, z.2, hz⟩
              g ⟨p.1, p.2.1⟩
          let z : ℕ → nbhd Γ Y := fun n => Nat.rec v (fun _ cur => step cur) n
          have hz0 : z 0 = v := rfl
          have hz_succ : ∀ n, z (n + 1) = step (z n) := fun _ => rfl
          by_cases hhit : ∃ n, (z n).1 = w₀
          · let k := Nat.find hhit
            have hk_eq : (z k).1 = w₀ := Nat.find_spec hhit
            have hk_lt : ∀ j < k, (z j).1 ≠ w₀ := fun j hj => Nat.find_min hhit hj
            have hk_pos : 0 < k := by
              by_contra h0
              have hk0 : k = 0 := by omega
              rw [hk0, hz0] at hk_eq
              exact hv0 hk_eq
            have hz_nodup : ∀ i j, i ≤ k → j ≤ k → z i = z j → i = j := by
              intro i j hi hj hij
              by_contra hne
              have hmin : ∀ s, ∀ i j, i + j = s → i ≤ k → j ≤ k → i < j → z i ≠ z j := by
                intro s
                induction s using Nat.strong_induction_on with
                | h s ih =>
                  intro i j hs hi' hj' hilt hzeq
                  cases i with
                  | zero =>
                    have hjm1 : j - 1 < k := by omega
                    have hjstep : z j = step (z (j - 1)) := by
                      have hj1 : j = (j - 1) + 1 := by omega
                      conv_lhs => rw [hj1]
                    have hne0 := hk_lt (j - 1) hjm1
                    simp only [step, hne0, ↓reduceDIte] at hjstep
                    rw [hz0] at hzeq
                    exact hvnot ⟨⟨(hY.symm ⟨(z (j - 1)).1, (z (j - 1)).2, hne0⟩).1,
                      (hY.symm ⟨(z (j - 1)).1, (z (j - 1)).2, hne0⟩).2.1⟩, hjstep.symm.trans hzeq.symm⟩
                  | succ i' =>
                    have hi'lt : i' < k := by omega
                    have hj'lt : j - 1 < k := by omega
                    have hne_i := hk_lt i' hi'lt
                    have hne_j := hk_lt (j - 1) hj'lt
                    have hzi : z (i' + 1) = g ⟨(hY.symm ⟨(z i').1, (z i').2, hne_i⟩).1,
                      (hY.symm ⟨(z i').1, (z i').2, hne_i⟩).2.1⟩ := by
                      simp [hz_succ, step, hne_i]
                    have hzj : z j = g ⟨(hY.symm ⟨(z (j - 1)).1, (z (j - 1)).2, hne_j⟩).1,
                      (hY.symm ⟨(z (j - 1)).1, (z (j - 1)).2, hne_j⟩).2.1⟩ := by
                      have hj1 : j = (j - 1) + 1 := by omega
                      conv_lhs => rw [hj1]
                      simp [hz_succ, step, hne_j]
                    rw [hzi, hzj] at hzeq
                    have hp_eq := val_eq (hginj hzeq)
                    have hhy_eq : hY.symm ⟨(z i').1, (z i').2, hne_i⟩ =
                        hY.symm ⟨(z (j - 1)).1, (z (j - 1)).2, hne_j⟩ := Subtype.ext hp_eq
                    have hz_prev : z i' = z (j - 1) :=
                      Subtype.ext (val_eq (hY.symm.injective hhy_eq))
                    exact ih (i' + (j - 1)) (by omega) i' (j - 1) rfl (by omega) (by omega) (by omega) hz_prev
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · exact hmin (i + j) i j rfl hi hj hlt hij
              · exact hmin (j + i) j i rfl hj hi hgt hij.symm
            let p : ∀ j, j < k → (Y \ {x} : Set M) := fun j hj =>
              hY.symm ⟨(z j).1, (z j).2, hk_lt j hj⟩
            have hp_img : ∀ (j : ℕ) (hj : j < k),
                g ⟨(p j hj).1, (p j hj).2.1⟩ = z (j + 1) := by
              intro j hj
              simp [hz_succ, step, hk_lt j hj, p]
            let g' : Y → (nbhd Γ Y \ {w₀} : Set W) := fun m =>
              if hex : ∃ j, ∃ hj : j < k, (p j hj).1 = m.1 then
                let j := Classical.choose hex
                let hj := Classical.choose (Classical.choose_spec hex)
                ⟨(z j).1, (z j).2, hk_lt j hj⟩
              else
                ⟨(g m).1, (g m).2, fun hgw0 => by
                  have hgk : g m = z k := Subtype.ext (hgw0.trans hk_eq.symm)
                  have hkm1 : k - 1 < k := by omega
                  have hpk : g ⟨(p (k - 1) hkm1).1, (p (k - 1) hkm1).2.1⟩ = z k := by
                    have := hp_img (k - 1) hkm1
                    have hkeq : k - 1 + 1 = k := by omega
                    rwa [hkeq] at this
                  have hmeq : m = ⟨(p (k - 1) hkm1).1, (p (k - 1) hkm1).2.1⟩ :=
                    hginj (hgk.trans hpk.symm)
                  exact hex ⟨k - 1, hkm1, (congrArg Subtype.val hmeq).symm⟩⟩
            have hg' : IsEspousal (induce Γ Y (nbhd Γ Y \ {w₀})) g' := by
              refine ⟨?_, ?_⟩
              · intro a b hab
                have hval := congrArg Subtype.val hab
                simp only [g'] at hval
                split_ifs at hval with ha hb hb2
                · have hja := Classical.choose (Classical.choose_spec ha)
                  have hjb := Classical.choose (Classical.choose_spec hb)
                  have hza := Classical.choose_spec (Classical.choose_spec ha)
                  have hzb := Classical.choose_spec (Classical.choose_spec hb)
                  have hj_eq : Classical.choose ha = Classical.choose hb :=
                    hz_nodup _ _ (Nat.le_of_lt hja) (Nat.le_of_lt hjb) (Subtype.ext hval)
                  have hp_eq : (p (Classical.choose ha) hja).1 = (p (Classical.choose hb) hjb).1 := by
                    simp only [p]
                    exact val_eq (congrArg hY.symm (Subtype.ext (congrArg (fun n => (z n).1) hj_eq)))
                  exact Subtype.ext (by rw [← hza, ← hzb, hp_eq])
                · exfalso
                  have hja := Classical.choose (Classical.choose_spec ha)
                  by_cases hj0 : Classical.choose ha = 0
                  · have hval' : (z (Classical.choose ha)).1 = (g b).1 := hval
                    rw [hj0, hz0] at hval'
                    exact hvnot ⟨b, Subtype.ext hval'.symm⟩
                  · have hjm1 : Classical.choose ha - 1 < k := by omega
                    have hgb : g b = z (Classical.choose ha) := Subtype.ext hval.symm
                    have hgp : g ⟨(p (Classical.choose ha - 1) hjm1).1,
                        (p (Classical.choose ha - 1) hjm1).2.1⟩ = z (Classical.choose ha) := by
                      have h1 := hp_img (Classical.choose ha - 1) hjm1
                      have h2 : Classical.choose ha - 1 + 1 = Classical.choose ha := by omega
                      rw [h2] at h1
                      exact h1
                    have hbeq := hginj (hgb.trans hgp.symm)
                    exact hb ⟨Classical.choose ha - 1, hjm1, (val_eq hbeq).symm⟩
                · exfalso
                  have hjb := Classical.choose (Classical.choose_spec hb2)
                  by_cases hj0 : Classical.choose hb2 = 0
                  · have hval' : (g a).1 = (z (Classical.choose hb2)).1 := hval
                    rw [hj0, hz0] at hval'
                    exact hvnot ⟨a, Subtype.ext hval'⟩
                  · have hjm1 : Classical.choose hb2 - 1 < k := by omega
                    have hga : g a = z (Classical.choose hb2) := Subtype.ext hval
                    have hgp : g ⟨(p (Classical.choose hb2 - 1) hjm1).1,
                        (p (Classical.choose hb2 - 1) hjm1).2.1⟩ = z (Classical.choose hb2) := by
                      have h1 := hp_img (Classical.choose hb2 - 1) hjm1
                      have h2 : Classical.choose hb2 - 1 + 1 = Classical.choose hb2 := by omega
                      rw [h2] at h1
                      exact h1
                    have haeq := hginj (hga.trans hgp.symm)
                    exact ha ⟨Classical.choose hb2 - 1, hjm1, (val_eq haeq).symm⟩
                · exact hginj (Subtype.ext hval)
              · intro m
                simp only [g', induce]
                split_ifs with hex
                · let j := Classical.choose hex
                  have hj : j < k := Classical.choose (Classical.choose_spec hex)
                  have hpm : (p j hj).1 = m.1 := Classical.choose_spec (Classical.choose_spec hex)
                  have hK : Γ.K (p j hj).1 (hY (p j hj)).1 := hhY (p j hj)
                  have hval : (hY (p j hj)).1 = (z j).1 := by simp [p]
                  change Γ.K m.1 (z j).1
                  rw [← hpm, ← hval]
                  exact hK
                · exact hgK m
            let g'' : (Y \ {x} : Set M) → (nbhd Γ Y \ {w₀} : Set W) := fun m => g' ⟨m.1, m.2.1⟩
            have hg'' : IsEspousal (induce Γ (Y \ {x}) (nbhd Γ Y \ {w₀})) g'' :=
              ⟨fun a b hab => Subtype.ext (val_eq (hg'.1 hab)), fun m => hg'.2 ⟨m.1, m.2.1⟩⟩
            rcases hY'crit.2 g'' hg'' (g' ⟨x, hxY⟩) with ⟨m, hm⟩
            exact m.2.2 (val_eq (hg'.1 hm))
          · push Not at hhit
            let wseq : ℕ → (nbhd Γ Y \ {w₀} : Set W) := fun n => ⟨(z n).1, (z n).2, hhit n⟩
            have hw_inj : Function.Injective wseq := by
              intro i j hij
              by_contra hne
              have hmin : ∀ s, ∀ i j, i + j = s → i < j → wseq i ≠ wseq j := by
                intro s
                induction s using Nat.strong_induction_on with
                | h s ih =>
                  intro i j hs hilt hweq
                  have hzeq : z i = z j := Subtype.ext (val_eq hweq)
                  cases i with
                  | zero =>
                    have hjstep : z j = g ⟨(hY.symm (wseq (j - 1))).1, (hY.symm (wseq (j - 1))).2.1⟩ := by
                      have hj1 : j = (j - 1) + 1 := by omega
                      conv_lhs => rw [hj1]
                      simp [hz_succ, step, hhit (j - 1), wseq]
                    rw [hz0] at hzeq
                    exact hvnot ⟨⟨(hY.symm (wseq (j - 1))).1, (hY.symm (wseq (j - 1))).2.1⟩,
                      hjstep.symm.trans hzeq.symm⟩
                  | succ i' =>
                    have hzi : z (i' + 1) = g ⟨(hY.symm (wseq i')).1, (hY.symm (wseq i')).2.1⟩ := by
                      simp [hz_succ, step, hhit i', wseq]
                    have hzj : z j = g ⟨(hY.symm (wseq (j - 1))).1, (hY.symm (wseq (j - 1))).2.1⟩ := by
                      have hj1 : j = (j - 1) + 1 := by omega
                      conv_lhs => rw [hj1]
                      simp [hz_succ, step, hhit (j - 1), wseq]
                    rw [hzi, hzj] at hzeq
                    have hp_eq : hY.symm (wseq i') = hY.symm (wseq (j - 1)) :=
                      Subtype.ext (val_eq (hginj hzeq))
                    exact ih (i' + (j - 1)) (by omega) i' (j - 1) rfl (by omega) (hY.symm.injective hp_eq)
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · exact hmin (i + j) i j rfl hlt hij
              · exact hmin (j + i) j i rfl hgt hij.symm
            have hwK : ∀ n, (induce Γ (Y \ {x}) (nbhd Γ Y \ {w₀})).K (hY.symm (wseq n)) (wseq (n + 1)) := by
              intro n
              have hzn : (wseq (n + 1)).1 = (g ⟨(hY.symm (wseq n)).1, (hY.symm (wseq n)).2.1⟩).1 := by
                simp [wseq, hz_succ, step, hhit n]
              change Γ.K (hY.symm (wseq n)).1 (wseq (n + 1)).1
              rw [hzn]
              exact hgK ⟨(hY.symm (wseq n)).1, (hY.symm (wseq n)).2.1⟩
            exact no_inf_path_of_critical hY'crit hY hhY wseq hw_inj hwK
    · -- Subcase 2a: w₀ ∉ W[Y], so Y is a 1-impediment in Γ!
      apply hunh
      apply containsOneImpediment_of_induce (X := Y) (x := x) hxY
      have hWYeq : nbhd Γ Y \ {w₀} = nbhd Γ Y := Set.sdiff_singleton_eq_self hw0Y
      rw [← hWYeq]
      exact hY'crit
  · -- Case 1: w₀ ∉ W[X], so X is already a 1-impediment in Γ!
    apply hunh
    apply containsOneImpediment_of_induce (X := X) (x := x) hxX
    have hWXeq : nbhd Γ X \ {w₀} = nbhd Γ X := Set.sdiff_singleton_eq_self hw0X
    rw [← hWXeq]
    exact hXcrit

/-- Inductive state for constructing an infinite simple directed path in `(V, E)`. -/
private structure PathStage {V : Type u} (E : V → V → Prop) where
  len : ℕ
  p : ℕ → V
  C : Set V
  D : Set V
  J : Set V
  F : V → V
  hlen : 0 < len
  hJD : J ⊆ D
  hnodup : ∀ i j, i < len → j < len → p i = p j → i = j
  hedge : ∀ i, i + 1 < len → E (p i) (p (i + 1))
  hFinj : Set.InjOn F C
  hFmap : Set.MapsTo F C D
  hFK : ∀ u ∈ C, E u (F u)
  hFJdisj : Disjoint (F '' C) J
  hpD : ∀ i < len, p i ∈ D
  hp_src : ∀ i < len, p i ∈ J ∨ (0 < i ∧ p (i - 1) ∈ C ∧ p i = F (p (i - 1)))
  hlast_notC : p (len - 1) ∉ C
  hunh : Unhindered (induce (BipartiteGraph.mk E) Cᶜ Dᶜ)
  hnocrit : NoNonemptyCritical (induce (BipartiteGraph.mk E) Cᶜ Dᶜ)

/-- Step 4: Every nonempty directed graph `(V, E)` whose bipartite double is unhindered and
has no nonempty critical subset contains an infinite simple directed path. -/
private lemma exists_inf_path_of_unhindered_no_crit {V : Type u} (E : V → V → Prop)
    (hV : Nonempty V)
    (hunh : Unhindered (BipartiteGraph.mk E))
    (hnocrit : NoNonemptyCritical (BipartiteGraph.mk E)) :
    ∃ v : ℕ → V, Function.Injective v ∧ ∀ n, E (v n) (v (n + 1)) := by
  classical
  by_contra hno
  let B : BipartiteGraph V V := BipartiteGraph.mk E
  have extend_F : ∀ (len0 : ℕ) (p0 : ℕ → V) (C D J : Set V) (F : V → V),
      0 < len0 →
      (∀ i j, i < len0 → j < len0 → p0 i = p0 j → i = j) →
      (∀ i, i + 1 < len0 → E (p0 i) (p0 (i + 1))) →
      Set.InjOn F C → Set.MapsTo F C D → (∀ u ∈ C, E u (F u)) → Disjoint (F '' C) J →
      (∀ i < len0, p0 i ∈ D) →
      (∀ i < len0, p0 i ∈ J ∨ (0 < i ∧ p0 (i - 1) ∈ C ∧ p0 i = F (p0 (i - 1)))) →
      ∃ (len1 : ℕ) (p1 : ℕ → V),
        len0 ≤ len1 ∧ (∀ i < len0, p1 i = p0 i) ∧
        (∀ i j, i < len1 → j < len1 → p1 i = p1 j → i = j) ∧
        (∀ i, i + 1 < len1 → E (p1 i) (p1 (i + 1))) ∧
        (∀ i < len1, p1 i ∈ D) ∧
        (∀ i < len1, p1 i ∈ J ∨ (0 < i ∧ p1 (i - 1) ∈ C ∧ p1 i = F (p1 (i - 1)))) ∧
        p1 (len1 - 1) ∉ C := by
    intro len0 p0 C D J F hlen0 hnodup0 hedge0 hFinj hFmap hFK hFJdisj hpD0 hp_src0
    let seq : ℕ → V := fun n =>
      if n < len0 then p0 n
      else Nat.rec (p0 (len0 - 1)) (fun _ cur => F cur) (n - (len0 - 1))
    have hseq_lt : ∀ n < len0, seq n = p0 n := fun n hn => by simp [seq, hn]
    have hseq_step : ∀ n, len0 - 1 ≤ n → seq (n + 1) = F (seq n) := by
      intro n hn
      have h1 : ¬ (n + 1 < len0) := by omega
      by_cases h2 : n < len0
      · have hneq : n = len0 - 1 := by omega
        subst hneq
        simp [seq, h1, h2]
      · simp only [seq, h1, h2, ↓reduceIte]
        have : n + 1 - (len0 - 1) = (n - (len0 - 1)) + 1 := by omega
        rw [this]
    have hexit : ∃ m, seq (len0 - 1 + m) ∉ C := by
      by_contra hall
      push Not at hall
      have hseqC : ∀ n, len0 - 1 ≤ n → seq n ∈ C := by
        intro n hn
        have := hall (n - (len0 - 1))
        have heq : len0 - 1 + (n - (len0 - 1)) = n := by omega
        rwa [heq] at this
      have hseq_src : ∀ i, seq i ∈ J ∨ (0 < i ∧ seq (i - 1) ∈ C ∧ seq i = F (seq (i - 1))) := by
        intro i
        by_cases hi : i < len0
        · rw [hseq_lt i hi]
          rcases hp_src0 i hi with hJ | ⟨hpos, hC, hF⟩
          · exact Or.inl hJ
          · exact Or.inr ⟨hpos, by rw [hseq_lt _ (by omega)]; exact hC,
              by rw [hseq_lt _ (by omega)]; exact hF⟩
        · refine Or.inr ⟨by omega, hseqC (i - 1) (by omega), ?_⟩
          have : i = (i - 1) + 1 := by omega
          conv_lhs => rw [this]
          exact hseq_step (i - 1) (by omega)
      have hseq_inj : Function.Injective seq := by
        intro i j hij
        by_contra hne
        have hmin : ∀ s, ∀ i j, i + j = s → i < j → seq i ≠ seq j := by
          intro s
          induction s using Nat.strong_induction_on with
          | h s ih =>
            intro i j hs hilt hseqeq
            by_cases hj : j < len0
            · rw [hseq_lt i (by omega), hseq_lt j hj] at hseqeq
              have := hnodup0 i j (by omega) hj hseqeq
              omega
            · have hjsrc : 0 < j ∧ seq (j - 1) ∈ C ∧ seq j = F (seq (j - 1)) := by
                refine ⟨by omega, hseqC (j - 1) (by omega), ?_⟩
                have : j = (j - 1) + 1 := by omega
                conv_lhs => rw [this]
                exact hseq_step (j - 1) (by omega)
              rcases hseq_src i with hiJ | ⟨hipos, hiC, hiF⟩
              · exact Set.disjoint_left.1 hFJdisj ⟨seq (j - 1), hjsrc.2.1, hjsrc.2.2.symm.trans hseqeq.symm⟩ hiJ
              · have hFeq : F (seq (i - 1)) = F (seq (j - 1)) := hiF.symm.trans (hseqeq.trans hjsrc.2.2)
                have hprev := hFinj hiC hjsrc.2.1 hFeq
                exact ih ((i - 1) + (j - 1)) (by omega) (i - 1) (j - 1) rfl (by omega) hprev
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hmin (i + j) i j rfl hlt hij
        · exact hmin (j + i) j i rfl hgt hij.symm
      have hseq_edge : ∀ n, E (seq n) (seq (n + 1)) := by
        intro n
        by_cases hn : n + 1 < len0
        · rw [hseq_lt n (by omega), hseq_lt (n + 1) hn]
          exact hedge0 n hn
        · rw [hseq_step n (by omega)]
          exact hFK (seq n) (hseqC n (by omega))
      exact hno ⟨seq, hseq_inj, hseq_edge⟩
    let m := Nat.find hexit
    have hm_notC : seq (len0 - 1 + m) ∉ C := Nat.find_spec hexit
    have hm_inC : ∀ t < m, seq (len0 - 1 + t) ∈ C := fun t ht => by
      by_contra hnot
      exact Nat.find_min hexit ht hnot
    let len1 := len0 + m
    have hseqC_lt : ∀ n, len0 - 1 ≤ n → n + 1 < len1 → seq n ∈ C := by
      intro n hn hlt
      have := hm_inC (n - (len0 - 1)) (by omega)
      have heq : len0 - 1 + (n - (len0 - 1)) = n := by omega
      rwa [heq] at this
    have hseq_src1 : ∀ i < len1, seq i ∈ J ∨ (0 < i ∧ seq (i - 1) ∈ C ∧ seq i = F (seq (i - 1))) := by
      intro i hi
      by_cases hi0 : i < len0
      · rw [hseq_lt i hi0]
        rcases hp_src0 i hi0 with hJ | ⟨hpos, hC, hF⟩
        · exact Or.inl hJ
        · exact Or.inr ⟨hpos, by rw [hseq_lt _ (by omega)]; exact hC,
            by rw [hseq_lt _ (by omega)]; exact hF⟩
      · refine Or.inr ⟨by omega, hseqC_lt (i - 1) (by omega) (by omega), ?_⟩
        have : i = (i - 1) + 1 := by omega
        conv_lhs => rw [this]
        exact hseq_step (i - 1) (by omega)
    refine ⟨len1, seq, by omega, hseq_lt, ?_, ?_, ?_, hseq_src1, ?_⟩
    · intro i j hi hj hij
      by_contra hne
      have hmin : ∀ s, ∀ i j, i + j = s → i < len1 → j < len1 → i < j → seq i ≠ seq j := by
        intro s
        induction s using Nat.strong_induction_on with
        | h s ih =>
          intro i j hs hi' hj' hilt hseqeq
          by_cases hj0 : j < len0
          · rw [hseq_lt i (by omega), hseq_lt j hj0] at hseqeq
            have := hnodup0 i j (by omega) hj0 hseqeq
            omega
          · have hjsrc : 0 < j ∧ seq (j - 1) ∈ C ∧ seq j = F (seq (j - 1)) := by
              refine ⟨by omega, hseqC_lt (j - 1) (by omega) (by omega), ?_⟩
              have : j = (j - 1) + 1 := by omega
              conv_lhs => rw [this]
              exact hseq_step (j - 1) (by omega)
            rcases hseq_src1 i hi' with hiJ | ⟨hipos, hiC, hiF⟩
            · exact Set.disjoint_left.1 hFJdisj ⟨seq (j - 1), hjsrc.2.1, hjsrc.2.2.symm.trans hseqeq.symm⟩ hiJ
            · have hFeq : F (seq (i - 1)) = F (seq (j - 1)) := hiF.symm.trans (hseqeq.trans hjsrc.2.2)
              have hprev := hFinj hiC hjsrc.2.1 hFeq
              exact ih ((i - 1) + (j - 1)) (by omega) (i - 1) (j - 1) rfl (by omega) (by omega) (by omega) hprev
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hmin (i + j) i j rfl hi hj hlt hij
      · exact hmin (j + i) j i rfl hj hi hgt hij.symm
    · intro i hi
      by_cases hi0 : i + 1 < len0
      · rw [hseq_lt i (by omega), hseq_lt (i + 1) hi0]
        exact hedge0 i hi0
      · rw [hseq_step i (by omega)]
        exact hFK (seq i) (hseqC_lt i (by omega) hi)
    · intro i hi
      by_cases hi0 : i < len0
      · rw [hseq_lt i hi0]; exact hpD0 i hi0
      · have hstep : seq i = F (seq (i - 1)) := by
          have : i = (i - 1) + 1 := by omega
          conv_lhs => rw [this]
          exact hseq_step (i - 1) (by omega)
        rw [hstep]
        exact hFmap (hseqC_lt (i - 1) (by omega) (by omega))
    · have : len1 - 1 = len0 - 1 + m := by omega
      rw [this]
      exact hm_notC
  have hstage0 : Nonempty (PathStage E) := by
    rcases hV with ⟨v₀⟩
    have hunh' : Unhindered (induce B Set.univ {v₀}ᶜ) :=
      unhindered_delete_right hunh hnocrit v₀
    rcases exists_max_critical (induce B Set.univ {v₀}ᶜ) with ⟨C0', f0', hf0K, hnocrit0', hunh0'⟩
    have hunh0 := hunh0' hunh'
    let C0 : Set V := Subtype.val '' C0'
    let W0 : Set V := Subtype.val '' (nbhd (induce B Set.univ {v₀}ᶜ) C0')
    let D0 : Set V := {v₀} ∪ W0
    have hC0_mem : ∀ u ∈ C0, ⟨u, trivial⟩ ∈ C0' := by
      rintro u ⟨⟨x, _⟩, hx, rfl⟩; exact hx
    let F0 : V → V := fun u =>
      if hu : u ∈ C0 then (f0' ⟨⟨u, trivial⟩, hC0_mem u hu⟩).1.1 else u
    have hF0inj : Set.InjOn F0 C0 := by
      intro x hx y hy hxy
      simp only [F0, hx, hy, ↓reduceDIte] at hxy
      have := f0'.injective (Subtype.ext (Subtype.ext hxy))
      exact congrArg (fun z : C0' => z.1.1) this
    have hF0map : Set.MapsTo F0 C0 D0 := by
      intro u hu
      simp only [F0, hu, ↓reduceDIte]
      exact Or.inr ⟨(f0' ⟨⟨u, trivial⟩, hC0_mem u hu⟩).1,
        (f0' ⟨⟨u, trivial⟩, hC0_mem u hu⟩).2, rfl⟩
    have hF0K : ∀ u ∈ C0, E u (F0 u) := by
      intro u hu
      simp only [F0, hu, ↓reduceDIte]
      exact hf0K ⟨⟨u, trivial⟩, hC0_mem u hu⟩
    have hF0Jdisj : Disjoint (F0 '' C0) {v₀} := by
      rw [Set.disjoint_singleton_right]
      rintro ⟨u, hu, heq⟩
      simp only [F0, hu, ↓reduceDIte] at heq
      exact (f0' ⟨⟨u, trivial⟩, hC0_mem u hu⟩).1.2 heq
    let eM0 : (C0'ᶜ : Set (Set.univ : Set V)) ≃ (C0ᶜ : Set V) :=
      { toFun := fun m => ⟨m.1.1, fun ⟨x, hx, hxm⟩ => m.2 (by rwa [show m.1 = x from Subtype.ext hxm.symm])⟩
        invFun := fun m => ⟨⟨m.1, trivial⟩, fun h => m.2 ⟨⟨m.1, trivial⟩, h, rfl⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let eW0 : ((nbhd (induce B Set.univ {v₀}ᶜ) C0')ᶜ : Set ({v₀}ᶜ : Set V)) ≃ (D0ᶜ : Set V) :=
      { toFun := fun w => ⟨w.1.1, by
          rintro (h0 | ⟨y, hy, hyw⟩)
          · exact w.1.2 h0
          · exact w.2 (by rwa [show w.1 = y from Subtype.ext hyw.symm])⟩
        invFun := fun w => ⟨⟨w.1, fun h0 => w.2 (Or.inl h0)⟩,
          fun h => w.2 (Or.inr ⟨⟨w.1, fun h0 => w.2 (Or.inl h0)⟩, h, rfl⟩)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hunh0_clean : Unhindered (induce B C0ᶜ D0ᶜ) :=
      unhindered_of_equiv eM0 eW0 (fun _ _ => Iff.rfl) hunh0
    have hnocrit0_clean : NoNonemptyCritical (induce B C0ᶜ D0ᶜ) :=
      noNonemptyCritical_of_equiv eM0 eW0 (fun _ _ => Iff.rfl) hnocrit0'
    rcases extend_F 1 (fun _ => v₀) C0 D0 {v₀} F0 (by omega)
      (fun i j hi hj _ => by omega) (fun i hi => by omega)
      hF0inj hF0map hF0K hF0Jdisj
      (fun _ _ => Or.inl rfl) (fun _ _ => Or.inl rfl) with
      ⟨len1, p1, hlen1, _, hnodup1, hedge1, hpD1, hpsrc1, hlast1⟩
    exact ⟨⟨len1, p1, C0, D0, {v₀}, F0, by omega, Set.subset_union_left, hnodup1, hedge1,
      hF0inj, hF0map, hF0K, hF0Jdisj, hpD1, hpsrc1, hlast1, hunh0_clean, hnocrit0_clean⟩⟩
  have hnext : ∀ s : PathStage E,
      ∃ s' : PathStage E, s.len < s'.len ∧ ∀ i < s.len, s'.p i = s.p i := by
    intro s
    rcases exists_neighbor_of_unhindered s.hunh ⟨s.p (s.len - 1), s.hlast_notC⟩ with ⟨⟨w, hwD⟩, hKw⟩
    have hunh' : Unhindered (induce (induce B s.Cᶜ s.Dᶜ) Set.univ {⟨w, hwD⟩}ᶜ) :=
      unhindered_delete_right s.hunh s.hnocrit ⟨w, hwD⟩
    rcases exists_max_critical (induce (induce B s.Cᶜ s.Dᶜ) Set.univ {⟨w, hwD⟩}ᶜ) with
      ⟨C', f', hf'K, hnocrit', hunh''⟩
    have hunh1 := hunh'' hunh'
    let C1' : Set V := (fun x : (s.Cᶜ : Set V) => x.1) '' (Subtype.val '' C')
    let W1' : Set V := (fun x : (s.Dᶜ : Set V) => x.1) ''
      (Subtype.val '' nbhd (induce (induce B s.Cᶜ s.Dᶜ) Set.univ {⟨w, hwD⟩}ᶜ) C')
    let C1 : Set V := s.C ∪ C1'
    let D1 : Set V := s.D ∪ {w} ∪ W1'
    let J1 : Set V := s.J ∪ {w}
    have hdisjC : Disjoint s.C C1' := by
      rw [Set.disjoint_left]
      rintro u huC ⟨⟨u', hu'⟩, _, rfl⟩
      exact hu' huC
    have hW1'sub : ∀ y ∈ W1', y ∉ s.D ∧ y ≠ w := by
      rintro y ⟨⟨y', hy'D⟩, ⟨⟨z, hz⟩, _, hzy⟩, rfl⟩
      refine ⟨hy'D, fun heq => hz (Subtype.ext ?_)⟩
      have hzy' : z.1 = y' := congrArg Subtype.val hzy
      exact hzy'.trans heq
    have hC1'_mem : ∀ u, u ∈ C1' → ∃ huC : u ∉ s.C, ⟨⟨u, huC⟩, trivial⟩ ∈ C' := by
      rintro u ⟨⟨u', hu'⟩, ⟨⟨x, _⟩, hxC', hxu⟩, rfl⟩
      have hx' : x = ⟨u', hu'⟩ := hxu
      subst hx'
      exact ⟨hu', hxC'⟩
    let F1 : V → V := fun u =>
      if hu : u ∈ s.C then s.F u
      else if hu' : u ∈ C1' then
        (f' ⟨⟨⟨u, (hC1'_mem u hu').1⟩, trivial⟩, (hC1'_mem u hu').2⟩).1.1.1
      else u
    have hF1_old : ∀ u ∈ s.C, F1 u = s.F u := fun u hu => by simp [F1, hu]
    have hF1_new_mem : ∀ u (hu' : u ∈ C1'), F1 u ∈ W1' := by
      intro u hu'
      have huC : u ∉ s.C := Set.disjoint_right.1 hdisjC hu'
      simp only [F1, huC, hu', ↓reduceDIte]
      let z := f' ⟨⟨⟨u, (hC1'_mem u hu').1⟩, trivial⟩, (hC1'_mem u hu').2⟩
      exact ⟨z.1.1, ⟨z.1, z.2, rfl⟩, rfl⟩
    have hF1inj : Set.InjOn F1 C1 := by
      intro x hx y hy hxy
      rcases hx with hxC | hxC' <;> rcases hy with hyC | hyC'
      · rw [hF1_old x hxC, hF1_old y hyC] at hxy
        exact s.hFinj hxC hyC hxy
      · exfalso
        have h1 : F1 x ∈ s.D := by rw [hF1_old x hxC]; exact s.hFmap hxC
        have h2 : F1 y ∈ W1' := hF1_new_mem y hyC'
        rw [hxy] at h1
        exact (hW1'sub _ h2).1 h1
      · exfalso
        have h1 : F1 y ∈ s.D := by rw [hF1_old y hyC]; exact s.hFmap hyC
        have h2 : F1 x ∈ W1' := hF1_new_mem x hxC'
        rw [← hxy] at h1
        exact (hW1'sub _ h2).1 h1
      · have hxnotC := Set.disjoint_right.1 hdisjC hxC'
        have hynotC := Set.disjoint_right.1 hdisjC hyC'
        simp only [F1, hxnotC, hynotC, hxC', hyC', ↓reduceDIte] at hxy
        have := f'.injective (Subtype.ext (Subtype.ext (Subtype.ext hxy)))
        exact congrArg (fun z : C' => z.1.1.1) this
    have hF1map : Set.MapsTo F1 C1 D1 := by
      rintro u (huC | huC')
      · rw [hF1_old u huC]; exact Or.inl (Or.inl (s.hFmap huC))
      · exact Or.inr (hF1_new_mem u huC')
    have hF1K : ∀ u ∈ C1, E u (F1 u) := by
      rintro u (huC | huC')
      · rw [hF1_old u huC]; exact s.hFK u huC
      · have hunotC := Set.disjoint_right.1 hdisjC huC'
        simp only [F1, hunotC, huC', ↓reduceDIte]
        exact hf'K ⟨⟨⟨u, (hC1'_mem u huC').1⟩, trivial⟩, (hC1'_mem u huC').2⟩
    have hF1Jdisj : Disjoint (F1 '' C1) J1 := by
      rw [Set.disjoint_left]
      rintro y ⟨u, huC | huC', rfl⟩ (hyJ | hyw)
      · rw [hF1_old u huC] at hyJ
        exact Set.disjoint_left.1 s.hFJdisj ⟨u, huC, rfl⟩ hyJ
      · rw [hF1_old u huC] at hyw
        have hD : s.F u ∈ s.D := s.hFmap huC
        rw [Set.mem_singleton_iff.1 hyw] at hD
        exact hwD hD
      · exact (hW1'sub _ (hF1_new_mem u huC')).1 (s.hJD hyJ)
      · exact (hW1'sub _ (hF1_new_mem u huC')).2 (Set.mem_singleton_iff.1 hyw)
    have hJ1D1 : J1 ⊆ D1 := by
      rintro y (hyJ | hyw)
      · exact Or.inl (Or.inl (s.hJD hyJ))
      · exact Or.inl (Or.inr hyw)
    let eM1 : (C'ᶜ : Set (Set.univ : Set (s.Cᶜ : Set V))) ≃ (C1ᶜ : Set V) :=
      { toFun := fun m => ⟨m.1.1.1, by
          rintro (hmC | ⟨⟨x, hxC⟩, ⟨⟨y, _⟩, hyC', hxy⟩, hxm⟩)
          · exact m.1.1.2 hmC
          · have h1 : y = m.1.1 := Subtype.ext (by
              have := congrArg Subtype.val hxy
              exact this.trans hxm)
            exact m.2 (by rwa [show m.1 = ⟨y, trivial⟩ from Subtype.ext h1.symm])⟩
        invFun := fun m => ⟨⟨⟨m.1, fun h => m.2 (Or.inl h)⟩, trivial⟩,
          fun h => m.2 (Or.inr ⟨⟨m.1, fun h => m.2 (Or.inl h)⟩,
            ⟨⟨⟨m.1, fun h => m.2 (Or.inl h)⟩, trivial⟩, h, rfl⟩, rfl⟩)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let eW1 : ((nbhd (induce (induce B s.Cᶜ s.Dᶜ) Set.univ {⟨w, hwD⟩}ᶜ) C')ᶜ :
        Set ({⟨w, hwD⟩}ᶜ : Set (s.Dᶜ : Set V))) ≃ (D1ᶜ : Set V) :=
      { toFun := fun z => ⟨z.1.1.1, by
          rintro ((hzD | hzw) | ⟨⟨x, hxD⟩, ⟨⟨y, hyw⟩, hyN, hxy⟩, hxz⟩)
          · exact z.1.1.2 hzD
          · exact z.1.2 (Subtype.ext (Set.mem_singleton_iff.1 hzw))
          · have h1 : y = z.1.1 := Subtype.ext (by
              have := congrArg Subtype.val hxy
              exact this.trans hxz)
            exact z.2 (by rwa [show z.1 = ⟨y, hyw⟩ from Subtype.ext h1.symm])⟩
        invFun := fun z =>
          have hzD : z.1 ∉ s.D := fun h => z.2 (Or.inl (Or.inl h))
          have hzw : (⟨z.1, hzD⟩ : (s.Dᶜ : Set V)) ≠ ⟨w, hwD⟩ := fun h =>
            z.2 (Or.inl (Or.inr (Set.mem_singleton_iff.2 (congrArg Subtype.val h))))
          ⟨⟨⟨z.1, hzD⟩, hzw⟩, fun h => z.2 (Or.inr ⟨⟨z.1, hzD⟩, ⟨⟨⟨z.1, hzD⟩, hzw⟩, h, rfl⟩, rfl⟩)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hunh1_clean : Unhindered (induce B C1ᶜ D1ᶜ) :=
      unhindered_of_equiv eM1 eW1 (fun _ _ => Iff.rfl) hunh1
    have hnocrit1_clean : NoNonemptyCritical (induce B C1ᶜ D1ᶜ) :=
      noNonemptyCritical_of_equiv eM1 eW1 (fun _ _ => Iff.rfl) hnocrit'
    -- Append w to s.p, then follow F1 until exiting C1
    let p_app : ℕ → V := fun i => if i < s.len then s.p i else w
    have hp_app_nodup : ∀ i j, i < s.len + 1 → j < s.len + 1 → p_app i = p_app j → i = j := by
      intro i j hi hj hij
      by_cases hi' : i < s.len <;> by_cases hj' : j < s.len
      · simp only [p_app, hi', hj', ↓reduceIte] at hij
        exact s.hnodup i j hi' hj' hij
      · exfalso
        simp only [p_app, hi', hj', ↓reduceIte] at hij
        have := s.hpD i hi'
        rw [hij] at this
        exact hwD this
      · exfalso
        simp only [p_app, hi', hj', ↓reduceIte] at hij
        have := s.hpD j hj'
        rw [← hij] at this
        exact hwD this
      · omega
    have hp_app_edge : ∀ i, i + 1 < s.len + 1 → E (p_app i) (p_app (i + 1)) := by
      intro i hi
      by_cases hi1 : i + 1 < s.len
      · have hi0 : i < s.len := by omega
        simp only [p_app, hi0, hi1, ↓reduceIte]
        exact s.hedge i hi1
      · have hieq : i = s.len - 1 := by omega
        have hi0 : i < s.len := by omega
        have h1 : p_app i = s.p (s.len - 1) := by dsimp [p_app]; rw [if_pos hi0, hieq]
        have h2 : p_app (i + 1) = w := by dsimp [p_app]; rw [if_neg hi1]
        rw [h1, h2]
        exact hKw
    have hp_app_D : ∀ i < s.len + 1, p_app i ∈ D1 := by
      intro i hi
      by_cases hi' : i < s.len
      · simp only [p_app, hi', ↓reduceIte]
        exact Or.inl (Or.inl (s.hpD i hi'))
      · simp only [p_app, hi', ↓reduceIte]
        exact Or.inl (Or.inr rfl)
    have hp_app_src : ∀ i < s.len + 1,
        p_app i ∈ J1 ∨ (0 < i ∧ p_app (i - 1) ∈ C1 ∧ p_app i = F1 (p_app (i - 1))) := by
      intro i hi
      by_cases hi' : i < s.len
      · simp only [p_app, hi', ↓reduceIte]
        rcases s.hp_src i hi' with hJ | ⟨hpos, hC, hF⟩
        · exact Or.inl (Or.inl hJ)
        · have him1 : i - 1 < s.len := by omega
          simp only [him1, ↓reduceIte]
          exact Or.inr ⟨hpos, Or.inl hC, by rw [hF1_old _ hC]; exact hF⟩
      · simp only [p_app, hi', ↓reduceIte]
        exact Or.inl (Or.inr rfl)
    rcases extend_F (s.len + 1) p_app C1 D1 J1 F1 (by omega)
      hp_app_nodup hp_app_edge hF1inj hF1map hF1K hF1Jdisj hp_app_D hp_app_src with
      ⟨len1, p1, hlen1, hpref1, hnodup1, hedge1, hpD1, hpsrc1, hlast1⟩
    refine ⟨⟨len1, p1, C1, D1, J1, F1, by omega, hJ1D1, hnodup1, hedge1,
      hF1inj, hF1map, hF1K, hF1Jdisj, hpD1, hpsrc1, hlast1, hunh1_clean, hnocrit1_clean⟩,
      by dsimp; omega, fun i hi => by
        dsimp
        rw [hpref1 i (by omega)]
        simp [p_app, hi]⟩
  -- Iterate stages to extract an infinite simple directed path
  let stage0 : PathStage E := Classical.choice hstage0
  let stepStage : PathStage E → PathStage E := fun s => Classical.choose (hnext s)
  have hstep_len : ∀ s, s.len < (stepStage s).len := fun s => (Classical.choose_spec (hnext s)).1
  have hstep_pref : ∀ s, ∀ i < s.len, (stepStage s).p i = s.p i :=
    fun s => (Classical.choose_spec (hnext s)).2
  let stages : ℕ → PathStage E := fun n => Nat.rec stage0 (fun _ s => stepStage s) n
  have hlen_ge : ∀ n, n < (stages n).len := by
    intro n
    induction n with
    | zero => exact stage0.hlen
    | succ n ih => exact lt_of_le_of_lt ih (hstep_len (stages n))
  have hpref_le : ∀ m n, m ≤ n → ∀ i < (stages m).len, (stages n).p i = (stages m).p i := by
    intro m n hmn
    induction hmn with
    | refl => intro _ _; rfl
    | @step k hmk ih =>
      intro i hi
      have hlen_mk : (stages m).len ≤ (stages k).len := by
        clear ih hi
        induction hmk with
        | refl => exact le_rfl
        | @step r _ ihr => exact le_trans ihr (Nat.le_of_lt (hstep_len (stages r)))
      exact (hstep_pref (stages k) i (lt_of_lt_of_le hi hlen_mk)).trans (ih i hi)
  let v : ℕ → V := fun n => (stages n).p n
  have hvinj : Function.Injective v := by
    intro i j hij
    let N := max i j
    have hiN : i ≤ N := le_max_left i j
    have hjN : j ≤ N := le_max_right i j
    have h1 : (stages N).p i = v i := hpref_le i N hiN i (hlen_ge i)
    have h2 : (stages N).p j = v j := hpref_le j N hjN j (hlen_ge j)
    have hlen_i : i < (stages N).len := lt_of_le_of_lt hiN (hlen_ge N)
    have hlen_j : j < (stages N).len := lt_of_le_of_lt hjN (hlen_ge N)
    exact (stages N).hnodup i j hlen_i hlen_j (h1.trans (hij.trans h2.symm))
  have hvedge : ∀ n, E (v n) (v (n + 1)) := by
    intro n
    have h1 : (stages (n + 1)).p n = v n := hpref_le n (n + 1) (Nat.le_succ n) n (hlen_ge n)
    have hlen_n1 : n + 1 < (stages (n + 1)).len := hlen_ge (n + 1)
    rw [← h1]
    exact (stages (n + 1)).hedge n hlen_n1
  exact hno ⟨v, hvinj, hvedge⟩

/-- Helper: If a disjoint-union bipartite graph on `(A₁ ∪ A₂, B₁ ∪ B₂)` with no cross-edges
is critical, then the `(A₁, B₁)` piece is critical (and symmetrically `(A₂, B₂)`). -/
private lemma isCritical_of_disjoint_split {M W : Type u} {Γ : BipartiteGraph M W}
    {A₁ A₂ : Set M} {B₁ B₂ : Set W}
    (_hAdisj : Disjoint A₁ A₂) (hBdisj : Disjoint B₁ B₂)
    (h1 : ∀ m ∈ A₁, ∀ w ∈ B₂, ¬ Γ.K m w)
    (h2 : ∀ m ∈ A₂, ∀ w ∈ B₁, ¬ Γ.K m w)
    (hcrit : IsCritical (induce Γ (A₁ ∪ A₂) (B₁ ∪ B₂))) :
    IsCritical (induce Γ A₁ B₁) := by
  classical
  rcases hcrit.1 with ⟨f₀, hf₀inj, hf₀K⟩
  have hf₀_mem1 : ∀ m : A₁, (f₀ ⟨m.1, Or.inl m.2⟩).1 ∈ B₁ := by
    intro m
    rcases (f₀ ⟨m.1, Or.inl m.2⟩).2 with hB1 | hB2
    · exact hB1
    · exact False.elim (h1 m.1 m.2 _ hB2 (hf₀K ⟨m.1, Or.inl m.2⟩))
  have hf₀_mem2 : ∀ m : A₂, (f₀ ⟨m.1, Or.inr m.2⟩).1 ∈ B₂ := by
    intro m
    rcases (f₀ ⟨m.1, Or.inr m.2⟩).2 with hB1 | hB2
    · exact False.elim (h2 m.1 m.2 _ hB1 (hf₀K ⟨m.1, Or.inr m.2⟩))
    · exact hB2
  refine ⟨?_, ?_⟩
  · refine ⟨fun m => ⟨(f₀ ⟨m.1, Or.inl m.2⟩).1, hf₀_mem1 m⟩, ?_, fun m => hf₀K ⟨m.1, Or.inl m.2⟩⟩
    intro x y hxy
    have hval : (f₀ ⟨x.1, Or.inl x.2⟩).1 = (f₀ ⟨y.1, Or.inl y.2⟩).1 := val_eq hxy
    exact Subtype.ext (val_eq (hf₀inj (Subtype.ext hval)))
  · intro g₁ ⟨hg₁inj, hg₁K⟩ w
    let g : (A₁ ∪ A₂ : Set M) → (B₁ ∪ B₂ : Set W) := fun m =>
      if hm : m.1 ∈ A₁ then ⟨(g₁ ⟨m.1, hm⟩).1, Or.inl (g₁ ⟨m.1, hm⟩).2⟩
      else ⟨(f₀ ⟨m.1, m.2⟩).1, Or.inr (hf₀_mem2 ⟨m.1, m.2.resolve_left hm⟩)⟩
    have hg : IsEspousal (induce Γ (A₁ ∪ A₂) (B₁ ∪ B₂)) g := by
      refine ⟨?_, ?_⟩
      · intro x y hxy
        have hval := val_eq hxy
        simp only [g] at hval
        split_ifs at hval with hx hy hy2
        · have heq : (⟨x.1, hx⟩ : A₁) = ⟨y.1, hy⟩ := hg₁inj (Subtype.ext hval)
          exact Subtype.ext (val_eq heq)
        · exfalso
          exact Set.disjoint_left.1 hBdisj (g₁ ⟨x.1, hx⟩).2
            (hval ▸ hf₀_mem2 ⟨y.1, y.2.resolve_left hy⟩)
        · exfalso
          exact Set.disjoint_left.1 hBdisj (g₁ ⟨y.1, hy2⟩).2
            (hval.symm ▸ hf₀_mem2 ⟨x.1, x.2.resolve_left hx⟩)
        · exact hf₀inj (Subtype.ext hval)
      · intro m
        simp only [g, induce]
        split_ifs with hm
        · exact hg₁K ⟨m.1, hm⟩
        · exact hf₀K m
    rcases hcrit.2 g hg ⟨w.1, Or.inl w.2⟩ with ⟨m, hm⟩
    by_cases hm1 : m.1 ∈ A₁
    · refine ⟨⟨m.1, hm1⟩, Subtype.ext ?_⟩
      have := congrArg Subtype.val hm
      simpa [g, hm1] using this
    · exfalso
      have hval : (f₀ m).1 = w.1 := by
        have := congrArg Subtype.val hm
        simpa [g, hm1] using this
      exact Set.disjoint_left.1 hBdisj w.2 (hval ▸ hf₀_mem2 ⟨m.1, m.2.resolve_left hm1⟩)

end OMA_mo_199869_Proof

open OMA.S_mo_199869 OMA_mo_199869_Proof in
theorem OMA.solution : type_of% @OMA.S_mo_199869.main := by
  classical
  intro M W Γ M₁ M₂ W₁ W₂ himp hM_union hM_disj hW_union hW_disj
  refine ⟨1, le_rfl, Cardinal.one_lt_aleph0.le, ?_⟩
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨hunh₁, hunh₂⟩
  -- Unpack 1-impediment Γ
  rcases himp with ⟨A₀, hA₀, hcrit₀⟩
  rcases exists_unique_of_mk_eq_one hA₀ with ⟨a, rfl⟩
  rcases critical_bijection hcrit₀ with ⟨h, hh⟩
  -- Take maximal critical subsets of Γ₁ and Γ₂
  let Γ₁ := induce Γ M₁ W₁
  let Γ₂ := induce Γ M₂ W₂
  rcases exists_max_critical Γ₁ with ⟨C₁', f₁', hf₁'K, hnocrit₁', hunh₁'⟩
  rcases exists_max_critical Γ₂ with ⟨C₂', f₂', hf₂'K, hnocrit₂', hunh₂'⟩
  have hq_unh₁ := hunh₁' hunh₁
  have hq_unh₂ := hunh₂' hunh₂
  -- Lift C₁', C₂', V₁', V₂' to M and W
  let C₁ : Set M := Subtype.val '' C₁'
  let C₂ : Set M := Subtype.val '' C₂'
  let V₁ : Set W := Subtype.val '' nbhd Γ₁ C₁'
  let V₂ : Set W := Subtype.val '' nbhd Γ₂ C₂'
  have hC₁_sub : C₁ ⊆ M₁ := fun _ ⟨x, _, hx⟩ => hx ▸ x.2
  have hC₂_sub : C₂ ⊆ M₂ := fun _ ⟨x, _, hx⟩ => hx ▸ x.2
  have hV₁_sub : V₁ ⊆ W₁ := fun _ ⟨x, _, hx⟩ => hx ▸ x.2
  have hV₂_sub : V₂ ⊆ W₂ := fun _ ⟨x, _, hx⟩ => hx ▸ x.2
  let M₁s : Set M := M₁ \ C₁
  let M₂s : Set M := M₂ \ C₂
  let W₁s : Set W := W₁ \ V₁
  let W₂s : Set W := W₂ \ V₂
  have hC₁_mem : ∀ m ∈ C₁, ∃ hm : m ∈ M₁, ⟨m, hm⟩ ∈ C₁' := by
    rintro m ⟨⟨m', hm'⟩, hmC, rfl⟩; exact ⟨hm', hmC⟩
  have hC₂_mem : ∀ m ∈ C₂, ∃ hm : m ∈ M₂, ⟨m, hm⟩ ∈ C₂' := by
    rintro m ⟨⟨m', hm'⟩, hmC, rfl⟩; exact ⟨hm', hmC⟩
  -- Transport unhinderedness and no-nonempty-critical to induce Γ Mᵢs Wᵢs
  let eM₁s : (C₁'ᶜ : Set M₁) ≃ M₁s :=
    { toFun := fun m => ⟨m.1.1, m.1.2, fun ⟨x, hx, hxm⟩ => m.2 (by rwa [show m.1 = x from Subtype.ext hxm.symm])⟩
      invFun := fun m => ⟨⟨m.1, m.2.1⟩, fun h => m.2.2 ⟨⟨m.1, m.2.1⟩, h, rfl⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eW₁s : ((nbhd Γ₁ C₁')ᶜ : Set W₁) ≃ W₁s :=
    { toFun := fun w => ⟨w.1.1, w.1.2, fun ⟨x, hx, hxw⟩ => w.2 (by rwa [show w.1 = x from Subtype.ext hxw.symm])⟩
      invFun := fun w => ⟨⟨w.1, w.2.1⟩, fun h => w.2.2 ⟨⟨w.1, w.2.1⟩, h, rfl⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eM₂s : (C₂'ᶜ : Set M₂) ≃ M₂s :=
    { toFun := fun m => ⟨m.1.1, m.1.2, fun ⟨x, hx, hxm⟩ => m.2 (by rwa [show m.1 = x from Subtype.ext hxm.symm])⟩
      invFun := fun m => ⟨⟨m.1, m.2.1⟩, fun h => m.2.2 ⟨⟨m.1, m.2.1⟩, h, rfl⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eW₂s : ((nbhd Γ₂ C₂')ᶜ : Set W₂) ≃ W₂s :=
    { toFun := fun w => ⟨w.1.1, w.1.2, fun ⟨x, hx, hxw⟩ => w.2 (by rwa [show w.1 = x from Subtype.ext hxw.symm])⟩
      invFun := fun w => ⟨⟨w.1, w.2.1⟩, fun h => w.2.2 ⟨⟨w.1, w.2.1⟩, h, rfl⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hunh₁s : Unhindered (induce Γ M₁s W₁s) :=
    unhindered_of_equiv eM₁s eW₁s (fun _ _ => Iff.rfl) hq_unh₁
  have hnocrit₁s : NoNonemptyCritical (induce Γ M₁s W₁s) :=
    noNonemptyCritical_of_equiv eM₁s eW₁s (fun _ _ => Iff.rfl) hnocrit₁'
  have hunh₂s : Unhindered (induce Γ M₂s W₂s) :=
    unhindered_of_equiv eM₂s eW₂s (fun _ _ => Iff.rfl) hq_unh₂
  have hnocrit₂s : NoNonemptyCritical (induce Γ M₂s W₂s) :=
    noNonemptyCritical_of_equiv eM₂s eW₂s (fun _ _ => Iff.rfl) hnocrit₂'
  -- Combined partial bijection f : U₀ → V₀
  let U₀ : Set M := C₁ ∪ C₂
  let V₀ : Set W := V₁ ∪ V₂
  have hC₁C₂_disj : Disjoint C₁ C₂ := hM_disj.mono hC₁_sub hC₂_sub
  have hV₁V₂_disj : Disjoint V₁ V₂ := hW_disj.mono hV₁_sub hV₂_sub
  let f : U₀ → V₀ := fun u =>
    if hu1 : u.1 ∈ C₁ then
      let z := f₁' ⟨⟨u.1, (hC₁_mem u.1 hu1).1⟩, (hC₁_mem u.1 hu1).2⟩
      ⟨z.1.1, Or.inl ⟨z.1, z.2, rfl⟩⟩
    else
      have hu2 : u.1 ∈ C₂ := u.2.resolve_left hu1
      let z := f₂' ⟨⟨u.1, (hC₂_mem u.1 hu2).1⟩, (hC₂_mem u.1 hu2).2⟩
      ⟨z.1.1, Or.inr ⟨z.1, z.2, rfl⟩⟩
  have hfinj : Function.Injective f := by
    intro x y hxy
    have hval := congrArg Subtype.val hxy
    simp only [f] at hval
    split_ifs at hval with hx hy hy2
    · have := f₁'.injective (Subtype.ext (Subtype.ext hval))
      exact Subtype.ext (congrArg (fun z : C₁' => z.1.1) this)
    · exfalso
      have h1 : (f₁' ⟨⟨x.1, (hC₁_mem x.1 hx).1⟩, (hC₁_mem x.1 hx).2⟩).1.1 ∈ V₁ :=
        ⟨_, (f₁' _).2, rfl⟩
      have h2 : (f₂' ⟨⟨y.1, (hC₂_mem y.1 (y.2.resolve_left hy)).1⟩,
          (hC₂_mem y.1 (y.2.resolve_left hy)).2⟩).1.1 ∈ V₂ := ⟨_, (f₂' _).2, rfl⟩
      rw [hval] at h1
      exact Set.disjoint_left.1 hV₁V₂_disj h1 h2
    · exfalso
      have h1 : (f₁' ⟨⟨y.1, (hC₁_mem y.1 hy2).1⟩, (hC₁_mem y.1 hy2).2⟩).1.1 ∈ V₁ :=
        ⟨_, (f₁' _).2, rfl⟩
      have h2 : (f₂' ⟨⟨x.1, (hC₂_mem x.1 (x.2.resolve_left hx)).1⟩,
          (hC₂_mem x.1 (x.2.resolve_left hx)).2⟩).1.1 ∈ V₂ := ⟨_, (f₂' _).2, rfl⟩
      rw [← hval] at h1
      exact Set.disjoint_left.1 hV₁V₂_disj h1 h2
    · have := f₂'.injective (Subtype.ext (Subtype.ext hval))
      exact Subtype.ext (congrArg (fun z : C₂' => z.1.1) this)
  have hfK : ∀ u : U₀, Γ.K u.1 (f u).1 := by
    intro u
    simp only [f]
    split_ifs with hu1
    · exact hf₁'K ⟨⟨u.1, (hC₁_mem u.1 hu1).1⟩, (hC₁_mem u.1 hu1).2⟩
    · exact hf₂'K ⟨⟨u.1, (hC₂_mem u.1 (u.2.resolve_left hu1)).1⟩,
        (hC₂_mem u.1 (u.2.resolve_left hu1)).2⟩
  -- Prove V₀ᶜ is nonempty
  have hWstar_ne : Nonempty (V₀ᶜ : Set W) := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have hV₀_univ : ∀ w : W, w ∈ V₀ := fun w => by
      by_contra hnot
      exact hemp.false ⟨w, hnot⟩
    have hW₁s_emp : ∀ w, w ∉ W₁s := fun w ⟨hw1, hwV1⟩ => by
      rcases hV₀_univ w with h1 | h2
      · exact hwV1 h1
      · exact Set.disjoint_left.1 hW_disj hw1 (hV₂_sub h2)
    have hW₂s_emp : ∀ w, w ∉ W₂s := fun w ⟨hw2, hwV2⟩ => by
      rcases hV₀_univ w with h1 | h2
      · exact Set.disjoint_left.1 hW_disj (hV₁_sub h1) hw2
      · exact hwV2 h2
    have hM₁s_emp : ∀ m, m ∉ M₁s := fun m hm => by
      rcases exists_neighbor_of_unhindered hunh₁s ⟨m, hm⟩ with ⟨w, _⟩
      exact hW₁s_emp w.1 w.2
    have hM₂s_emp : ∀ m, m ∉ M₂s := fun m hm => by
      rcases exists_neighbor_of_unhindered hunh₂s ⟨m, hm⟩ with ⟨w, _⟩
      exact hW₂s_emp w.1 w.2
    have hU₀_univ : ∀ m : M, m ∈ U₀ := fun m => by
      have hm : m ∈ M₁ ∪ M₂ := by rw [hM_union]; trivial
      rcases hm with hm1 | hm2
      · by_contra hnot
        exact hM₁s_emp m ⟨hm1, fun h => hnot (Or.inl h)⟩
      · by_contra hnot
        exact hM₂s_emp m ⟨hm2, fun h => hnot (Or.inr h)⟩
    have hesp : IsEspousable Γ :=
      ⟨fun m => (f ⟨m, hU₀_univ m⟩).1,
       fun x y hxy => congrArg Subtype.val (hfinj (Subtype.ext hxy)),
       fun m => hfK ⟨m, hU₀_univ m⟩⟩
    exact not_espousable_of_one_impediment ⟨{a}, mk_singleton_eq_one a, hcrit₀⟩ hesp
  -- Trace alternating chains from V₀ᶜ via h.symm and f
  let stepW : W → W := fun z =>
    let u := h.symm z
    if hu : u.1 ∈ U₀ then (f ⟨u.1, hu⟩).1 else z
  let seqW : (V₀ᶜ : Set W) → ℕ → W := fun w n => Nat.rec w.1 (fun _ cur => stepW cur) n
  have hseqW_0 : ∀ w, seqW w 0 = w.1 := fun _ => rfl
  have hseqW_succ : ∀ w n, seqW w (n + 1) = stepW (seqW w n) := fun _ _ => rfl
  have hchain_term : ∀ w : (V₀ᶜ : Set W), ∃ n, (h.symm (seqW w n)).1 ∉ U₀ := by
    intro w
    by_contra hall
    push Not at hall
    have hstep_eq : ∀ n, seqW w (n + 1) = (f ⟨(h.symm (seqW w n)).1, hall n⟩).1 := by
      intro n; simp [hseqW_succ, stepW, hall n]
    have hseq_inj : Function.Injective (seqW w) := by
      intro i j hij
      by_contra hne
      have hmin : ∀ s, ∀ i j, i + j = s → i < j → seqW w i ≠ seqW w j := by
        intro s
        induction s using Nat.strong_induction_on with
        | h s ih =>
          intro i j hs hilt hweq
          cases i with
          | zero =>
            have hjm : j = (j - 1) + 1 := by omega
            have hjmem : seqW w j ∈ V₀ := by
              rw [hjm, hstep_eq (j - 1)]; exact (f _).2
            rw [← hweq, hseqW_0] at hjmem
            exact w.2 hjmem
          | succ i' =>
            have hjm : j = (j - 1) + 1 := by omega
            rw [hstep_eq i', hjm, hstep_eq (j - 1)] at hweq
            have hu_eq : (h.symm (seqW w i')).1 = (h.symm (seqW w (j - 1))).1 :=
              val_eq (hfinj (Subtype.ext hweq))
            have hprev := h.symm.injective (Subtype.ext hu_eq)
            exact ih (i' + (j - 1)) (by omega) i' (j - 1) rfl (by omega) hprev
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hmin (i + j) i j rfl hlt hij
      · exact hmin (j + i) j i rfl hgt hij.symm
    have hseq_K : ∀ n, (deleteLeft Γ {a}).K (h.symm (seqW w n)) (seqW w (n + 1)) := by
      intro n
      change Γ.K (h.symm (seqW w n)).1 (seqW w (n + 1))
      rw [hstep_eq n]
      exact hfK ⟨(h.symm (seqW w n)).1, hall n⟩
    exact no_inf_path_of_critical hcrit₀ h hh (seqW w) hseq_inj hseq_K
  let lenW : (V₀ᶜ : Set W) → ℕ := fun w => Nat.find (hchain_term w)
  have hlenW_end : ∀ w, (h.symm (seqW w (lenW w))).1 ∉ U₀ := fun w => Nat.find_spec (hchain_term w)
  have hlenW_lt : ∀ w i, i < lenW w → (h.symm (seqW w i)).1 ∈ U₀ := fun w i hi => by
    by_contra hnot
    exact Nat.find_min (hchain_term w) hi hnot
  have hseqW_step_lt : ∀ w i (hi : i < lenW w),
      seqW w (i + 1) = (f ⟨(h.symm (seqW w i)).1, hlenW_lt w i hi⟩).1 := by
    intro w i hi; simp [hseqW_succ, stepW, hlenW_lt w i hi]
  -- Disjointness & nodup of chains: seqW w i = seqW w' j → w = w' ∧ i = j
  have hchain_unique : ∀ (w w' : (V₀ᶜ : Set W)) (i j : ℕ),
      i ≤ lenW w → j ≤ lenW w' → seqW w i = seqW w' j → w = w' ∧ i = j := by
    intro w w' i j hi hj heq
    have haux : ∀ s, ∀ i j, i + j = s → i ≤ lenW w → j ≤ lenW w' →
        seqW w i = seqW w' j → w = w' ∧ i = j := by
      intro s
      induction s using Nat.strong_induction_on with
      | h s ih =>
        intro i j hs hi' hj' hweq
        cases i with
        | zero =>
          cases j with
          | zero => exact ⟨Subtype.ext hweq, rfl⟩
          | succ j' =>
            exfalso
            have hjmem : seqW w' (j' + 1) ∈ V₀ := by
              rw [hseqW_step_lt w' j' (by omega)]; exact (f _).2
            rw [← hweq, hseqW_0] at hjmem
            exact w.2 hjmem
        | succ i' =>
          cases j with
          | zero =>
            exfalso
            have himem : seqW w (i' + 1) ∈ V₀ := by
              rw [hseqW_step_lt w i' (by omega)]; exact (f _).2
            rw [hweq, hseqW_0] at himem
            exact w'.2 himem
          | succ j' =>
            rw [hseqW_step_lt w i' (by omega), hseqW_step_lt w' j' (by omega)] at hweq
            have hu_eq : (h.symm (seqW w i')).1 = (h.symm (seqW w' j')).1 :=
              val_eq (hfinj (Subtype.ext hweq))
            have hprev := h.symm.injective (Subtype.ext hu_eq)
            rcases ih (i' + j') (by omega) i' j' rfl (by omega) (by omega) hprev with ⟨hww, hij⟩
            exact ⟨hww, by omega⟩
    exact haux (i + j) i j rfl hi hj heq
  -- Define τ : V₀ᶜ → U₀ᶜ (injective)
  let τ : (V₀ᶜ : Set W) → (U₀ᶜ : Set M) := fun w =>
    ⟨(h.symm (seqW w (lenW w))).1, hlenW_end w⟩
  have hτ_inj : Function.Injective τ := by
    intro w w' hww'
    have hu_eq : h.symm (seqW w (lenW w)) = h.symm (seqW w' (lenW w')) :=
      Subtype.ext (val_eq hww')
    have hw_eq := h.symm.injective hu_eq
    exact (hchain_unique w w' (lenW w) (lenW w') le_rfl le_rfl hw_eq).1
  -- Define directed graph E on V₀ᶜ
  let E : (V₀ᶜ : Set W) → (V₀ᶜ : Set W) → Prop := fun w w' =>
    ((τ w).1 ∈ M₁ ∧ w'.1 ∈ W₁ ∧ Γ.K (τ w).1 w'.1) ∨
    ((τ w).1 ∈ M₂ ∧ w'.1 ∈ W₂ ∧ Γ.K (τ w).1 w'.1)
  have hE_K : ∀ w w', E w w' → Γ.K (τ w).1 w'.1 := by
    rintro w w' (⟨_, _, hK⟩ | ⟨_, _, hK⟩) <;> exact hK
  -- Helper: any critical subset/impediment of B(E) splits into M₁s and M₂s pieces
  have hB_split : ∀ (X Y : Set (V₀ᶜ : Set W)),
      Y ⊆ X →
      IsCritical (induce (BipartiteGraph.mk E) Y (nbhd (BipartiteGraph.mk E) X)) →
      let Y₁ : Set M₁s := {m | ∃ w ∈ Y, (τ w).1 = m.1}
      let X₁ : Set M₁s := {m | ∃ w ∈ X, (τ w).1 = m.1}
      let Y₂ : Set M₂s := {m | ∃ w ∈ Y, (τ w).1 = m.1}
      let X₂ : Set M₂s := {m | ∃ w ∈ X, (τ w).1 = m.1}
      IsCritical (induce (induce Γ M₁s W₁s) Y₁ (nbhd (induce Γ M₁s W₁s) X₁)) ∧
      IsCritical (induce (induce Γ M₂s W₂s) Y₂ (nbhd (induce Γ M₂s W₂s) X₂)) := by
    intro X Y hYX hcrit
    let A₁ : Set (V₀ᶜ : Set W) := {w ∈ Y | (τ w).1 ∈ M₁}
    let A₂ : Set (V₀ᶜ : Set W) := {w ∈ Y | (τ w).1 ∈ M₂}
    let B₁ : Set (V₀ᶜ : Set W) := {w ∈ nbhd (BipartiteGraph.mk E) X | w.1 ∈ W₁}
    let B₂ : Set (V₀ᶜ : Set W) := {w ∈ nbhd (BipartiteGraph.mk E) X | w.1 ∈ W₂}
    have hA_union : A₁ ∪ A₂ = Y := by
      ext w
      simp only [A₁, A₂, Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hw
        have hM : (τ w).1 ∈ M₁ ∪ M₂ := by rw [hM_union]; trivial
        rcases hM with h1 | h2
        · exact Or.inl ⟨hw, h1⟩
        · exact Or.inr ⟨hw, h2⟩
    have hB_union : B₁ ∪ B₂ = nbhd (BipartiteGraph.mk E) X := by
      ext w
      simp only [B₁, B₂, Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hw
        have hW : w.1 ∈ W₁ ∪ W₂ := by rw [hW_union]; trivial
        rcases hW with h1 | h2
        · exact Or.inl ⟨hw, h1⟩
        · exact Or.inr ⟨hw, h2⟩
    have hA_disj : Disjoint A₁ A₂ := by
      rw [Set.disjoint_left]
      intro w ⟨_, h1⟩ ⟨_, h2⟩
      exact Set.disjoint_left.1 hM_disj h1 h2
    have hB_disj : Disjoint B₁ B₂ := by
      rw [Set.disjoint_left]
      intro w ⟨_, h1⟩ ⟨_, h2⟩
      exact Set.disjoint_left.1 hW_disj h1 h2
    have hno12 : ∀ m ∈ A₁, ∀ w ∈ B₂, ¬ E m w := by
      rintro m ⟨_, hm1⟩ w ⟨_, hw2⟩ (⟨_, hw1, _⟩ | ⟨hm2, _, _⟩)
      · exact Set.disjoint_left.1 hW_disj hw1 hw2
      · exact Set.disjoint_left.1 hM_disj hm1 hm2
    have hno21 : ∀ m ∈ A₂, ∀ w ∈ B₁, ¬ E m w := by
      rintro m ⟨_, hm2⟩ w ⟨_, hw1⟩ (⟨hm1, _, _⟩ | ⟨_, hw2, _⟩)
      · exact Set.disjoint_left.1 hM_disj hm1 hm2
      · exact Set.disjoint_left.1 hW_disj hw1 hw2
    have hcrit_u : IsCritical (induce (BipartiteGraph.mk E) (A₁ ∪ A₂) (B₁ ∪ B₂)) := by
      rwa [hA_union, hB_union]
    have hcrit1 : IsCritical (induce (BipartiteGraph.mk E) A₁ B₁) :=
      isCritical_of_disjoint_split hA_disj hB_disj hno12 hno21 hcrit_u
    have hcrit_u' : IsCritical (induce (BipartiteGraph.mk E) (A₂ ∪ A₁) (B₂ ∪ B₁)) := by
      rwa [Set.union_comm A₂ A₁, Set.union_comm B₂ B₁]
    have hcrit2 : IsCritical (induce (BipartiteGraph.mk E) A₂ B₂) :=
      isCritical_of_disjoint_split hA_disj.symm hB_disj.symm hno21 hno12 hcrit_u'
    -- Equivalence between (A₁, B₁) and (Y₁, nbhd X₁), and similarly for 2
    constructor
    · let Y₁ : Set M₁s := {m | ∃ w ∈ Y, (τ w).1 = m.1}
      let X₁ : Set M₁s := {m | ∃ w ∈ X, (τ w).1 = m.1}
      have hA1_mem : ∀ w : A₁, (τ w.1).1 ∈ M₁s := fun w =>
        ⟨w.2.2, fun h => (τ w.1).2 (Or.inl h)⟩
      let eM1 : A₁ ≃ Y₁ :=
        { toFun := fun w => ⟨⟨(τ w.1).1, hA1_mem w⟩, ⟨w.1, w.2.1, rfl⟩⟩
          invFun := fun m =>
            let w := Classical.choose m.2
            have hw := Classical.choose_spec m.2
            ⟨w, hw.1, hw.2.symm ▸ m.1.2.1⟩
          left_inv := fun w => by
            ext
            have hspec := Classical.choose_spec (show ∃ u ∈ Y, (τ u).1 = (τ w.1).1 from ⟨w.1, w.2.1, rfl⟩)
            exact congrArg Subtype.val (hτ_inj (Subtype.ext hspec.2))
          right_inv := fun m => by
            ext
            exact (Classical.choose_spec m.2).2 }
      have hB1_eq : ∀ w : (V₀ᶜ : Set W), w ∈ B₁ ↔
          ∃ hw : w.1 ∈ W₁s, ⟨w.1, hw⟩ ∈ nbhd (induce Γ M₁s W₁s) X₁ := by
        intro w
        constructor
        · rintro ⟨⟨u, huX, hEu⟩, hw1⟩
          have hw1s : w.1 ∈ W₁s := ⟨hw1, fun h => w.2 (Or.inl h)⟩
          rcases hEu with ⟨hu1, _, hK⟩ | ⟨_, hw2, _⟩
          · have hu1s : (τ u).1 ∈ M₁s := ⟨hu1, fun h => (τ u).2 (Or.inl h)⟩
            exact ⟨hw1s, ⟨⟨(τ u).1, hu1s⟩, ⟨u, huX, rfl⟩, hK⟩⟩
          · exact False.elim (Set.disjoint_left.1 hW_disj hw1 hw2)
        · rintro ⟨hw1s, ⟨m, ⟨u, huX, huτ⟩, hK⟩⟩
          refine ⟨⟨u, huX, Or.inl ⟨huτ.symm ▸ m.2.1, hw1s.1, huτ.symm ▸ hK⟩⟩, hw1s.1⟩
      let eW1 : B₁ ≃ nbhd (induce Γ M₁s W₁s) X₁ :=
        { toFun := fun w => ⟨⟨w.1.1, (hB1_eq w.1).1 w.2 |>.1⟩, (hB1_eq w.1).1 w.2 |>.2⟩
          invFun := fun w => ⟨⟨w.1.1, fun h => by
              rcases h with h1 | h2
              · exact w.1.2.2 h1
              · exact Set.disjoint_left.1 hW_disj w.1.2.1 (hV₂_sub h2)⟩,
            (hB1_eq _).2 ⟨w.1.2, w.2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact isCritical_of_equiv eM1 eW1 (fun m w => by
        change E m.1 w.1 ↔ Γ.K (τ m.1).1 w.1.1
        constructor
        · exact hE_K m.1 w.1
        · intro hK; exact Or.inl ⟨m.2.2, w.2.2, hK⟩) hcrit1
    · let Y₂ : Set M₂s := {m | ∃ w ∈ Y, (τ w).1 = m.1}
      let X₂ : Set M₂s := {m | ∃ w ∈ X, (τ w).1 = m.1}
      have hA2_mem : ∀ w : A₂, (τ w.1).1 ∈ M₂s := fun w =>
        ⟨w.2.2, fun h => (τ w.1).2 (Or.inr h)⟩
      let eM2 : A₂ ≃ Y₂ :=
        { toFun := fun w => ⟨⟨(τ w.1).1, hA2_mem w⟩, ⟨w.1, w.2.1, rfl⟩⟩
          invFun := fun m =>
            let w := Classical.choose m.2
            have hw := Classical.choose_spec m.2
            ⟨w, hw.1, hw.2.symm ▸ m.1.2.1⟩
          left_inv := fun w => by
            ext
            have hspec := Classical.choose_spec (show ∃ u ∈ Y, (τ u).1 = (τ w.1).1 from ⟨w.1, w.2.1, rfl⟩)
            exact congrArg Subtype.val (hτ_inj (Subtype.ext hspec.2))
          right_inv := fun m => by
            ext
            exact (Classical.choose_spec m.2).2 }
      have hB2_eq : ∀ w : (V₀ᶜ : Set W), w ∈ B₂ ↔
          ∃ hw : w.1 ∈ W₂s, ⟨w.1, hw⟩ ∈ nbhd (induce Γ M₂s W₂s) X₂ := by
        intro w
        constructor
        · rintro ⟨⟨u, huX, hEu⟩, hw2⟩
          have hw2s : w.1 ∈ W₂s := ⟨hw2, fun h => w.2 (Or.inr h)⟩
          rcases hEu with ⟨_, hw1, _⟩ | ⟨hu2, _, hK⟩
          · exact False.elim (Set.disjoint_left.1 hW_disj hw1 hw2)
          · have hu2s : (τ u).1 ∈ M₂s := ⟨hu2, fun h => (τ u).2 (Or.inr h)⟩
            exact ⟨hw2s, ⟨⟨(τ u).1, hu2s⟩, ⟨u, huX, rfl⟩, hK⟩⟩
        · rintro ⟨hw2s, ⟨m, ⟨u, huX, huτ⟩, hK⟩⟩
          refine ⟨⟨u, huX, Or.inr ⟨huτ.symm ▸ m.2.1, hw2s.1, huτ.symm ▸ hK⟩⟩, hw2s.1⟩
      let eW2 : B₂ ≃ nbhd (induce Γ M₂s W₂s) X₂ :=
        { toFun := fun w => ⟨⟨w.1.1, (hB2_eq w.1).1 w.2 |>.1⟩, (hB2_eq w.1).1 w.2 |>.2⟩
          invFun := fun w => ⟨⟨w.1.1, fun h => by
              rcases h with h1 | h2
              · exact Set.disjoint_left.1 hW_disj (hV₁_sub h1) w.1.2.1
              · exact w.1.2.2 h2⟩,
            (hB2_eq _).2 ⟨w.1.2, w.2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact isCritical_of_equiv eM2 eW2 (fun m w => by
        change E m.1 w.1 ↔ Γ.K (τ m.1).1 w.1.1
        constructor
        · exact hE_K m.1 w.1
        · intro hK; exact Or.inr ⟨m.2.2, w.2.2, hK⟩) hcrit2
  -- Show B(E) is unhindered
  have hB_unh : Unhindered (BipartiteGraph.mk E) := by
    intro himpE
    rcases containsOneImpediment_elim himpE with ⟨X, x, hxX, hXcrit⟩
    have hsplit := hB_split X (X \ {x}) Set.sdiff_subset hXcrit
    have hxM : (τ x).1 ∈ M₁ ∪ M₂ := by rw [hM_union]; trivial
    rcases hxM with hx1 | hx2
    · have hx1s : (τ x).1 ∈ M₁s := ⟨hx1, fun h => (τ x).2 (Or.inl h)⟩
      let X₁ : Set M₁s := {m | ∃ w ∈ X, (τ w).1 = m.1}
      have hY1_eq : {m : M₁s | ∃ w ∈ X \ {x}, (τ w).1 = m.1} = X₁ \ {⟨(τ x).1, hx1s⟩} := by
        ext m
        simp only [X₁, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨w, ⟨hwX, hwx⟩, hwm⟩
          exact ⟨⟨w, hwX, hwm⟩, fun h => hwx (hτ_inj (Subtype.ext (hwm.trans (congrArg Subtype.val h))))⟩
        · rintro ⟨⟨w, hwX, hwm⟩, hne⟩
          exact ⟨w, ⟨hwX, fun h => hne (Subtype.ext (by rw [← hwm, h]))⟩, hwm⟩
      apply hunh₁s
      apply containsOneImpediment_of_induce (X := X₁) (x := ⟨(τ x).1, hx1s⟩) ⟨x, hxX, rfl⟩
      rw [← hY1_eq]
      exact hsplit.1
    · have hx2s : (τ x).1 ∈ M₂s := ⟨hx2, fun h => (τ x).2 (Or.inr h)⟩
      let X₂ : Set M₂s := {m | ∃ w ∈ X, (τ w).1 = m.1}
      have hY2_eq : {m : M₂s | ∃ w ∈ X \ {x}, (τ w).1 = m.1} = X₂ \ {⟨(τ x).1, hx2s⟩} := by
        ext m
        simp only [X₂, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨w, ⟨hwX, hwx⟩, hwm⟩
          exact ⟨⟨w, hwX, hwm⟩, fun h => hwx (hτ_inj (Subtype.ext (hwm.trans (congrArg Subtype.val h))))⟩
        · rintro ⟨⟨w, hwX, hwm⟩, hne⟩
          exact ⟨w, ⟨hwX, fun h => hne (Subtype.ext (by rw [← hwm, h]))⟩, hwm⟩
      apply hunh₂s
      apply containsOneImpediment_of_induce (X := X₂) (x := ⟨(τ x).1, hx2s⟩) ⟨x, hxX, rfl⟩
      rw [← hY2_eq]
      exact hsplit.2
  -- Show B(E) has no nonempty critical subset
  have hB_nocrit : NoNonemptyCritical (BipartiteGraph.mk E) := by
    intro C ⟨x, hxC⟩ hCcrit
    have hsplit := hB_split C C Set.Subset.rfl hCcrit
    have hxM : (τ x).1 ∈ M₁ ∪ M₂ := by rw [hM_union]; trivial
    rcases hxM with hx1 | hx2
    · have hx1s : (τ x).1 ∈ M₁s := ⟨hx1, fun h => (τ x).2 (Or.inl h)⟩
      exact hnocrit₁s {m : M₁s | ∃ w ∈ C, (τ w).1 = m.1} ⟨⟨(τ x).1, hx1s⟩, ⟨x, hxC, rfl⟩⟩ hsplit.1
    · have hx2s : (τ x).1 ∈ M₂s := ⟨hx2, fun h => (τ x).2 (Or.inr h)⟩
      exact hnocrit₂s {m : M₂s | ∃ w ∈ C, (τ w).1 = m.1} ⟨⟨(τ x).1, hx2s⟩, ⟨x, hxC, rfl⟩⟩ hsplit.2
  -- Apply Step 4 to get an infinite simple directed path in (V₀ᶜ, E)
  rcases exists_inf_path_of_unhindered_no_crit E hWstar_ne hB_unh hB_nocrit with ⟨v, hvinj, hvE⟩
  -- Flatten the chains seqW (v n) (0 .. lenW (v n)) into an infinite path in W
  let off : ℕ → ℕ := fun n => Nat.rec 0 (fun m cur => cur + (lenW (v m) + 1)) n
  have hoff_0 : off 0 = 0 := rfl
  have hoff_succ : ∀ n, off (n + 1) = off n + (lenW (v n) + 1) := fun _ => rfl
  have hoff_strictMono : StrictMono off :=
    strictMono_nat_of_lt_succ fun n => by rw [hoff_succ]; omega
  have hoff_ge : ∀ n, n ≤ off n := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih => rw [hoff_succ]; omega
  have hdecomp : ∀ k : ℕ, ∃ n : ℕ, off n ≤ k ∧ k < off (n + 1) := by
    intro k
    have hex : ∃ m, k < off m := ⟨k + 1, lt_of_lt_of_le (Nat.lt_succ_self k) (hoff_ge (k + 1))⟩
    let m := @Nat.find (fun m => k < off m) (Classical.decPred _) hex
    have hm_gt : k < off m := @Nat.find_spec (fun m => k < off m) (Classical.decPred _) hex
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0, hoff_0] at hm_gt
      omega
    refine ⟨m - 1, ?_, by rwa [show m - 1 + 1 = m by omega]⟩
    have hnot : ¬ (k < off (m - 1)) := @Nat.find_min (fun m => k < off m) (Classical.decPred _) hex (m - 1) (by omega)
    omega
  have hdecomp_uniq : ∀ k n₁ n₂, off n₁ ≤ k → k < off (n₁ + 1) →
      off n₂ ≤ k → k < off (n₂ + 1) → n₁ = n₂ := by
    intro k n₁ n₂ h1l h1u h2l h2u
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : off (n₁ + 1) ≤ off n₂ := hoff_strictMono.monotone (Nat.succ_le_of_lt hlt)
      omega
    · have : off (n₂ + 1) ≤ off n₁ := hoff_strictMono.monotone (Nat.succ_le_of_lt hgt)
      omega
  let block : ℕ → ℕ := fun k => Classical.choose (hdecomp k)
  have hblock_lo : ∀ k, off (block k) ≤ k := fun k => (Classical.choose_spec (hdecomp k)).1
  have hblock_hi : ∀ k, k < off (block k + 1) := fun k => (Classical.choose_spec (hdecomp k)).2
  have hblock_idx : ∀ k, k - off (block k) ≤ lenW (v (block k)) := fun k => by
    have := hblock_hi k
    rw [hoff_succ] at this
    omega
  let Wpath : ℕ → W := fun k => seqW (v (block k)) (k - off (block k))
  have hWpath_inj : Function.Injective Wpath := by
    intro k₁ k₂ hk
    rcases hchain_unique (v (block k₁)) (v (block k₂))
      (k₁ - off (block k₁)) (k₂ - off (block k₂))
      (hblock_idx k₁) (hblock_idx k₂) hk with ⟨hvv, hidx⟩
    have hbn : block k₁ = block k₂ := hvinj hvv
    have h1 := hblock_lo k₁
    have h2 := hblock_lo k₂
    rw [hbn] at h1 hidx
    omega
  have hWpath_K : ∀ k, (deleteLeft Γ {a}).K (h.symm (Wpath k)) (Wpath (k + 1)) := by
    intro k
    let n := block k
    let i := k - off n
    have hi_le : i ≤ lenW (v n) := hblock_idx k
    have hlo : off n ≤ k := hblock_lo k
    change Γ.K (h.symm (seqW (v n) i)).1 (Wpath (k + 1))
    by_cases hilt : i < lenW (v n)
    · have hbn1 : block (k + 1) = n := by
        apply hdecomp_uniq (k + 1) (block (k + 1)) n (hblock_lo (k + 1)) (hblock_hi (k + 1))
        · omega
        · rw [hoff_succ]; omega
      have hidx1 : k + 1 - off (block (k + 1)) = i + 1 := by rw [hbn1]; omega
      have hw1 : Wpath (k + 1) = seqW (v n) (i + 1) := by
        dsimp only [Wpath]; rw [hidx1, hbn1]
      rw [hw1, hseqW_step_lt (v n) i hilt]
      exact hfK ⟨(h.symm (seqW (v n) i)).1, hlenW_lt (v n) i hilt⟩
    · have hieq : i = lenW (v n) := by omega
      have hk1 : k + 1 = off (n + 1) := by rw [hoff_succ]; omega
      have hbn1 : block (k + 1) = n + 1 := by
        apply hdecomp_uniq (k + 1) (block (k + 1)) (n + 1) (hblock_lo (k + 1)) (hblock_hi (k + 1))
        · rw [hk1]
        · rw [hk1, hoff_succ (n + 1)]; omega
      have hidx1 : k + 1 - off (block (k + 1)) = 0 := by rw [hbn1, hk1, Nat.sub_self]
      have hw1 : Wpath (k + 1) = (v (n + 1)).1 := by
        dsimp only [Wpath]; rw [hidx1, hbn1, hseqW_0]
      rw [hw1, hieq]
      exact hE_K (v n) (v (n + 1)) (hvE n)
  exact no_inf_path_of_critical hcrit₀ h hh Wpath hWpath_inj hWpath_K
