import OMAStatements.S_mo_243176
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Finite.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

open OMA.S_mo_243176

namespace OMA.P_mo_243176

section Counterexample

/-- An uncountable base set in `Type 0` (via Cantor diagonalization). -/
private abbrev U : Type := ℕ → Bool

private lemma not_injective_U_nat (H : U → ℕ) : ¬ Function.Injective H := by
  intro hH
  classical
  let diag : U := fun n => if h : ∃ u : U, H u = n then !(h.choose n) else false
  have hex : ∃ u : U, H u = H diag := ⟨diag, rfl⟩
  have hch : hex.choose = diag := hH hex.choose_spec
  have heq : diag (H diag) = !(diag (H diag)) := by
    show (if h : ∃ u : U, H u = H diag then !(h.choose (H diag)) else false) = !(diag (H diag))
    rw [dif_pos hex, hch]
  cases h : diag (H diag) <;> simp [h] at heq

/-- The directed poset of countable subsets of `U`, ordered by inclusion. -/
private abbrev Idx : Type := {s : Set U // s.Countable}

private instance : Nonempty Idx := ⟨⟨∅, Set.countable_empty⟩⟩

private instance : IsDirected Idx (· ≤ ·) where
  directed α β :=
    ⟨⟨α.1 ∪ β.1, α.2.union β.2⟩, Set.subset_union_left, Set.subset_union_right⟩

/-- For each countable `α ⊆ U`, `F α` is the set of injections `α → ℕ` with infinite complement. -/
private def F (α : Idx) : Type :=
  {f : α.1 → ℕ // Function.Injective f ∧ (Set.range f)ᶜ.Infinite}

private lemma F_nonempty (α : Idx) : Nonempty (F α) := by
  have : Countable α.1 := α.2.to_subtype
  obtain ⟨e, he⟩ := Countable.exists_injective_nat α.1
  refine ⟨⟨fun x => 2 * e x, fun x y h => by dsimp only at h; exact he (by omega), ?_⟩⟩
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => 2 * k + 1)
    (fun a b h => by dsimp only at h; omega) (fun k hk => ?_)
  obtain ⟨x, hx⟩ := hk
  dsimp only at hx
  omega

/-- Restriction map `F β → F α` for `α ≤ β`. -/
private def res {α β : Idx} (h : α ≤ β) (f : F β) : F α :=
  ⟨fun x => f.1 ⟨x.1, h x.2⟩,
   fun x y hxy => by
     have h' := f.2.1 hxy
     exact Subtype.ext (congrArg (Subtype.val : β.1 → U) h'),
   f.2.2.mono (fun n (hn : n ∉ Set.range f.1) ⟨x, hx⟩ => hn ⟨⟨x.1, h x.2⟩, hx⟩)⟩

private lemma res_trans {α β γ : Idx} (h₁ : α ≤ β) (h₂ : β ≤ γ) (f : F γ) :
    res (h₁.trans h₂) f = res h₁ (res h₂ f) := rfl

private lemma res_surjective {α β : Idx} (h : α ≤ β) : Function.Surjective (res h) := by
  classical
  intro f
  have : Infinite ↥((Set.range f.1)ᶜ) := f.2.2.to_subtype
  let e : ℕ ↪ ↥((Set.range f.1)ᶜ) := Infinite.natEmbedding _
  have : Countable {x : U // x ∈ β.1 ∧ x ∉ α.1} :=
    (β.2.mono (fun _ hx => hx.1)).to_subtype
  obtain ⟨j, hj⟩ := Countable.exists_injective_nat {x : U // x ∈ β.1 ∧ x ∉ α.1}
  let g : β.1 → ℕ := fun x =>
    if hx : x.1 ∈ α.1 then f.1 ⟨x.1, hx⟩ else (e (2 * j ⟨x.1, x.2, hx⟩)).1
  have hg_inj : Function.Injective g := by
    intro x y hxy
    simp only [g] at hxy
    split_ifs at hxy with hx hy hy
    · have h' := f.2.1 hxy
      exact Subtype.ext (congrArg (Subtype.val : α.1 → U) h')
    · exact False.elim ((e _).2 ⟨⟨x.1, hx⟩, hxy⟩)
    · exact False.elim ((e _).2 ⟨⟨y.1, hy⟩, hxy.symm⟩)
    · have heq := e.injective (Subtype.ext hxy)
      have hj_eq : j ⟨x.1, x.2, hx⟩ = j ⟨y.1, y.2, hy⟩ := by omega
      exact Subtype.ext (congrArg (Subtype.val : {x : U // x ∈ β.1 ∧ x ∉ α.1} → U) (hj hj_eq))
  have hg_inf : (Set.range g)ᶜ.Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => (e (2 * k + 1)).1)
      (fun a b hab => by
        dsimp only at hab
        have := e.injective (Subtype.ext hab)
        omega)
      (fun k hk => ?_)
    obtain ⟨x, hx⟩ := hk
    simp only [g] at hx
    split_ifs at hx with hxa
    · exact (e (2 * k + 1)).2 ⟨⟨x.1, hxa⟩, hx⟩
    · have := e.injective (Subtype.ext hx)
      omega
  refine ⟨⟨g, hg_inj, hg_inf⟩, ?_⟩
  apply Subtype.ext
  funext x
  simp [res, g]

/-- `B α = F α →₀ ℚ`. -/
private abbrev B (α : Idx) : Type := F α →₀ ℚ

/-- Augmentation map `B α →ₗ[ℚ] ℚ` summing coefficients. -/
private noncomputable def aug (α : Idx) : B α →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ (fun _ : F α => (1 : ℚ))

private lemma aug_single (α : Idx) (f : F α) (c : ℚ) :
    aug α (Finsupp.single f c) = c := by
  simp [aug]

private lemma aug_mapDomain {α β : Idx} (g : F β → F α) (b : B β) :
    aug α (Finsupp.mapDomain g b) = aug β b := by
  simp only [aug, Finsupp.linearCombination_apply]
  exact Finsupp.sum_mapDomain_index (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)

/-- `A α = ker(aug α)`. -/
private abbrev A (α : Idx) : Type := LinearMap.ker (aug α)

private noncomputable def mapB {α β : Idx} (h : α ≤ β) : B β →ₗ[ℚ] B α :=
  Finsupp.lmapDomain ℚ ℚ (res h)

private lemma aug_mapB {α β : Idx} (h : α ≤ β) (b : B β) :
    aug α (mapB h b) = aug β b :=
  aug_mapDomain (res h) b

private noncomputable def mapA {α β : Idx} (h : α ≤ β) : A β →ₗ[ℚ] A α :=
  (mapB h).restrict (p := LinearMap.ker (aug β)) (q := LinearMap.ker (aug α)) (fun b hb => by
    change aug α (mapB h b) = 0
    rw [aug_mapB, hb])

/-- The cochain complex `C α`: `A α → B α → ℚ → 0 → ...` -/
private def C_obj (α : Idx) : ℕ → Type
  | 0 => A α
  | 1 => B α
  | 2 => ℚ
  | _ + 3 => PUnit

private noncomputable instance C_addCommGroup (α : Idx) : ∀ n, AddCommGroup (C_obj α n)
  | 0 => inferInstanceAs (AddCommGroup (A α))
  | 1 => inferInstanceAs (AddCommGroup (B α))
  | 2 => inferInstanceAs (AddCommGroup ℚ)
  | _ + 3 => inferInstanceAs (AddCommGroup PUnit)

private noncomputable instance C_module (α : Idx) : ∀ n, Module ℚ (C_obj α n)
  | 0 => inferInstanceAs (Module ℚ (A α))
  | 1 => inferInstanceAs (Module ℚ (B α))
  | 2 => inferInstanceAs (Module ℚ ℚ)
  | _ + 3 => inferInstanceAs (Module ℚ PUnit)

private noncomputable def C_d (α : Idx) : ∀ n, C_obj α n →ₗ[ℚ] C_obj α (n + 1)
  | 0 => (LinearMap.ker (aug α)).subtype
  | 1 => aug α
  | 2 => 0
  | _ + 3 => 0

private noncomputable def C (α : Idx) : CochainComplex ℚ where
  obj := C_obj α
  addCommGroup := C_addCommGroup α
  module := C_module α
  d := C_d α
  d_comp_d n x := by
    match n with
    | 0 => exact x.2
    | 1 => rfl
    | 2 => rfl
    | _ + 3 => rfl

private noncomputable def transMap {α β : Idx} (h : α ≤ β) : CochainMap (C β) (C α) where
  f n :=
    match n with
    | 0 => mapA h
    | 1 => mapB h
    | 2 => LinearMap.id
    | _ + 3 => LinearMap.id
  comm n x := by
    match n with
    | 0 => rfl
    | 1 => exact aug_mapB h x
    | 2 => rfl
    | _ + 3 => rfl

private noncomputable def sys : InverseSystem ℚ Idx where
  obj := C
  map := transMap
  map_refl α n x := by
    match n with
    | 0 =>
      apply Subtype.ext
      change Finsupp.mapDomain (res (le_refl α)) x.1 = x.1
      exact Finsupp.mapDomain_id
    | 1 =>
      let x' : B α := x
      change Finsupp.mapDomain (res (le_refl α)) x' = x'
      exact Finsupp.mapDomain_id
    | 2 => rfl
    | _ + 3 => rfl
  map_trans h₁ h₂ n x := by
    match n with
    | 0 =>
      apply Subtype.ext
      change Finsupp.mapDomain (res (h₁.trans h₂)) x.1 =
        Finsupp.mapDomain (res h₁) (Finsupp.mapDomain (res h₂) x.1)
      exact Finsupp.mapDomain_comp (f := res h₂) (g := res h₁) (v := x.1)
    | 1 =>
      let x' : B _ := x
      change Finsupp.mapDomain (res (h₁.trans h₂)) x' =
        Finsupp.mapDomain (res h₁) (Finsupp.mapDomain (res h₂) x')
      exact Finsupp.mapDomain_comp (f := res h₂) (g := res h₁) (v := x')
    | 2 => rfl
    | _ + 3 => rfl

/-- Projectivity of every module in `C α`. -/
private lemma projective_of_retract {P Q : Type} [AddCommGroup P] [Module ℚ P]
    [AddCommGroup Q] [Module ℚ Q] [Module.Projective ℚ Q]
    (i : P →ₗ[ℚ] Q) (r : Q →ₗ[ℚ] P) (hri : r.comp i = LinearMap.id) :
    Module.Projective ℚ P := by
  refine Module.Projective.of_lifting_property'' fun f hf => ?_
  obtain ⟨h, hh⟩ := Module.projective_lifting_property f r hf
  refine ⟨h.comp i, ?_⟩
  rw [← LinearMap.comp_assoc, hh, hri]

private lemma sys_projective (α : Idx) (n : ℕ) : Module.Projective ℚ ((sys.obj α).obj n) := by
  match n with
  | 0 =>
    obtain ⟨f₀⟩ := F_nonempty α
    let i : A α →ₗ[ℚ] B α := (LinearMap.ker (aug α)).subtype
    let r : B α →ₗ[ℚ] A α :=
      { toFun := fun b => ⟨b - Finsupp.single f₀ (aug α b), by
          change aug α (b - Finsupp.single f₀ (aug α b)) = 0
          rw [map_sub, aug_single, sub_self]⟩
        map_add' := fun x y => by
          apply Subtype.ext
          change (x + y) - Finsupp.single f₀ (aug α (x + y)) =
            (x - Finsupp.single f₀ (aug α x)) + (y - Finsupp.single f₀ (aug α y))
          rw [map_add, Finsupp.single_add]
          abel
        map_smul' := fun c x => by
          apply Subtype.ext
          change c • x - Finsupp.single f₀ (aug α (c • x)) =
            c • (x - Finsupp.single f₀ (aug α x))
          rw [map_smul, smul_eq_mul, smul_sub, Finsupp.smul_single, smul_eq_mul] }
    have hri : r.comp i = LinearMap.id := by
      apply LinearMap.ext
      intro ⟨b, hb⟩
      apply Subtype.ext
      change b - Finsupp.single f₀ (aug α b) = b
      have hb0 : aug α b = 0 := hb
      rw [hb0, Finsupp.single_zero, sub_zero]
    exact projective_of_retract i r hri
  | 1 => exact inferInstanceAs (Module.Projective ℚ (F α →₀ ℚ))
  | 2 => exact inferInstanceAs (Module.Projective ℚ ℚ)
  | _ + 3 =>
    refine Module.Projective.of_lifting_property'' fun _ _ => ⟨0, ?_⟩
    ext x
    cases x
    rfl

/-- Surjectivity of every transition map in every degree. -/
private lemma sys_surjective {α β : Idx} (h : α ≤ β) (n : ℕ) :
    Function.Surjective ((sys.map h).f n) := by
  have hres := res_surjective h
  let sec : F α → F β := fun f => (hres f).choose
  have hsec : ∀ f, res h (sec f) = f := fun f => (hres f).choose_spec
  match n with
  | 0 =>
    intro a
    refine ⟨⟨Finsupp.mapDomain sec a.1, ?_⟩, ?_⟩
    · change aug β (Finsupp.mapDomain sec a.1) = 0
      rw [aug_mapDomain]
      exact a.2
    · apply Subtype.ext
      change Finsupp.mapDomain (res h) (Finsupp.mapDomain sec a.1) = a.1
      rw [← Finsupp.mapDomain_comp]
      have hcomp : res h ∘ sec = id := funext hsec
      rw [hcomp, Finsupp.mapDomain_id]
  | 1 =>
    intro b
    let b' : B α := b
    refine ⟨Finsupp.mapDomain sec b', ?_⟩
    change Finsupp.mapDomain (res h) (Finsupp.mapDomain sec b') = b'
    rw [← Finsupp.mapDomain_comp]
    have hcomp : res h ∘ sec = id := funext hsec
    rw [hcomp, Finsupp.mapDomain_id]
  | 2 => exact Function.surjective_id
  | _ + 3 => exact Function.surjective_id

/-- Contracting homotopy witnessing `0 - id = d ∘ s + s ∘ d` on `C α`. -/
private noncomputable def negContract0 (α : Idx) : B α →ₗ[ℚ] A α :=
  let f₀ := (F_nonempty α).some
  { toFun := fun b => ⟨Finsupp.single f₀ (aug α b) - b, by
      change aug α (Finsupp.single f₀ (aug α b) - b) = 0
      rw [map_sub, aug_single, sub_self]⟩
    map_add' := fun x y => by
      apply Subtype.ext
      change Finsupp.single f₀ (aug α (x + y)) - (x + y) =
        (Finsupp.single f₀ (aug α x) - x) + (Finsupp.single f₀ (aug α y) - y)
      rw [map_add, Finsupp.single_add]
      abel
    map_smul' := fun c x => by
      apply Subtype.ext
      change Finsupp.single f₀ (aug α (c • x)) - c • x =
        c • (Finsupp.single f₀ (aug α x) - x)
      rw [map_smul, smul_eq_mul, smul_sub, Finsupp.smul_single, smul_eq_mul] }

private noncomputable def negContract1 (α : Idx) : ℚ →ₗ[ℚ] B α :=
  let f₀ := (F_nonempty α).some
  { toFun := fun c => -Finsupp.single f₀ c
    map_add' := fun x y => by
      rw [Finsupp.single_add]
      abel
    map_smul' := fun r x => by
      rw [RingHom.id_apply, smul_neg, Finsupp.smul_single] }

private noncomputable def negContractHomotopy (α : Idx) :
    ∀ n, (C α).obj (n + 1) →ₗ[ℚ] (C α).obj n
  | 0 => negContract0 α
  | 1 => negContract1 α
  | _ + 2 => 0

private lemma sys_homotopyEquiv {α β : Idx} (h : α ≤ β) :
    IsChainHomotopyEquiv (sys.map h) := by
  let zeroMap : CochainMap (C α) (C β) :=
    { f := fun _ => 0
      comm := fun _ _ => by simp }
  refine ⟨zeroMap, negContractHomotopy β, negContractHomotopy α, ?_, ?_, ?_, ?_⟩
  · intro x
    apply Subtype.ext
    change (0 : B β) - x.1 = Finsupp.single (F_nonempty β).some (aug β x.1) - x.1
    have hx : aug β x.1 = 0 := x.2
    rw [hx, Finsupp.single_zero]
  · intro n x
    match n with
    | 0 =>
      let x' : B β := x
      change (0 : B β) - x' = (Finsupp.single (F_nonempty β).some (aug β x') - x') +
        (-Finsupp.single (F_nonempty β).some (aug β x'))
      abel
    | 1 =>
      let x' : ℚ := x
      change (0 : ℚ) - x' = aug β (-Finsupp.single (F_nonempty β).some x') + 0
      rw [map_neg, aug_single, zero_sub, add_zero]
    | _ + 2 =>
      cases x
      rfl
  · intro y
    apply Subtype.ext
    change (0 : B α) - y.1 = Finsupp.single (F_nonempty α).some (aug α y.1) - y.1
    have hy : aug α y.1 = 0 := y.2
    rw [hy, Finsupp.single_zero]
  · intro n y
    match n with
    | 0 =>
      let y' : B α := y
      change (0 : B α) - y' = (Finsupp.single (F_nonempty α).some (aug α y') - y') +
        (-Finsupp.single (F_nonempty α).some (aug α y'))
      abel
    | 1 =>
      let y' : ℚ := y
      change (0 : ℚ) - y' = aug α (-Finsupp.single (F_nonempty α).some y') + 0
      rw [map_neg, aug_single, zero_sub, add_zero]
    | _ + 2 =>
      cases y
      rfl

/-- The key lemma: the inverse limit in degree 1 (`lim B α`) is zero. -/
private lemma lim_deg1_eq_zero (x : (invLimit sys).obj 1) : x = 0 := by
  classical
  have hcompat : ∀ {α β : Idx} (h : α ≤ β), Finsupp.mapDomain (res h) (x.1 β) = x.1 α :=
    fun h => x.2 h
  have hsupp_sub : ∀ {α β : Idx} (h : α ≤ β),
      (x.1 α).support ⊆ (x.1 β).support.image (res h) := by
    intro α β h
    rw [← hcompat h]
    exact Finsupp.mapDomain_support
  have hcard_mono : ∀ {α β : Idx} (h : α ≤ β),
      (x.1 α).support.card ≤ (x.1 β).support.card := fun h =>
    (Finset.card_le_card (hsupp_sub h)).trans Finset.card_image_le
  have hbdd : ∃ M : ℕ, ∀ α : Idx, (x.1 α).support.card ≤ M := by
    by_contra hnot
    push Not at hnot
    let seq : ℕ → Idx := fun n => (hnot n).choose
    have hseq : ∀ n, n < (x.1 (seq n)).support.card := fun n => (hnot n).choose_spec
    let γ : Idx := ⟨⋃ n : ℕ, (seq n).1, Set.countable_iUnion (fun n => (seq n).2)⟩
    have hle : seq ((x.1 γ).support.card) ≤ γ := Set.subset_iUnion (fun n => (seq n).1) _
    have h1 := hseq ((x.1 γ).support.card)
    have h2 := hcard_mono hle
    omega
  let M : ℕ := Nat.find hbdd
  have hM_max : ∀ α : Idx, (x.1 α).support.card ≤ M := Nat.find_spec hbdd
  by_cases hM0 : M = 0
  · apply Subtype.ext
    funext α
    have h0 : (x.1 α).support.card = 0 := Nat.le_zero.mp (hM0 ▸ hM_max α)
    exact Finsupp.support_eq_empty.mp (Finset.card_eq_zero.mp h0)
  · exfalso
    have hM_pos : 0 < M := Nat.pos_of_ne_zero hM0
    have hlt : ¬ ∀ α : Idx, (x.1 α).support.card ≤ M - 1 :=
      Nat.find_min hbdd (by omega)
    push Not at hlt
    obtain ⟨α₀, hα₀_gt⟩ := hlt
    have hα₀_card : (x.1 α₀).support.card = M := le_antisymm (hM_max α₀) (by omega)
    have hα₀_ne : (x.1 α₀).support.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨f₀, hf₀⟩ := hα₀_ne
    have hbij : ∀ {β₁ β₂ : Idx} (h₀₁ : α₀ ≤ β₁) (h₁₂ : β₁ ≤ β₂),
        (x.1 β₂).support.image (res h₁₂) = (x.1 β₁).support ∧
        Set.InjOn (res h₁₂) (x.1 β₂).support := by
      intro β₁ β₂ h₀₁ h₁₂
      have hcard1 : (x.1 β₁).support.card = M :=
        le_antisymm (hM_max β₁) (hα₀_card ▸ hcard_mono h₀₁)
      have hcard2 : (x.1 β₂).support.card = M :=
        le_antisymm (hM_max β₂) (hα₀_card ▸ hcard_mono (h₀₁.trans h₁₂))
      have himg_eq : (x.1 β₁).support = (x.1 β₂).support.image (res h₁₂) :=
        Finset.eq_of_subset_of_card_le (hsupp_sub h₁₂)
          (by rw [hcard1]; exact Finset.card_image_le.trans hcard2.le)
      have hinj : Set.InjOn (res h₁₂) (x.1 β₂).support :=
        Finset.card_image_iff.mp (by rw [← himg_eq, hcard1, hcard2])
      exact ⟨himg_eq.symm, hinj⟩
    have hex : ∀ {β : Idx} (h : α₀ ≤ β), ∃ g ∈ (x.1 β).support, res h g = f₀ := by
      intro β h
      have hmem : f₀ ∈ (x.1 β).support.image (res h) := by
        rw [(hbij (le_refl α₀) h).1]
        exact hf₀
      exact Finset.mem_image.mp hmem
    let extF : ∀ {β : Idx}, α₀ ≤ β → F β := fun h => (hex h).choose
    have hextF_mem : ∀ {β : Idx} (h : α₀ ≤ β), extF h ∈ (x.1 β).support :=
      fun h => (hex h).choose_spec.1
    have hextF_res : ∀ {β : Idx} (h : α₀ ≤ β), res h (extF h) = f₀ :=
      fun h => (hex h).choose_spec.2
    have hextF_compat : ∀ {β₁ β₂ : Idx} (h₀₁ : α₀ ≤ β₁) (h₁₂ : β₁ ≤ β₂),
        res h₁₂ (extF (h₀₁.trans h₁₂)) = extF h₀₁ := by
      intro β₁ β₂ h₀₁ h₁₂
      have hmem1 : res h₁₂ (extF (h₀₁.trans h₁₂)) ∈ (x.1 β₁).support := by
        rw [← (hbij h₀₁ h₁₂).1]
        exact Finset.mem_image_of_mem _ (hextF_mem (h₀₁.trans h₁₂))
      have heq : res h₀₁ (res h₁₂ (extF (h₀₁.trans h₁₂))) = res h₀₁ (extF h₀₁) := by
        rw [← res_trans, hextF_res, hextF_res]
      exact (hbij (le_refl α₀) h₀₁).2 hmem1 (hextF_mem h₀₁) heq
    let βof : U → Idx := fun u => ⟨α₀.1 ∪ {u}, α₀.2.union (Set.countable_singleton u)⟩
    have hle_βof : ∀ u : U, α₀ ≤ βof u := fun _ => Set.subset_union_left
    let H : U → ℕ := fun u => (extF (hle_βof u)).1 ⟨u, Or.inr rfl⟩
    have hH_inj : Function.Injective H := by
      intro u₁ u₂ hu
      let γ : Idx :=
        ⟨α₀.1 ∪ ({u₁} ∪ {u₂}),
          α₀.2.union ((Set.countable_singleton u₁).union (Set.countable_singleton u₂))⟩
      have h1 : βof u₁ ≤ γ := by
        intro w hw
        rcases hw with hw | rfl
        · exact Or.inl hw
        · exact Or.inr (Or.inl rfl)
      have h2 : βof u₂ ≤ γ := by
        intro w hw
        rcases hw with hw | rfl
        · exact Or.inl hw
        · exact Or.inr (Or.inr rfl)
      have h01 : α₀ ≤ γ := (hle_βof u₁).trans h1
      have hc1 := congr_fun (congr_arg Subtype.val (hextF_compat (hle_βof u₁) h1)) ⟨u₁, Or.inr rfl⟩
      have hc2 := congr_fun (congr_arg Subtype.val (hextF_compat (hle_βof u₂) h2)) ⟨u₂, Or.inr rfl⟩
      have hval : (extF h01).1 ⟨u₁, Or.inr (Or.inl rfl)⟩ = (extF h01).1 ⟨u₂, Or.inr (Or.inr rfl)⟩ := by
        calc
          (extF h01).1 ⟨u₁, Or.inr (Or.inl rfl)⟩ = H u₁ := hc1
          _ = H u₂ := hu
          _ = (extF h01).1 ⟨u₂, Or.inr (Or.inr rfl)⟩ := hc2.symm
      exact congr_arg Subtype.val ((extF h01).2.1 hval)
    exact not_injective_U_nat H hH_inj

end Counterexample

end OMA.P_mo_243176

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_243176.main) := by
  intro hmain
  let α₀ : OMA.P_mo_243176.Idx := ⟨∅, Set.countable_empty⟩
  have hbij := hmain ℚ OMA.P_mo_243176.Idx OMA.P_mo_243176.sys
    OMA.P_mo_243176.sys_projective OMA.P_mo_243176.sys_surjective
    OMA.P_mo_243176.sys_homotopyEquiv α₀ 2
  let oneLim : (invLimit OMA.P_mo_243176.sys).obj 2 := ⟨fun _ => (1 : ℚ), fun _ => rfl⟩
  have hone_cocycle : oneLim ∈ cocycles (invLimit OMA.P_mo_243176.sys) 2 := by
    change (invLimit OMA.P_mo_243176.sys).d 2 oneLim = 0
    apply Subtype.ext
    funext α
    rfl
  let z : Cohomology (invLimit OMA.P_mo_243176.sys) 2 :=
    Submodule.Quotient.mk ⟨oneLim, hone_cocycle⟩
  have hz_ne : z ≠ 0 := by
    intro hz0
    have hmem : (⟨oneLim, hone_cocycle⟩ : cocycles (invLimit OMA.P_mo_243176.sys) 2) ∈
        (coboundaries (invLimit OMA.P_mo_243176.sys) 2).comap
          (cocycles (invLimit OMA.P_mo_243176.sys) 2).subtype :=
      (Submodule.Quotient.mk_eq_zero _).mp hz0
    obtain ⟨y, hy⟩ := hmem
    have hy0 : y = 0 := OMA.P_mo_243176.lim_deg1_eq_zero y
    rw [hy0, map_zero] at hy
    have h10 : (0 : ℚ) = (1 : ℚ) := congr_fun (congr_arg Subtype.val hy) α₀
    exact zero_ne_one h10
  have htarget_zero : ∀ w : Cohomology (OMA.P_mo_243176.sys.obj α₀) 2, w = 0 := by
    intro w
    refine Submodule.Quotient.induction_on _ w (fun c => ?_)
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      ⟨Finsupp.single (OMA.P_mo_243176.F_nonempty α₀).some c.1,
        OMA.P_mo_243176.aug_single α₀ (OMA.P_mo_243176.F_nonempty α₀).some c.1⟩
  have hfz : inducedCohomology (limProj OMA.P_mo_243176.sys α₀) 2 z =
      inducedCohomology (limProj OMA.P_mo_243176.sys α₀) 2 0 := by
    rw [htarget_zero (inducedCohomology (limProj OMA.P_mo_243176.sys α₀) 2 z), map_zero]
  exact hz_ne (hbij.1 hfz)
