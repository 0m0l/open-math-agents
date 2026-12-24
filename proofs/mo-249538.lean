import OMAStatements.S_mo_249538

-- Credit: @GusEllerm

/-!
# Proof of Invariant Direct Image of a G-Equivariant Sheaf (`mo-249538`)

Proves all three parts of `OMA.S_mo_249538.main`:
1. Construction of the invariant direct image sheaf `F' = (π_* F)^G` on `Y` with sections
   `InvSec π hπ F V`, restriction induced by `F.res`, and the canonical stalk map
   `φ : Stalk F' (π x) → Stalk F x`.
2. Non-injectivity counterexample: skyscraper sheaf of `ℤ` at the closed point `1` on the
   Sierpiński space `X₀ = Fin 2` mapping to `Y₀ = PUnit` with trivial `G`-action, where
   `Stalk F₀' () ≃ ℤ` maps into the trivial stalk `Stalk F₀ 0 ≃ 0`.
3. Non-surjectivity counterexample: constant sheaf `ℤ` on `X₁ = Y₁ = PUnit` with
   `Multiplicative (ZMod 2)` acting by sign on `ℤ`, so `F₁'` has only zero sections while
   `Stalk F₁ () ≃ ℤ` is nontrivial.
-/

open TopologicalSpace OMA.S_mo_249538

namespace S_mo_249538_Proof

universe w u v

section Pushforward

variable {G : Type w} [Group G] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction G X] [ContinuousConstSMul G X]
  (π : C(X, Y))

private lemma smulPreimage_comap_le (hπ : ∀ g : G, ∀ x : X, π (g • x) = π x)
    (g : G) (V : Opens Y) :
    smulPreimage g (Opens.comap π V) ≤ Opens.comap π V := by
  intro x hx
  change π x ∈ V
  change π (g • x) ∈ V at hx
  rwa [hπ] at hx

private def invAddSubgroup (hπ : ∀ g : G, ∀ x : X, π (g • x) = π x)
    (F : EquivSheaf.{w, u, v} G X) (V : Opens Y) : AddSubgroup (F.sec (Opens.comap π V)) where
  carrier := { s | ∀ g : G, F.act g (Opens.comap π V) s =
    F.res (smulPreimage_comap_le π hπ g V) s }
  zero_mem' := fun g => by simp
  add_mem' := fun ha hb g => by simp [map_add, ha g, hb g]
  neg_mem' := fun ha g => by simp [map_neg, ha g]

private abbrev invAddCommGroup (hπ : ∀ g : G, ∀ x : X, π (g • x) = π x)
    (F : EquivSheaf.{w, u, v} G X) (V : Opens Y) : AddCommGroup (InvSec π hπ F V) :=
  (invAddSubgroup π hπ F V).toAddCommGroup

private def invRes (hπ : ∀ g : G, ∀ x : X, π (g • x) = π x)
    (F : EquivSheaf.{w, u, v} G X) {U V : Opens Y} (h : V ≤ U) :
    let _ := invAddCommGroup π hπ F U
    let _ := invAddCommGroup π hπ F V
    InvSec π hπ F U →+ InvSec π hπ F V :=
  letI := invAddCommGroup π hπ F U
  letI := invAddCommGroup π hπ F V
  { toFun := fun s => ⟨F.res (Opens.comap_mono π h) s.1, fun g => by
      have h1 := F.act_res g (Opens.comap_mono π h) s.1
      rw [← h1, s.2 g, F.res_comp, F.res_comp]⟩
    map_zero' := Subtype.ext (map_zero _)
    map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }

private def invSheaf (hπ : ∀ g : G, ∀ x : X, π (g • x) = π x)
    (F : EquivSheaf.{w, u, v} G X) : AbSheaf.{u, v} Y where
  sec := InvSec π hπ F
  addComm := invAddCommGroup π hπ F
  res := fun h => invRes π hπ F h
  res_id := fun s => Subtype.ext (F.res_id s.1)
  res_comp := fun h₁ h₂ s => Subtype.ext (F.res_comp _ _ s.1)
  glue := by
    intro V ι U hU hcov s hcompat
    let U' : ι → Opens X := fun i => Opens.comap π (U i)
    let V' : Opens X := Opens.comap π V
    have hU' : ∀ i, U' i ≤ V' := fun i => Opens.comap_mono π (hU i)
    have hcov' : ⨆ i, U' i = V' := by
      apply Opens.ext
      ext x
      simp only [U', V', Opens.coe_iSup, Set.mem_iUnion]
      have hmem : π x ∈ (⨆ i, U i : Opens Y) ↔ π x ∈ V := by rw [hcov]
      simpa [Opens.coe_iSup, Set.mem_iUnion] using hmem
    have hcompat' : ∀ i j, F.res inf_le_left (s i).1 = F.res inf_le_right (s j).1 := by
      intro i j
      exact congrArg Subtype.val (hcompat i j)
    obtain ⟨t, ht, huniq⟩ := F.glue U' hU' hcov' (fun i => (s i).1) hcompat'
    have ht_inv : ∀ g : G, F.act g V' t = F.res (smulPreimage_comap_le π hπ g V) t := by
      intro g
      let Ug : ι → Opens X := fun i => smulPreimage g (U' i)
      let Vg : Opens X := smulPreimage g V'
      have hUg : ∀ i, Ug i ≤ Vg := fun i x hx => hU' i hx
      have hcovg : ⨆ i, Ug i = Vg := by
        apply Opens.ext
        ext x
        simp only [Ug, Vg, U', V', smulPreimage, Opens.coe_iSup, Set.mem_iUnion]
        have hmem : π (g • x) ∈ (⨆ i, U i : Opens Y) ↔ π (g • x) ∈ V := by rw [hcov]
        simpa [Opens.coe_iSup, Set.mem_iUnion] using hmem
      have hagree : ∀ i, F.res (hUg i) (F.act g V' t) =
          F.res (hUg i) (F.res (smulPreimage_comap_le π hπ g V) t) := by
        intro i
        rw [F.act_res g (hU' i) t, ht i, (s i).2 g, F.res_comp, ← ht i, F.res_comp]
      obtain ⟨w, _, hw_uniq⟩ := F.glue Ug hUg hcovg
        (fun i => F.res (hUg i) (F.res (smulPreimage_comap_le π hπ g V) t))
        (fun i j => by rw [F.res_comp, F.res_comp, F.res_comp, F.res_comp])
      have h1 := hw_uniq (F.act g V' t) hagree
      have h2 := hw_uniq (F.res (smulPreimage_comap_le π hπ g V) t) (fun _ => rfl)
      exact h1.trans h2.symm
    refine ⟨⟨t, ht_inv⟩, fun i => Subtype.ext (ht i), fun t' ht' => ?_⟩
    exact Subtype.ext (huniq t'.1 fun i => congrArg Subtype.val (ht' i))

private def canonStalkMap (hπ : ∀ g : G, ∀ x : X, π (g • x) = π x)
    (F : EquivSheaf.{w, u, v} G X) (x : X) :
    Stalk (invSheaf π hπ F) (π x) → Stalk F.toAbSheaf x :=
  Quotient.lift
    (fun p => germ F.toAbSheaf (Opens.comap π p.1.1) p.1.2 p.2.1)
    (by
      rintro ⟨⟨V₁, hV₁⟩, s₁⟩ ⟨⟨V₂, hV₂⟩, s₂⟩ ⟨W, hxW, hW₁, hW₂, heq⟩
      apply Quotient.sound
      refine ⟨Opens.comap π W, hxW, Opens.comap_mono π hW₁, Opens.comap_mono π hW₂, ?_⟩
      exact congrArg Subtype.val heq)

end Pushforward

section Counterexamples

/-- Sierpiński topology on `Fin 2`: open sets are `∅`, `{0}`, `{0, 1}`. -/
private abbrev sierpTop : TopologicalSpace (Fin 2) where
  IsOpen S := (1 : Fin 2) ∈ S → (0 : Fin 2) ∈ S
  isOpen_univ := fun _ => trivial
  isOpen_inter := fun _ _ hs ht h => ⟨hs h.1, ht h.2⟩
  isOpen_sUnion := fun _ hS ⟨t, htS, h1⟩ => ⟨t, htS, hS t htS h1⟩

private abbrev trivMulAction (X : Type) : MulAction (Multiplicative (ZMod 2)) X where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

private lemma trivContSMul (X : Type) [TopologicalSpace X] :
    @ContinuousConstSMul (Multiplicative (ZMod 2)) X _ (trivMulAction X).toSMul :=
  letI := trivMulAction X
  ⟨fun _ => continuous_id⟩

private abbrev skyAddGroup (P : Prop) : AddCommGroup (PLift P → ℤ) :=
  Pi.addCommGroup

private abbrev skyHom {P Q : Prop} (imp : Q → P) :
    let _ := skyAddGroup P
    let _ := skyAddGroup Q
    (PLift P → ℤ) →+ (PLift Q → ℤ) :=
  { toFun := fun s hq => s ⟨imp hq.down⟩
    map_zero' := rfl
    map_add' := fun _ _ => rfl }

private abbrev skyNegHom {P Q : Prop} (imp : Q → P) :
    let _ := skyAddGroup P
    let _ := skyAddGroup Q
    (PLift P → ℤ) →+ (PLift Q → ℤ) :=
  { toFun := fun s hq => -s ⟨imp hq.down⟩
    map_zero' := by funext _; exact neg_zero
    map_add' := fun _ _ => by funext _; exact neg_add _ _ }

/-- Skyscraper sheaf of `ℤ` at a point `p : X` with trivial `G`-action. -/
private abbrev skyAbSheaf (X : Type) [TopologicalSpace X] (p : X) : AbSheaf.{0, 0} X where
  sec U := PLift (p ∈ U) → ℤ
  addComm U := skyAddGroup (p ∈ U)
  res h := skyHom (fun hp => h hp)
  res_id _ := rfl
  res_comp _ _ _ := rfl
  glue := by
    intro V ι U hU hcov s hcompat
    classical
    refine ⟨fun hp => ?_, ?_, ?_⟩
    · have hex : ∃ i : ι, p ∈ U i := by
        have hmem : p ∈ (⨆ i, U i : Opens X) := hcov ▸ hp.down
        simpa [Opens.coe_iSup, Set.mem_iUnion] using hmem
      exact s hex.choose ⟨hex.choose_spec⟩
    · intro i
      funext hp
      have hex : ∃ j : ι, p ∈ U j := by
        have hmem : p ∈ (⨆ j, U j : Opens X) := hcov ▸ hU i hp.down
        simpa [Opens.coe_iSup, Set.mem_iUnion] using hmem
      exact congrFun (hcompat hex.choose i) ⟨⟨hex.choose_spec, hp.down⟩⟩
    · intro t ht
      funext hp
      have hex : ∃ j : ι, p ∈ U j := by
        have hmem : p ∈ (⨆ j, U j : Opens X) := hcov ▸ hp.down
        simpa [Opens.coe_iSup, Set.mem_iUnion] using hmem
      exact congrFun (ht hex.choose) ⟨hex.choose_spec⟩

private abbrev skyTrivEquiv (X : Type) [TopologicalSpace X] (p : X) :
    @EquivSheaf (Multiplicative (ZMod 2)) _ X _ (trivMulAction X) (trivContSMul X) :=
  letI := trivMulAction X
  letI := trivContSMul X
  { toAbSheaf := skyAbSheaf X p
    act := fun _ _ => skyHom id
    act_one := fun {_} _ => rfl
    act_mul := fun _ _ {_} _ => rfl
    act_res := fun _ {_ _} _ _ => rfl }

private lemma punit_opens_eq_top (W : Opens PUnit) (h : PUnit.unit ∈ W) : W = ⊤ := by
  apply Opens.ext
  ext u
  cases u
  simpa using h

/-- Sign action of `Multiplicative (ZMod 2)` on skyscraper sheaf at `PUnit.unit`. -/
private abbrev skySignEquiv :
    @EquivSheaf (Multiplicative (ZMod 2)) _ PUnit _ (trivMulAction PUnit) (trivContSMul PUnit) :=
  letI := trivMulAction PUnit
  letI := trivContSMul PUnit
  { toAbSheaf := skyAbSheaf PUnit PUnit.unit
    act := fun g _ => if g = 1 then skyHom id else skyNegHom id
    act_one := fun _ => by simp
    act_mul := fun g₁ g₂ U s => by
      have hcases : ∀ g : Multiplicative (ZMod 2), g = 1 ∨ g = Multiplicative.ofAdd (1 : ZMod 2) := by
        intro g
        have hz : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
        rcases hz (Multiplicative.toAdd g) with h0 | h1
        · left; exact Multiplicative.toAdd.injective (by simpa using h0)
        · right; exact Multiplicative.toAdd.injective (by simpa using h1)
      have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ (1 : Multiplicative (ZMod 2)) := by decide
      have hsq : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by decide
      rcases hcases g₁ with rfl | rfl <;> rcases hcases g₂ with rfl | rfl
      · simp
      · simp [hne]
      · simp [hne]
      · simp [hne, hsq]
    act_res := fun g U V h s => by
      by_cases hg : g = 1
      · simp [hg]
      · simp [hg] }

end Counterexamples

end S_mo_249538_Proof

open S_mo_249538_Proof

theorem OMA.solution : type_of% @OMA.S_mo_249538.main := by
  intro G _ X Y _ _ _ _ π hπ F
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Invariant direct image sheaf and canonical stalk map
    refine ⟨invSheaf π hπ F, fun _ => rfl, ?_, ?_⟩
    · intro U V h s
      exact ⟨s, (invSheaf π hπ F).res h s, HEq.rfl, HEq.rfl, rfl⟩
    · intro x
      exact ⟨canonStalkMap π hπ F x, fun V hv s => ⟨s, HEq.rfl, rfl⟩⟩
  · -- Part 2: Non-injectivity counterexample on Sierpiński space `Fin 2 → PUnit`
    let _ : TopologicalSpace (Fin 2) := sierpTop
    let _ : MulAction (Multiplicative (ZMod 2)) (Fin 2) := trivMulAction (Fin 2)
    let _ : ContinuousConstSMul (Multiplicative (ZMod 2)) (Fin 2) := trivContSMul (Fin 2)
    let π₀ : C(Fin 2, PUnit) := ContinuousMap.const (Fin 2) PUnit.unit
    have hπ₀ : ∀ g : Multiplicative (ZMod 2), ∀ x : Fin 2, π₀ (g • x) = π₀ x := fun _ _ => rfl
    let F₀ := skyTrivEquiv (Fin 2) (1 : Fin 2)
    let F₀' := invSheaf π₀ hπ₀ F₀
    let φ₀ := canonStalkMap π₀ hπ₀ F₀ (0 : Fin 2)
    refine ⟨Fin 2, PUnit, sierpTop, inferInstance, trivMulAction (Fin 2), trivContSMul (Fin 2),
      π₀, hπ₀, F₀, F₀', (0 : Fin 2), φ₀,
      fun V hv s => ⟨s, HEq.rfl, rfl⟩,
      fun _ => rfl,
      fun h s => ⟨s, F₀'.res h s, HEq.rfl, HEq.rfl, rfl⟩,
      ?_⟩
    intro hinj
    let s0 : InvSec π₀ hπ₀ F₀ ⊤ := ⟨fun _ => (0 : ℤ), fun _ => rfl⟩
    let s1 : InvSec π₀ hπ₀ F₀ ⊤ := ⟨fun _ => (1 : ℤ), fun _ => rfl⟩
    have hfeq : φ₀ (germ F₀' ⊤ trivial s0) = φ₀ (germ F₀' ⊤ trivial s1) := by
      apply Quotient.sound
      let W0 : Opens (Fin 2) := ⟨{(0 : Fin 2)}, fun h1 => by
        simp at h1⟩
      refine ⟨W0, Set.mem_singleton 0, le_top, le_top, ?_⟩
      funext h1
      have : (1 : Fin 2) = 0 := Set.mem_singleton_iff.1 h1.down
      exact absurd this (by decide)
    have hgeq := hinj hfeq
    have hrel := Quotient.exact hgeq
    rcases hrel with ⟨W, hWmem, _, _, hres⟩
    have htop := punit_opens_eq_top W hWmem
    have hval := congrFun (congrArg Subtype.val hres)
      ⟨by change (1 : Fin 2) ∈ Opens.comap π₀ W; rw [htop]; trivial⟩
    exact (by decide : (0 : ℤ) ≠ 1) hval
  · -- Part 3: Non-surjectivity counterexample on `PUnit → PUnit` with sign action
    let _ : MulAction (Multiplicative (ZMod 2)) PUnit := trivMulAction PUnit
    let _ : ContinuousConstSMul (Multiplicative (ZMod 2)) PUnit := trivContSMul PUnit
    let π₁ : C(PUnit, PUnit) := ContinuousMap.id PUnit
    have hπ₁ : ∀ g : Multiplicative (ZMod 2), ∀ x : PUnit, π₁ (g • x) = π₁ x := fun _ _ => rfl
    let F₁ := skySignEquiv
    let F₁' := invSheaf π₁ hπ₁ F₁
    let φ₁ := canonStalkMap π₁ hπ₁ F₁ PUnit.unit
    refine ⟨PUnit, PUnit, inferInstance, inferInstance, trivMulAction PUnit, trivContSMul PUnit,
      π₁, hπ₁, F₁, F₁', PUnit.unit, φ₁,
      fun V hv s => ⟨s, HEq.rfl, rfl⟩,
      fun _ => rfl,
      fun h s => ⟨s, F₁'.res h s, HEq.rfl, HEq.rfl, rfl⟩,
      ?_⟩
    intro hsurj
    obtain ⟨y, hy⟩ := hsurj (germ F₁.toAbSheaf ⊤ trivial (fun _ => (1 : ℤ)))
    refine Quotient.inductionOn y (fun p hp => ?_) hy
    rcases p with ⟨⟨V, hV⟩, s⟩
    have hinv := s.2 (Multiplicative.ofAdd (1 : ZMod 2))
    have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ (1 : Multiplicative (ZMod 2)) := by decide
    have hneg : -(s.1 ⟨hV⟩) = s.1 ⟨hV⟩ := by
      have hfun := congrFun hinv ⟨hV⟩
      simpa [F₁, skySignEquiv, hne] using hfun
    have hs0 : s.1 ⟨hV⟩ = 0 := by omega
    have hrel := Quotient.exact hp
    rcases hrel with ⟨W, hWmem, hWV, _, hres⟩
    have hval := congrFun hres ⟨hWmem⟩
    change s.1 ⟨hWV hWmem⟩ = 1 at hval
    have : s.1 ⟨hWV hWmem⟩ = s.1 ⟨hV⟩ := rfl
    omega
