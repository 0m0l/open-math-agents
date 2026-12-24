import OMAStatements.S_mo_297713

namespace OMA.Mo297713Helper

open OMA.S_mo_297713

private lemma div_eq_of_act {G T : Type} [Group G] (E : GTorsor G T)
    {g : G} {p q : E.P} (hact : E.act g p = q) (hproj : E.proj p = E.proj q) :
    E.div p q hproj = g := by
  subst hact
  exact E.div_act g p

private def leftMulIso (G : Type) [Group G] (T : Type)
    (A : QuotStackObj (leftMulAction G) T) :
    QuotStackIso A (atlasObj (leftMulAction G) (fun _ => (1 : G))) where
  toFun p := (A.phi p, A.torsor.proj p)
  proj_comp _ := rfl
  act_comp g p := Prod.ext (A.equivariant g p) (A.torsor.proj_act g p)
  phi_comp p := mul_one (A.phi p)
  inj p₁ p₂ h := by
    have hphi : A.phi p₁ = A.phi p₂ := congrArg Prod.fst h
    have hproj : A.torsor.proj p₁ = A.torsor.proj p₂ := congrArg Prod.snd h
    let g := A.torsor.div p₁ p₂ hproj
    have hg : A.torsor.act g p₁ = p₂ := A.torsor.act_div p₁ p₂ hproj
    have h1 : g * A.phi p₁ = A.phi p₁ := by
      calc g * A.phi p₁ = A.phi (A.torsor.act g p₁) := (A.equivariant g p₁).symm
        _ = A.phi p₂ := congrArg A.phi hg
        _ = A.phi p₁ := hphi.symm
    have hg1 : g = 1 := by
      calc g = g * A.phi p₁ * (A.phi p₁)⁻¹ := by rw [mul_assoc, mul_inv_cancel, mul_one]
        _ = A.phi p₁ * (A.phi p₁)⁻¹ := by rw [h1]
        _ = 1 := mul_inv_cancel _
    rw [← hg, hg1, A.torsor.act_one]
  surj q := by
    rcases q with ⟨g, t⟩
    rcases A.torsor.surj t with ⟨p₀, hp₀⟩
    refine ⟨A.torsor.act (g * (A.phi p₀)⁻¹) p₀, Prod.ext ?_ ?_⟩
    · show A.phi (A.torsor.act (g * (A.phi p₀)⁻¹) p₀) = g
      rw [A.equivariant]
      show g * (A.phi p₀)⁻¹ * A.phi p₀ = g
      rw [mul_assoc, inv_mul_cancel, mul_one]
    · show A.torsor.proj (A.torsor.act (g * (A.phi p₀)⁻¹) p₀) = t
      rw [A.torsor.proj_act, hp₀]

private lemma leftMulUnique (G : Type) [Group G] (T : Type)
    (A : QuotStackObj (leftMulAction G) T)
    (h₁ h₂ : QuotStackIso A (atlasObj (leftMulAction G) (fun _ => (1 : G))))
    (p : A.torsor.P) : h₁.toFun p = h₂.toFun p := by
  apply Prod.ext
  · have e₁ := h₁.phi_comp p
    have e₂ := h₂.phi_comp p
    change (h₁.toFun p).1 * 1 = A.phi p at e₁
    change (h₂.toFun p).1 * 1 = A.phi p at e₂
    rw [mul_one] at e₁ e₂
    exact e₁.trans e₂.symm
  · exact (h₁.proj_comp p).trans (h₂.proj_comp p).symm

private def atlasPullbackIso {G X : Type} [Group G] (α : GAction G X)
    {T : Type} (A : QuotStackObj α T) :
    QuotStackIso (pullbackObj A.torsor.proj A) (atlasObj α A.phi) where
  toFun pair := (A.torsor.div pair.1.1 pair.1.2 pair.2, pair.1.1)
  proj_comp _ := rfl
  act_comp g pair := by
    rcases pair with ⟨⟨p, q⟩, h⟩
    refine Prod.ext ?_ rfl
    show A.torsor.div p (A.torsor.act g q) _ = g * A.torsor.div p q h
    exact div_eq_of_act A.torsor (by rw [A.torsor.act_mul, A.torsor.act_div]) _
  phi_comp pair := by
    change α.act (A.torsor.div pair.1.1 pair.1.2 pair.2) (A.phi pair.1.1) = A.phi pair.1.2
    rw [← A.equivariant, A.torsor.act_div]
  inj pair₁ pair₂ heq := by
    rcases pair₁ with ⟨⟨p₁, q₁⟩, h₁⟩
    rcases pair₂ with ⟨⟨p₂, q₂⟩, h₂⟩
    have hp : p₁ = p₂ := congrArg Prod.snd heq
    subst hp
    have hd : A.torsor.div p₁ q₁ h₁ = A.torsor.div p₁ q₂ h₂ := congrArg Prod.fst heq
    have hq : q₁ = q₂ := by
      calc q₁ = A.torsor.act (A.torsor.div p₁ q₁ h₁) p₁ := (A.torsor.act_div p₁ q₁ h₁).symm
        _ = A.torsor.act (A.torsor.div p₁ q₂ h₂) p₁ := by rw [hd]
        _ = q₂ := A.torsor.act_div p₁ q₂ h₂
    subst hq
    rfl
  surj q := by
    rcases q with ⟨g, p⟩
    refine ⟨⟨(p, A.torsor.act g p), (A.torsor.proj_act g p).symm⟩, Prod.ext ?_ rfl⟩
    exact A.torsor.div_act g p

private def atlasPullbackIsoSymm {G X : Type} [Group G] (α : GAction G X)
    {T : Type} (A : QuotStackObj α T) :
    QuotStackIso (atlasObj α A.phi) (pullbackObj A.torsor.proj A) where
  toFun q := ⟨(q.2, A.torsor.act q.1 q.2), (A.torsor.proj_act q.1 q.2).symm⟩
  proj_comp _ := rfl
  act_comp h q := Subtype.ext (Prod.ext rfl (by
    show A.torsor.act (h * q.1) q.2 = A.torsor.act h (A.torsor.act q.1 q.2)
    exact A.torsor.act_mul _ _ _))
  phi_comp q := A.equivariant q.1 q.2
  inj q₁ q₂ heq := by
    rcases q₁ with ⟨g₁, p₁⟩
    rcases q₂ with ⟨g₂, p₂⟩
    have hp : p₁ = p₂ := congrArg (fun x => x.1.1) heq
    subst hp
    have hq : A.torsor.act g₁ p₁ = A.torsor.act g₂ p₁ := congrArg (fun x => x.1.2) heq
    have hg : g₁ = g₂ := by
      calc g₁ = A.torsor.div p₁ (A.torsor.act g₂ p₁) (A.torsor.proj_act g₂ p₁).symm :=
            (div_eq_of_act A.torsor hq _).symm
        _ = g₂ := A.torsor.div_act g₂ p₁
    subst hg
    rfl
  surj pair := by
    rcases pair with ⟨⟨p, q⟩, h⟩
    refine ⟨(A.torsor.div p q h, p), Subtype.ext (Prod.ext rfl ?_)⟩
    exact A.torsor.act_div p q h

private def pullbackAtlasIso {G X T' S : Type} [Group G] (α : GAction G X)
    (f : T' → S) (x : S → X) :
    QuotStackIso (pullbackObj f (atlasObj α x)) (atlasObj α (fun t' => x (f t'))) where
  toFun pair := (pair.1.2.1, pair.1.1)
  proj_comp _ := rfl
  act_comp _ _ := rfl
  phi_comp pair := congrArg (fun s => α.act pair.1.2.1 (x s)) pair.2
  inj pair₁ pair₂ heq := by
    rcases pair₁ with ⟨⟨t₁, ⟨g₁, s₁⟩⟩, h₁⟩
    rcases pair₂ with ⟨⟨t₂, ⟨g₂, s₂⟩⟩, h₂⟩
    have hg : g₁ = g₂ := congrArg Prod.fst heq
    have ht : t₁ = t₂ := congrArg Prod.snd heq
    subst hg; subst ht
    have hs : s₁ = s₂ := h₁.symm.trans h₂
    subst hs
    rfl
  surj q := ⟨⟨(q.2, (q.1, f q.2)), rfl⟩, rfl⟩

private def atlasActIso {G X : Type} [Group G] (α : GAction G X) (g : G) (x : X) :
    QuotStackIso (atlasObj α (fun _ : Unit => x)) (atlasObj α (fun _ : Unit => α.act g x)) where
  toFun q := (q.1 * g⁻¹, q.2)
  proj_comp _ := rfl
  act_comp h q := Prod.ext (by
    show h * q.1 * g⁻¹ = h * (q.1 * g⁻¹)
    exact mul_assoc _ _ _) rfl
  phi_comp q := by
    change α.act (q.1 * g⁻¹) (α.act g x) = α.act q.1 x
    rw [← α.act_mul, mul_assoc, inv_mul_cancel, mul_one]
  inj q₁ q₂ heq := by
    rcases q₁ with ⟨k₁, u₁⟩
    rcases q₂ with ⟨k₂, u₂⟩
    have hk : k₁ * g⁻¹ = k₂ * g⁻¹ := congrArg Prod.fst heq
    have hu : u₁ = u₂ := congrArg Prod.snd heq
    refine Prod.ext ?_ hu
    calc k₁ = k₁ * g⁻¹ * g := by rw [mul_assoc, inv_mul_cancel, mul_one]
      _ = k₂ * g⁻¹ * g := by rw [hk]
      _ = k₂ := by rw [mul_assoc, inv_mul_cancel, mul_one]
  surj q := by
    rcases q with ⟨k, u⟩
    refine ⟨(k * g, u), Prod.ext ?_ rfl⟩
    show k * g * g⁻¹ = k
    rw [mul_assoc, mul_inv_cancel, mul_one]

private lemma pullbackSubscheme_act_iff {G X : Type} [Group G] (α : GAction G X)
    (F : Substack α) (g : G) (x : X) :
    pullbackSubscheme F x ↔ pullbackSubscheme F (α.act g x) := by
  constructor
  · intro hx
    exact F.iso_closed ⟨atlasActIso α g x⟩ hx
  · intro hgx
    have hinv : pullbackSubscheme F (α.act g⁻¹ (α.act g x)) :=
      F.iso_closed ⟨atlasActIso α g⁻¹ (α.act g x)⟩ hgx
    rw [← α.act_mul, inv_mul_cancel, α.act_one] at hinv
    exact hinv

private lemma mem_iff_forall_pullbackSubscheme {G X : Type} [Group G] (α : GAction G X)
    (F : Substack α) {T : Type} (A : QuotStackObj α T) :
    F.mem A ↔ ∀ p : A.torsor.P, pullbackSubscheme F (A.phi p) := by
  constructor
  · intro hA p
    have hpull : F.mem (pullbackObj A.torsor.proj A) :=
      F.pullback_stable A.torsor.proj A hA
    have hatlas : F.mem (atlasObj α A.phi) :=
      F.iso_closed ⟨atlasPullbackIso α A⟩ hpull
    have hp : F.mem (pullbackObj (fun _ : Unit => p) (atlasObj α A.phi)) :=
      F.pullback_stable (fun _ : Unit => p) (atlasObj α A.phi) hatlas
    exact F.iso_closed ⟨pullbackAtlasIso α (fun _ : Unit => p) A.phi⟩ hp
  · intro hp
    have hatlas : F.mem (atlasObj α A.phi) := F.pointwise_triv A.phi hp
    have hpull : F.mem (pullbackObj A.torsor.proj A) :=
      F.iso_closed ⟨atlasPullbackIsoSymm α A⟩ hatlas
    exact F.torsor_descent A hpull

private def toZ {G X T : Type} [Group G] (α : GAction G X) (F : Substack α)
    (hZ : ∀ g x, pullbackSubscheme F x → pullbackSubscheme F (α.act g x))
    (B : QuotStackObj (restrictAction α (pullbackSubscheme F) hZ) T) : QuotStackObj α T where
  torsor := B.torsor
  phi p := (B.phi p).1
  equivariant g p := congrArg Subtype.val (B.equivariant g p)

private def ofZ {G X T : Type} [Group G] (α : GAction G X) (F : Substack α)
    (hZ : ∀ g x, pullbackSubscheme F x → pullbackSubscheme F (α.act g x))
    (A : QuotStackObj α T) (hA : ∀ p, pullbackSubscheme F (A.phi p)) :
    QuotStackObj (restrictAction α (pullbackSubscheme F) hZ) T where
  torsor := A.torsor
  phi p := ⟨A.phi p, hA p⟩
  equivariant g p := Subtype.ext (A.equivariant g p)

end OMA.Mo297713Helper

open OMA.S_mo_297713 OMA.Mo297713Helper in
theorem OMA.solution : type_of% @OMA.S_mo_297713.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro G _ T A
    exact ⟨⟨leftMulIso G T A⟩, leftMulUnique G T A⟩
  · refine ⟨fun T A => ⟨leftMulIso TrivG T A⟩, fun T A => ⟨leftMulIso Z2 T A⟩, ?_⟩
    rintro ⟨f, g, hfg⟩
    have h0 : f (g Z2.zero) = Z2.zero := hfg Z2.zero
    have h1 : f (g Z2.one) = Z2.one := hfg Z2.one
    have hg : g Z2.zero = g Z2.one := by
      cases g Z2.zero; cases g Z2.one; rfl
    rw [hg, h1] at h0
    cases h0
  · intro G X _ α T A
    exact ⟨atlasPullbackIso α A⟩
  · intro G X _ α F
    refine ⟨pullbackSubscheme_act_iff α F, fun T A => mem_iff_forall_pullbackSubscheme α F A, ?_⟩
    intro hZ T
    refine ⟨fun B => ⟨toZ α F hZ B,
        (mem_iff_forall_pullbackSubscheme α F _).2 (fun p => (B.phi p).2)⟩,
      fun A => ofZ α F hZ A.1 ((mem_iff_forall_pullbackSubscheme α F A.1).1 A.2), ?_, ?_⟩
    · intro B
      cases B
      rfl
    · intro A
      rcases A with ⟨A₁, hA⟩
      cases A₁
      rfl
  · intro G X _ α F U A T f
    have hiff : F.mem (pullbackObj f A) ↔ ∀ t : T, fiberLocus F A (f t) := by
      rw [mem_iff_forall_pullbackSubscheme α F (pullbackObj f A)]
      constructor
      · intro h t
        rw [fiberLocus, mem_iff_forall_pullbackSubscheme α F]
        intro q
        exact h ⟨(t, q.1.2), q.2⟩
      · intro h q
        have ht := h q.1.1
        rw [fiberLocus, mem_iff_forall_pullbackSubscheme α F] at ht
        exact ht ⟨((), q.1.2), q.2⟩
    refine ⟨hiff, fun hf => ?_⟩
    have hloc : ∀ t : T, fiberLocus F A (f t) := hiff.1 hf
    refine ⟨fun t => ⟨f t, hloc t⟩, fun _ => rfl, fun f'' hf'' t => Subtype.ext (hf'' t)⟩
