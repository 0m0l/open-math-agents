import OMAStatements.S_mo_337645

/-!
# Proof of MO-337645: Flabby & Injective Resolutions of Constant Sheaves `K_U` and `K_Z`
-/

namespace OMA.P_mo_337645

open OMA.S_mo_337645

universe u

-- ============================================================================
-- 1. Field, Vector Space, and Linear Map Algebra + Linear Extension (Zorn)
-- ============================================================================

private theorem kfield_add_zero {K : Type u} (KF : KField K) (a : K) :
    KF.add a KF.zero = a := by
  rw [KF.add_comm, KF.zero_add]

private theorem kfield_add_right_neg {K : Type u} (KF : KField K) (a : K) :
    KF.add a (KF.neg a) = KF.zero := by
  rw [KF.add_comm, KF.add_left_neg]

private theorem kfield_inv_mul_cancel {K : Type u} (KF : KField K) (a : K) (ha : a ≠ KF.zero) :
    KF.mul (KF.inv a) a = KF.one := by
  rw [KF.mul_comm, KF.mul_inv_cancel a ha]

private theorem kfield_sub_eq_zero {K : Type u} (KF : KField K) {a b : K}
    (h : KF.add a (KF.neg b) = KF.zero) : a = b := by
  have h1 := congrArg (fun x => KF.add x b) h
  rw [KF.add_assoc, KF.add_left_neg, kfield_add_zero, KF.zero_add] at h1
  exact h1

private theorem kvec_add_zero {K : Type u} {KF : KField K} (V : KVec KF) (x : V.Carrier) :
    V.add x V.zero = x := by
  rw [V.add_comm, V.zero_add]

private theorem kvec_add_right_neg {K : Type u} {KF : KField K} (V : KVec KF) (x : V.Carrier) :
    V.add x (V.neg x) = V.zero := by
  rw [V.add_comm, V.add_left_neg]

private theorem kvec_add_left_cancel {K : Type u} {KF : KField K} (V : KVec KF) {x y z : V.Carrier}
    (h : V.add x y = V.add x z) : y = z := by
  have h1 := congrArg (V.add (V.neg x)) h
  rw [← V.add_assoc, ← V.add_assoc, V.add_left_neg, V.zero_add, V.zero_add] at h1
  exact h1

private theorem kvec_neg_eq {K : Type u} {KF : KField K} (V : KVec KF) {x y : V.Carrier}
    (h : V.add x y = V.zero) : y = V.neg x := by
  apply kvec_add_left_cancel V (x := x)
  rw [h, kvec_add_right_neg]

private theorem kvec_neg_zero {K : Type u} {KF : KField K} (V : KVec KF) :
    V.neg V.zero = V.zero :=
  (kvec_neg_eq V (V.zero_add V.zero)).symm

private theorem kvec_neg_neg {K : Type u} {KF : KField K} (V : KVec KF) (x : V.Carrier) :
    V.neg (V.neg x) = x :=
  (kvec_neg_eq V (V.add_left_neg x)).symm

private theorem kvec_neg_add {K : Type u} {KF : KField K} (V : KVec KF) (x y : V.Carrier) :
    V.neg (V.add x y) = V.add (V.neg x) (V.neg y) := by
  symm
  apply kvec_neg_eq V
  rw [V.add_assoc, ← V.add_assoc y (V.neg x), V.add_comm y (V.neg x), V.add_assoc (V.neg x),
      kvec_add_right_neg, kvec_add_zero, kvec_add_right_neg]

private theorem kvec_zero_smul {K : Type u} {KF : KField K} (V : KVec KF) (x : V.Carrier) :
    V.smul KF.zero x = V.zero := by
  have h : V.add (V.smul KF.zero x) (V.smul KF.zero x) = V.add (V.smul KF.zero x) V.zero := by
    rw [← V.add_smul, KF.zero_add, kvec_add_zero]
  exact kvec_add_left_cancel V h

private theorem kvec_smul_zero {K : Type u} {KF : KField K} (V : KVec KF) (a : K) :
    V.smul a V.zero = V.zero := by
  have h : V.add (V.smul a V.zero) (V.smul a V.zero) = V.add (V.smul a V.zero) V.zero := by
    rw [← V.smul_add, V.zero_add, kvec_add_zero]
  exact kvec_add_left_cancel V h

private theorem kvec_neg_smul {K : Type u} {KF : KField K} (V : KVec KF) (a : K) (x : V.Carrier) :
    V.smul (KF.neg a) x = V.neg (V.smul a x) := by
  apply kvec_neg_eq V
  rw [← V.add_smul, kfield_add_right_neg, kvec_zero_smul]

private theorem kvec_smul_neg {K : Type u} {KF : KField K} (V : KVec KF) (a : K) (x : V.Carrier) :
    V.smul a (V.neg x) = V.neg (V.smul a x) := by
  apply kvec_neg_eq V
  rw [← V.smul_add, kvec_add_right_neg, kvec_smul_zero]

private theorem klin_map_zero {K : Type u} {KF : KField K} {V W : KVec KF} (f : KLin V W) :
    f.toFun V.zero = W.zero := by
  have h : W.add (f.toFun V.zero) (f.toFun V.zero) = W.add (f.toFun V.zero) W.zero := by
    rw [← f.map_add, V.zero_add, kvec_add_zero]
  exact kvec_add_left_cancel W h

private theorem klin_map_neg {K : Type u} {KF : KField K} {V W : KVec KF} (f : KLin V W)
    (x : V.Carrier) : f.toFun (V.neg x) = W.neg (f.toFun x) := by
  apply kvec_neg_eq W
  rw [← f.map_add, kvec_add_right_neg, klin_map_zero]

private theorem shvHom_ext {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    {F G : Shv KF T} {φ ψ : ShvHom F G}
    (h : ∀ U s, (φ.app U).toFun s = (ψ.app U).toFun s) : φ = ψ := by
  cases φ with | mk a1 n1 =>
  cases ψ with | mk a2 n2 =>
  congr 1
  funext U
  cases h1 : a1 U with | mk f1 ma1 ms1 =>
  cases h2 : a2 U with | mk f2 ma2 ms2 =>
  congr 1
  funext s
  have hs := h U s
  dsimp only at hs
  rw [h1, h2] at hs
  exact hs

/-- Bourbaki-Zorn lemma for a family of subsets closed under chain unions and admitting
    minimal strict extensions (no element strictly between `A` and `step A`). -/
private theorem zorn_minimal_step {α : Type u} (P : (α → Prop) → Prop) (S₀ : α → Prop)
    (hS₀ : P S₀)
    (hchain : ∀ C : (α → Prop) → Prop, (∃ A, C A) →
      (∀ A, C A → P A) →
      (∀ A B, C A → C B → (∀ x, A x → B x) ∨ (∀ x, B x → A x)) →
      P (fun x => ∃ A, C A ∧ A x))
    (step : (α → Prop) → (α → Prop))
    (hstep_P : ∀ A, P A → P (step A))
    (hstep_sub : ∀ A, P A → ∀ x, A x → step A x)
    (hstep_min : ∀ A B, P A → P B → (∀ x, A x → B x) → (∀ x, B x → step A x) →
      (∀ x, B x → A x) ∨ (∀ x, step A x → B x)) :
    ∃ M : α → Prop, P M ∧ (∀ x, S₀ x → M x) ∧ ∀ x, step M x → M x := by
  let IsTower : ((α → Prop) → Prop) → Prop := fun T =>
    T S₀ ∧
    (∀ A, T A → T (step A)) ∧
    (∀ C : (α → Prop) → Prop, (∃ A, C A) → (∀ A, C A → T A) →
      (∀ A B, C A → C B → (∀ x, A x → B x) ∨ (∀ x, B x → A x)) →
      T (fun x => ∃ A, C A ∧ A x))
  let T₀ : (α → Prop) → Prop := fun A => ∀ T, IsTower T → T A
  have hT₀_tower : IsTower T₀ := ⟨
    fun T hT => hT.1,
    fun A hA T hT => hT.2.1 A (hA T hT),
    fun C hne hCT hch T hT => hT.2.2 C hne (fun A hA => hCT A hA T hT) hch⟩
  have hT₀_P : ∀ A, T₀ A → P A ∧ (∀ x, S₀ x → A x) := fun A hA =>
    hA (fun B => P B ∧ ∀ x, S₀ x → B x)
      ⟨⟨hS₀, fun _ h => h⟩,
       fun B ⟨hPB, hSB⟩ => ⟨hstep_P B hPB, fun x hx => hstep_sub B hPB x (hSB x hx)⟩,
       fun C ⟨A₀, hA₀⟩ hC hch =>
         ⟨hchain C ⟨A₀, hA₀⟩ (fun B hB => (hC B hB).1) hch,
          fun x hx => ⟨A₀, hA₀, (hC A₀ hA₀).2 x hx⟩⟩⟩
  let Comp : (α → Prop) → Prop := fun C => T₀ C ∧ ∀ A, T₀ A → (∀ x, A x → C x) ∨ (∀ x, C x → A x)
  have hComp_step : ∀ C, Comp C → Comp (step C) := fun C ⟨hTC, hCcomp⟩ => by
    refine ⟨hT₀_tower.2.1 C hTC, fun A hTA => ?_⟩
    have hU : ∀ B, T₀ B → (∀ x, B x → C x) ∨ (∀ x, step C x → B x) := fun B hTB =>
      hTB (fun B => T₀ B ∧ ((∀ x, B x → C x) ∨ (∀ x, step C x → B x)))
        ⟨⟨hT₀_tower.1, Or.inl (hT₀_P C hTC).2⟩,
         fun D ⟨hTD, hDU⟩ => ⟨hT₀_tower.2.1 D hTD, by
           rcases hDU with hDC | hCD
           · rcases hCcomp (step D) (hT₀_tower.2.1 D hTD) with h1 | h2
             · exact Or.inl h1
             · rcases hstep_min D C (hT₀_P D hTD).1 (hT₀_P C hTC).1 hDC h2 with hCD' | hstepDC
               · have hEq : D = C := funext fun x => propext ⟨hDC x, hCD' x⟩
                 rw [hEq]
                 exact Or.inr (fun _ h => h)
               · exact Or.inl hstepDC
           · exact Or.inr (fun x hx => hstep_sub D (hT₀_P D hTD).1 x (hCD x hx))⟩,
         fun K ⟨B₀, hB₀⟩ hK hch =>
           ⟨hT₀_tower.2.2 K ⟨B₀, hB₀⟩ (fun B hB => (hK B hB).1) hch, by
             by_cases hall : ∀ B, K B → ∀ x, B x → C x
             · exact Or.inl (fun x ⟨B, hKB, hBx⟩ => hall B hKB x hBx)
             · have hex : ∃ B, K B ∧ ¬ (∀ x, B x → C x) :=
                 Classical.byContradiction fun h => hall (fun B hKB =>
                   Classical.byContradiction fun hn => h ⟨B, hKB, hn⟩)
               rcases hex with ⟨B, hKB, hnot⟩
               rcases (hK B hKB).2 with hBC | hstepCB
               · exact False.elim (hnot hBC)
               · exact Or.inr (fun x hx => ⟨B, hKB, hstepCB x hx⟩)⟩⟩
        |>.2
    rcases hU A hTA with hAC | hstepCA
    · exact Or.inl (fun x hx => hstep_sub C (hT₀_P C hTC).1 x (hAC x hx))
    · exact Or.inr hstepCA
  have hT₀_comp : ∀ C, T₀ C → Comp C := fun C hTC =>
    hTC Comp
      ⟨⟨hT₀_tower.1, fun A hTA => Or.inr (hT₀_P A hTA).2⟩,
       hComp_step,
       fun K ⟨B₀, hB₀⟩ hK hch =>
         ⟨hT₀_tower.2.2 K ⟨B₀, hB₀⟩ (fun B hB => (hK B hB).1) hch, fun A hTA => by
           by_cases hall : ∀ B, K B → ∀ x, B x → A x
           · exact Or.inr (fun x ⟨B, hKB, hBx⟩ => hall B hKB x hBx)
           · have hex : ∃ B, K B ∧ ¬ (∀ x, B x → A x) :=
               Classical.byContradiction fun h => hall (fun B hKB =>
                 Classical.byContradiction fun hn => h ⟨B, hKB, hn⟩)
             rcases hex with ⟨B, hKB, hnot⟩
             rcases (hK B hKB).2 A hTA with hAB | hBA
             · exact Or.inl (fun x hx => ⟨B, hKB, hAB x hx⟩)
             · exact False.elim (hnot hBA)⟩⟩
  let M : α → Prop := fun x => ∃ A, T₀ A ∧ A x
  have hTM : T₀ M := hT₀_tower.2.2 T₀ ⟨S₀, hT₀_tower.1⟩ (fun _ h => h)
    (fun A B hA hB => (hT₀_comp B hB).2 A hA)
  have hTstepM : T₀ (step M) := hT₀_tower.2.1 M hTM
  exact ⟨M, (hT₀_P M hTM).1, (hT₀_P M hTM).2, fun x hx => ⟨step M, hTstepM, hx⟩⟩

/-- Every `K`-linear map from a subspace (via an injective linear map `ι`) into any `K`-vector space
    extends to the ambient `K`-vector space. -/
private theorem klin_extend {K : Type u} {KF : KField K} {A B F : KVec KF}
    (ι : KLin A B) (hι : ∀ a₁ a₂, ι.toFun a₁ = ι.toFun a₂ → a₁ = a₂)
    (f : KLin A F) :
    ∃ g : KLin B F, ∀ a, g.toFun (ι.toFun a) = f.toFun a := by
  let Valid : (B.Carrier × F.Carrier → Prop) → Prop := fun G =>
    (∀ x y₁ y₂, G (x, y₁) → G (x, y₂) → y₁ = y₂) ∧
    G (B.zero, F.zero) ∧
    (∀ x₁ y₁ x₂ y₂, G (x₁, y₁) → G (x₂, y₂) → G (B.add x₁ x₂, F.add y₁ y₂)) ∧
    (∀ c x y, G (x, y) → G (B.smul c x, F.smul c y)) ∧
    (∀ a, G (ι.toFun a, f.toFun a))
  let S₀ : B.Carrier × F.Carrier → Prop := fun p => ∃ a, p.1 = ι.toFun a ∧ p.2 = f.toFun a
  have hS₀ : Valid S₀ := ⟨
    fun _ _ _ ⟨a₁, h1, h1'⟩ ⟨a₂, h2, h2'⟩ => by
      dsimp only at h1 h1' h2 h2'
      have ha : a₁ = a₂ := hι a₁ a₂ (Eq.trans h1.symm h2)
      rw [h1', h2', ha],
    ⟨A.zero, (klin_map_zero ι).symm, (klin_map_zero f).symm⟩,
    fun _ _ _ _ ⟨a₁, h1, h1'⟩ ⟨a₂, h2, h2'⟩ => by
      dsimp only at h1 h1' h2 h2'
      exact ⟨A.add a₁ a₂, by dsimp only; rw [ι.map_add, h1, h2], by dsimp only; rw [f.map_add, h1', h2']⟩,
    fun c _ _ ⟨a, h1, h1'⟩ => by
      dsimp only at h1 h1'
      exact ⟨A.smul c a, by dsimp only; rw [ι.map_smul, h1], by dsimp only; rw [f.map_smul, h1']⟩,
    fun a => ⟨a, rfl, rfl⟩⟩
  have hchain : ∀ C : (B.Carrier × F.Carrier → Prop) → Prop, (∃ G, C G) →
      (∀ G, C G → Valid G) →
      (∀ G₁ G₂, C G₁ → C G₂ → (∀ p, G₁ p → G₂ p) ∨ (∀ p, G₂ p → G₁ p)) →
      Valid (fun p => ∃ G, C G ∧ G p) := fun C ⟨G₀, hG₀⟩ hV hch => ⟨
    fun x y₁ y₂ ⟨G₁, hC₁, h1⟩ ⟨G₂, hC₂, h2⟩ => by
      rcases hch G₁ G₂ hC₁ hC₂ with h12 | h21
      · exact (hV G₂ hC₂).1 x y₁ y₂ (h12 _ h1) h2
      · exact (hV G₁ hC₁).1 x y₁ y₂ h1 (h21 _ h2),
    ⟨G₀, hG₀, (hV G₀ hG₀).2.1⟩,
    fun x₁ y₁ x₂ y₂ ⟨G₁, hC₁, h1⟩ ⟨G₂, hC₂, h2⟩ => by
      rcases hch G₁ G₂ hC₁ hC₂ with h12 | h21
      · exact ⟨G₂, hC₂, (hV G₂ hC₂).2.2.1 _ _ _ _ (h12 _ h1) h2⟩
      · exact ⟨G₁, hC₁, (hV G₁ hC₁).2.2.1 _ _ _ _ h1 (h21 _ h2)⟩,
    fun c x y ⟨G, hCG, hG⟩ => ⟨G, hCG, (hV G hCG).2.2.2.1 c x y hG⟩,
    fun a => ⟨G₀, hG₀, (hV G₀ hG₀).2.2.2.2 a⟩⟩
  let extBy : (B.Carrier × F.Carrier → Prop) → B.Carrier → (B.Carrier × F.Carrier → Prop) :=
    fun G b p => ∃ c : K, ∃ x₀ : B.Carrier, p.1 = B.add x₀ (B.smul c b) ∧ G (x₀, p.2)
  let step : (B.Carrier × F.Carrier → Prop) → (B.Carrier × F.Carrier → Prop) := fun G p =>
    (∃ hex : ∃ b : B.Carrier, ¬ ∃ y : F.Carrier, G (b, y), extBy G (Classical.choose hex) p) ∨
    ((¬ ∃ b : B.Carrier, ¬ ∃ y : F.Carrier, G (b, y)) ∧ G p)
  have hG_neg : ∀ G, Valid G → ∀ x y, G (x, y) → G (B.neg x, F.neg y) := fun G hVG x y hG => by
    have h1 := hVG.2.2.2.1 (KF.neg KF.one) x y hG
    rw [kvec_neg_smul, B.one_smul, kvec_neg_smul, F.one_smul] at h1
    exact h1
  have hstep_pos : ∀ G (hex : ∃ b : B.Carrier, ¬ ∃ y : F.Carrier, G (b, y)) p,
      step G p ↔ extBy G (Classical.choose hex) p := fun G hex p =>
    ⟨fun h => h.elim (fun ⟨_, he⟩ => he) (fun ⟨hno, _⟩ => False.elim (hno hex)),
     fun he => Or.inl ⟨hex, he⟩⟩
  have hstep_neg : ∀ G (hno : ¬ ∃ b : B.Carrier, ¬ ∃ y : F.Carrier, G (b, y)) p,
      step G p ↔ G p := fun G hno p =>
    ⟨fun h => h.elim (fun ⟨hex, _⟩ => False.elim (hno hex)) (fun ⟨_, hg⟩ => hg),
     fun hg => Or.inr ⟨hno, hg⟩⟩
  have hstep_P : ∀ G, Valid G → Valid (step G) := fun G hVG => by
    by_cases hex : ∃ b : B.Carrier, ¬ ∃ y : F.Carrier, G (b, y)
    · let b := Classical.choose hex
      have hb : ¬ ∃ y : F.Carrier, G (b, y) := Classical.choose_spec hex
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro x y₁ y₂ hp₁ hp₂
        rcases (hstep_pos G hex (x, y₁)).mp hp₁ with ⟨c₁, x₁, hx₁, hG₁⟩
        rcases (hstep_pos G hex (x, y₂)).mp hp₂ with ⟨c₂, x₂, hx₂, hG₂⟩
        dsimp only at hx₁ hx₂ hG₁ hG₂
        have hdiff : B.add x₁ (B.neg x₂) = B.smul (KF.add c₂ (KF.neg c₁)) b := by
          have h0 : B.add x₁ (B.smul c₁ b) = B.add x₂ (B.smul c₂ b) := Eq.trans hx₁.symm hx₂
          have h1 := congrArg (fun z => B.add z (B.add (B.neg x₂) (B.neg (B.smul c₁ b)))) h0
          have hL : B.add (B.add x₁ (B.smul c₁ b)) (B.add (B.neg x₂) (B.neg (B.smul c₁ b))) =
              B.add x₁ (B.neg x₂) := by
            rw [B.add_assoc, ← B.add_assoc (B.smul c₁ b), B.add_comm (B.smul c₁ b) (B.neg x₂),
                B.add_assoc (B.neg x₂), kvec_add_right_neg, kvec_add_zero]
          have hR : B.add (B.add x₂ (B.smul c₂ b)) (B.add (B.neg x₂) (B.neg (B.smul c₁ b))) =
              B.smul (KF.add c₂ (KF.neg c₁)) b := by
            rw [B.add_assoc, ← B.add_assoc (B.smul c₂ b), B.add_comm (B.smul c₂ b) (B.neg x₂),
                B.add_assoc (B.neg x₂), ← B.add_assoc x₂ (B.neg x₂), kvec_add_right_neg, B.zero_add,
                ← kvec_neg_smul, ← B.add_smul]
          rw [hL, hR] at h1
          exact h1
        have hceq : c₂ = c₁ := by
          apply kfield_sub_eq_zero KF
          exact Classical.byContradiction fun hne => by
            have hGdiff : G (B.add x₁ (B.neg x₂), F.add y₁ (F.neg y₂)) :=
              hVG.2.2.1 _ _ _ _ hG₁ (hG_neg G hVG _ _ hG₂)
            rw [hdiff] at hGdiff
            have hGb := hVG.2.2.2.1 (KF.inv (KF.add c₂ (KF.neg c₁))) _ _ hGdiff
            rw [← B.mul_smul, kfield_inv_mul_cancel KF _ hne, B.one_smul] at hGb
            exact hb ⟨_, hGb⟩
        rw [hceq] at hx₂
        have hx12 : x₁ = x₂ := by
          have h0 : B.add x₁ (B.smul c₁ b) = B.add x₂ (B.smul c₁ b) := Eq.trans hx₁.symm hx₂
          have h1 := congrArg (fun z => B.add z (B.neg (B.smul c₁ b))) h0
          rw [B.add_assoc, B.add_assoc, kvec_add_right_neg, kvec_add_zero, kvec_add_zero] at h1
          exact h1
        rw [hx12] at hG₁
        exact hVG.1 x₂ y₁ y₂ hG₁ hG₂
      · exact (hstep_pos G hex _).mpr ⟨KF.zero, B.zero, by dsimp only; rw [kvec_zero_smul, B.zero_add], hVG.2.1⟩
      · intro x₁ y₁ x₂ y₂ hp₁ hp₂
        rcases (hstep_pos G hex (x₁, y₁)).mp hp₁ with ⟨c₁, u₁, hu₁, hG₁⟩
        rcases (hstep_pos G hex (x₂, y₂)).mp hp₂ with ⟨c₂, u₂, hu₂, hG₂⟩
        dsimp only at hu₁ hu₂ hG₁ hG₂
        refine (hstep_pos G hex _).mpr ⟨KF.add c₁ c₂, B.add u₁ u₂, ?_, hVG.2.2.1 _ _ _ _ hG₁ hG₂⟩
        dsimp only
        rw [hu₁, hu₂, B.add_smul, B.add_assoc, ← B.add_assoc (B.smul c₁ b),
            B.add_comm (B.smul c₁ b) u₂, B.add_assoc u₂, ← B.add_assoc u₁ u₂]
      · intro a x y hp
        rcases (hstep_pos G hex (x, y)).mp hp with ⟨c, u, hu, hGu⟩
        dsimp only at hu hGu
        refine (hstep_pos G hex _).mpr ⟨KF.mul a c, B.smul a u, ?_, hVG.2.2.2.1 a u y hGu⟩
        dsimp only
        rw [hu, B.smul_add, B.mul_smul]
      · intro a
        exact (hstep_pos G hex _).mpr
          ⟨KF.zero, ι.toFun a, by dsimp only; rw [kvec_zero_smul, kvec_add_zero], hVG.2.2.2.2 a⟩
    · exact ⟨
        fun x y₁ y₂ h1 h2 => hVG.1 x y₁ y₂ ((hstep_neg G hex _).mp h1) ((hstep_neg G hex _).mp h2),
        (hstep_neg G hex _).mpr hVG.2.1,
        fun x₁ y₁ x₂ y₂ h1 h2 => (hstep_neg G hex _).mpr
          (hVG.2.2.1 _ _ _ _ ((hstep_neg G hex _).mp h1) ((hstep_neg G hex _).mp h2)),
        fun c x y h => (hstep_neg G hex _).mpr (hVG.2.2.2.1 c x y ((hstep_neg G hex _).mp h)),
        fun a => (hstep_neg G hex _).mpr (hVG.2.2.2.2 a)⟩
  have hstep_sub : ∀ G, Valid G → ∀ p, G p → step G p := fun G _ p hp => by
    by_cases hex : ∃ b : B.Carrier, ¬ ∃ y : F.Carrier, G (b, y)
    · exact (hstep_pos G hex p).mpr ⟨KF.zero, p.1, by rw [kvec_zero_smul, kvec_add_zero], hp⟩
    · exact (hstep_neg G hex p).mpr hp
  have hstep_min : ∀ G H, Valid G → Valid H → (∀ p, G p → H p) → (∀ p, H p → step G p) →
      (∀ p, H p → G p) ∨ (∀ p, step G p → H p) := fun G H _ hVH hGH hHstep => by
    by_cases hall : ∀ p, H p → G p
    · exact Or.inl hall
    · right
      by_cases hex : ∃ b : B.Carrier, ¬ ∃ y : F.Carrier, G (b, y)
      · let b := Classical.choose hex
        have hexp : ∃ p, H p ∧ ¬ G p := Classical.byContradiction fun h =>
          hall (fun p hp => Classical.byContradiction fun hng => h ⟨p, hp, hng⟩)
        rcases hexp with ⟨⟨x, y⟩, hHp, hnotG⟩
        rcases (hstep_pos G hex (x, y)).mp (hHstep (x, y) hHp) with ⟨c, x₀, hx, hGx₀⟩
        dsimp only at hx hGx₀
        have hcne : c ≠ KF.zero := fun hc => by
          rw [hc, kvec_zero_smul, kvec_add_zero] at hx
          rw [hx] at hnotG
          exact hnotG hGx₀
        have hHx₀ : H (x₀, y) := hGH (x₀, y) hGx₀
        have hHcb : H (B.smul c b, F.zero) := by
          have h1 := hVH.2.2.1 _ _ _ _ hHp (hG_neg H hVH _ _ hHx₀)
          rw [hx, B.add_comm x₀, B.add_assoc, kvec_add_right_neg, kvec_add_zero,
              kvec_add_right_neg] at h1
          exact h1
        have hHb : H (b, F.zero) := by
          have h1 := hVH.2.2.2.1 (KF.inv c) _ _ hHcb
          rw [← B.mul_smul, kfield_inv_mul_cancel KF c hcne, B.one_smul, kvec_smul_zero] at h1
          exact h1
        intro ⟨x', y'⟩ hp'
        rcases (hstep_pos G hex (x', y')).mp hp' with ⟨d, u₀, hx', hGu₀⟩
        dsimp only at hx' hGu₀
        have h1 := hVH.2.2.1 _ _ _ _ (hGH _ hGu₀) (hVH.2.2.2.1 d _ _ hHb)
        rw [kvec_smul_zero, kvec_add_zero, ← hx'] at h1
        exact h1
      · exact False.elim (hall (fun p hp => (hstep_neg G hex p).mp (hHstep p hp)))
  rcases zorn_minimal_step Valid S₀ hS₀ hchain step hstep_P hstep_sub hstep_min with
    ⟨M, hVM, _, hMmax⟩
  have hMtot : ∀ b : B.Carrier, ∃ y : F.Carrier, M (b, y) := fun b =>
    Classical.byContradiction fun hnot => by
      have hex : ∃ b' : B.Carrier, ¬ ∃ y : F.Carrier, M (b', y) := ⟨b, hnot⟩
      let b' := Classical.choose hex
      have hb' : ¬ ∃ y : F.Carrier, M (b', y) := Classical.choose_spec hex
      have hstepb' : step M (b', F.zero) :=
        (hstep_pos M hex (b', F.zero)).mpr
          ⟨KF.one, B.zero, by dsimp only; rw [B.zero_add, B.one_smul], hVM.2.1⟩
      exact hb' ⟨F.zero, hMmax (b', F.zero) hstepb'⟩
  refine ⟨{
    toFun := fun b => Classical.choose (hMtot b)
    map_add := fun x y => by
      have hx := Classical.choose_spec (hMtot x)
      have hy := Classical.choose_spec (hMtot y)
      have hxy := Classical.choose_spec (hMtot (B.add x y))
      exact hVM.1 (B.add x y) _ _ hxy (hVM.2.2.1 _ _ _ _ hx hy)
    map_smul := fun c x => by
      have hx := Classical.choose_spec (hMtot x)
      have hcx := Classical.choose_spec (hMtot (B.smul c x))
      exact hVM.1 (B.smul c x) _ _ hcx (hVM.2.2.2.1 c _ _ hx)
  }, fun a => hVM.1 (ι.toFun a) _ _ (Classical.choose_spec (hMtot (ι.toFun a))) (hVM.2.2.2.2 a)⟩

-- ============================================================================
-- 2. Stalk Vector Space Structure and Exactness of `GermRel`
-- ============================================================================

private theorem germRel_refl {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    (F : Shv KF T) (x : X) (g : GermRaw F x) : GermRel F x g g :=
  ⟨g.openSet, g.mem, fun _ h => h, fun _ h => h, rfl⟩

private theorem germRel_symm {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    (F : Shv KF T) (x : X) {g₁ g₂ : GermRaw F x} (h : GermRel F x g₁ g₂) : GermRel F x g₂ g₁ := by
  rcases h with ⟨W, hx, h₁, h₂, heq⟩
  exact ⟨W, hx, h₂, h₁, heq.symm⟩

private theorem germRel_trans {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    (F : Shv KF T) (x : X) {g₁ g₂ g₃ : GermRaw F x}
    (h12 : GermRel F x g₁ g₂) (h23 : GermRel F x g₂ g₃) : GermRel F x g₁ g₃ := by
  rcases h12 with ⟨W₁, hx₁, h₁, h₂, heq12⟩
  rcases h23 with ⟨W₂, hx₂, h₂', h₃, heq23⟩
  refine ⟨openInter W₁ W₂, ⟨hx₁, hx₂⟩, fun y hy => h₁ y hy.1, fun y hy => h₃ y hy.2, ?_⟩
  rw [← F.res_comp (W := openInter W₁ W₂) h₁ (fun _ hy => hy.1), heq12, F.res_comp,
      ← F.res_comp (W := openInter W₁ W₂) h₂' (fun _ hy => hy.2), heq23, F.res_comp]

private theorem germRel_exact {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    (F : Shv KF T) (x : X) {g₁ g₂ : GermRaw F x}
    (h : (Quot.mk (GermRel F x) g₁ : Stalk F x) = Quot.mk _ g₂) : GermRel F x g₁ g₂ := by
  let P : Stalk F x → Prop := Quot.lift (GermRel F x g₁)
    (fun _ _ hab => propext ⟨fun h1 => germRel_trans F x h1 hab,
                             fun h2 => germRel_trans F x h2 (germRel_symm F x hab)⟩)
  have hp : P (Quot.mk _ g₁) := germRel_refl F x g₁
  rw [h] at hp
  exact hp

private def stalkAdd {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    (F : Shv KF T) (x : X) : Stalk F x → Stalk F x → Stalk F x :=
  Quot.lift
    (fun g₁ => Quot.lift
      (fun g₂ => Quot.mk _ ⟨openInter g₁.openSet g₂.openSet, ⟨g₁.mem, g₂.mem⟩,
        (F.sec (openInter g₁.openSet g₂.openSet)).add
          ((F.res (V := openInter g₁.openSet g₂.openSet) (fun _ h => h.1)).toFun g₁.val)
          ((F.res (V := openInter g₁.openSet g₂.openSet) (fun _ h => h.2)).toFun g₂.val)⟩)
      (fun g₂ g₂' ⟨W, hxW, h₂, h₂', heq⟩ => Quot.sound
        ⟨openInter g₁.openSet W, ⟨g₁.mem, hxW⟩,
         fun y hy => ⟨hy.1, h₂ y hy.2⟩,
         fun y hy => ⟨hy.1, h₂' y hy.2⟩, by
           dsimp only
           erw [(F.res _).map_add, (F.res _).map_add, F.res_comp, F.res_comp, F.res_comp, F.res_comp]
           congr 1
           rw [← F.res_comp (W := openInter g₁.openSet W) h₂ (fun _ hy => hy.2), heq, F.res_comp]⟩))
    (fun g₁ g₁' ⟨W, hxW, h₁, h₁', heq⟩ => funext fun q₂ => by
      induction q₂ using Quot.ind with | _ g₂ =>
      exact Quot.sound
        ⟨openInter W g₂.openSet, ⟨hxW, g₂.mem⟩,
         fun y hy => ⟨h₁ y hy.1, hy.2⟩,
         fun y hy => ⟨h₁' y hy.1, hy.2⟩, by
           dsimp only
           erw [(F.res _).map_add, (F.res _).map_add, F.res_comp, F.res_comp, F.res_comp, F.res_comp]
           congr 1
           rw [← F.res_comp (W := openInter W g₂.openSet) h₁ (fun _ hy => hy.1), heq, F.res_comp]⟩)

private def stalkNeg {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    (F : Shv KF T) (x : X) : Stalk F x → Stalk F x :=
  Quot.lift
    (fun g => Quot.mk _ ⟨g.openSet, g.mem, (F.sec g.openSet).neg g.val⟩)
    (fun g₁ g₂ ⟨W, hxW, h₁, h₂, heq⟩ => Quot.sound
      ⟨W, hxW, h₁, h₂, by rw [klin_map_neg, klin_map_neg, heq]⟩)

private def stalkSmul {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    (F : Shv KF T) (x : X) (c : K) : Stalk F x → Stalk F x :=
  Quot.lift
    (fun g => Quot.mk _ ⟨g.openSet, g.mem, (F.sec g.openSet).smul c g.val⟩)
    (fun g₁ g₂ ⟨W, hxW, h₁, h₂, heq⟩ => Quot.sound
      ⟨W, hxW, h₁, h₂, by rw [(F.res h₁).map_smul, (F.res h₂).map_smul, heq]⟩)

private abbrev StalkVec {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    (F : Shv KF T) (x : X) : KVec KF where
  Carrier := Stalk F x
  zero := stalkZero F x
  add := stalkAdd F x
  neg := stalkNeg F x
  smul := stalkSmul F x
  add_assoc := fun a b c => by
    induction a using Quot.ind with | _ g₁ =>
    induction b using Quot.ind with | _ g₂ =>
    induction c using Quot.ind with | _ g₃ =>
    apply Quot.sound
    refine ⟨openInter (openInter g₁.openSet g₂.openSet) g₃.openSet, ⟨⟨g₁.mem, g₂.mem⟩, g₃.mem⟩,
      fun _ h => h, fun _ h => ⟨h.1.1, ⟨h.1.2, h.2⟩⟩, ?_⟩
    dsimp only [stalkAdd]; erw [F.res_id, (F.res _).map_add, (F.res _).map_add, (F.res _).map_add,
        (F.res _).map_add, F.res_comp, F.res_comp, F.res_comp, F.res_comp, F.res_comp, F.res_comp, F.res_comp]
    exact (F.sec _).add_assoc _ _ _
  zero_add := fun a => by
    induction a using Quot.ind with | _ g =>
    apply Quot.sound
    refine ⟨g.openSet, g.mem, fun _ h => ⟨trivial, h⟩, fun _ h => h, ?_⟩
    dsimp only [stalkAdd, stalkZero]; erw [(F.res _).map_add, F.res_comp, F.res_comp, klin_map_zero, F.res_id, (F.sec _).zero_add]
  add_comm := fun a b => by
    induction a using Quot.ind with | _ g₁ =>
    induction b using Quot.ind with | _ g₂ =>
    apply Quot.sound
    refine ⟨openInter g₁.openSet g₂.openSet, ⟨g₁.mem, g₂.mem⟩,
      fun _ h => h, fun _ h => ⟨h.2, h.1⟩, ?_⟩
    dsimp only [stalkAdd]; erw [F.res_id, (F.res _).map_add, F.res_comp, F.res_comp]
    exact (F.sec _).add_comm _ _
  add_left_neg := fun a => by
    induction a using Quot.ind with | _ g =>
    apply Quot.sound
    refine ⟨g.openSet, g.mem, fun _ h => ⟨h, h⟩, fun _ _ => trivial, ?_⟩
    dsimp only [stalkAdd, stalkNeg, stalkZero]; erw [(F.res _).map_add, F.res_comp, F.res_comp, F.res_id, F.res_id, klin_map_zero,
        (F.sec _).add_left_neg]
  one_smul := fun a => by
    induction a using Quot.ind with | _ g =>
    apply Quot.sound
    exact ⟨g.openSet, g.mem, fun _ h => h, fun _ h => h, by rw [F.res_id, F.res_id, (F.sec _).one_smul]⟩
  mul_smul := fun c d a => by
    induction a using Quot.ind with | _ g =>
    apply Quot.sound
    exact ⟨g.openSet, g.mem, fun _ h => h, fun _ h => h, by rw [F.res_id, F.res_id, (F.sec _).mul_smul]⟩
  smul_add := fun c a b => by
    induction a using Quot.ind with | _ g₁ =>
    induction b using Quot.ind with | _ g₂ =>
    apply Quot.sound
    refine ⟨openInter g₁.openSet g₂.openSet, ⟨g₁.mem, g₂.mem⟩, fun _ h => h, fun _ h => h, ?_⟩
    rw [F.res_id, F.res_id, (F.res _).map_smul, (F.res _).map_smul, (F.sec _).smul_add]
  add_smul := fun c d a => by
    induction a using Quot.ind with | _ g =>
    apply Quot.sound
    refine ⟨g.openSet, g.mem, fun _ h => h, fun _ h => ⟨h, h⟩, ?_⟩
    dsimp only [stalkAdd, stalkSmul]; erw [F.res_id, (F.res _).map_add, F.res_comp, F.res_comp, F.res_id, F.res_id, (F.sec _).add_smul]

private def stalkLinMap {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    {F G : Shv KF T} (φ : ShvHom F G) (x : X) : KLin (StalkVec F x) (StalkVec G x) where
  toFun := stalkMap φ x
  map_add := fun a b => by
    induction a using Quot.ind with | _ g₁ =>
    induction b using Quot.ind with | _ g₂ =>
    apply Quot.sound
    refine ⟨openInter g₁.openSet g₂.openSet, ⟨g₁.mem, g₂.mem⟩, fun _ h => h, fun _ h => h, ?_⟩
    rw [G.res_id, G.res_id, (φ.app _).map_add, φ.naturality, φ.naturality]
  map_smul := fun c a => by
    induction a using Quot.ind with | _ g =>
    apply Quot.sound
    refine ⟨g.openSet, g.mem, fun _ h => h, fun _ h => h, ?_⟩
    rw [G.res_id, G.res_id, (φ.app _).map_smul]

private theorem stalkMap_comp {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    {F G H : Shv KF T} (ψ : ShvHom G H) (φ : ShvHom F G) (x : X) (a : Stalk F x) :
    stalkMap (ShvHom.comp ψ φ) x a = stalkMap ψ x (stalkMap φ x a) := by
  induction a using Quot.ind with | _ g => rfl

-- ============================================================================
-- 3. Godement Sheaf `Godement0 F`: Flabby, Injective, Functorial, Exact
-- ============================================================================

private def Godement0 {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    (F : Shv KF T) : Shv KF T where
  sec := fun U => {
    Carrier := ∀ x : X, U.1 x → Stalk F x
    zero := fun x _ => stalkZero F x
    add := fun s t x hx => (StalkVec F x).add (s x hx) (t x hx)
    neg := fun s x hx => (StalkVec F x).neg (s x hx)
    smul := fun c s x hx => (StalkVec F x).smul c (s x hx)
    add_assoc := fun a b c => funext fun x => funext fun hx => (StalkVec F x).add_assoc _ _ _
    zero_add := fun a => funext fun x => funext fun hx => (StalkVec F x).zero_add _
    add_comm := fun a b => funext fun x => funext fun hx => (StalkVec F x).add_comm _ _
    add_left_neg := fun a => funext fun x => funext fun hx => (StalkVec F x).add_left_neg _
    one_smul := fun a => funext fun x => funext fun hx => (StalkVec F x).one_smul _
    mul_smul := fun c d a => funext fun x => funext fun hx => (StalkVec F x).mul_smul _ _ _
    smul_add := fun c a b => funext fun x => funext fun hx => (StalkVec F x).smul_add _ _ _
    add_smul := fun c d a => funext fun x => funext fun hx => (StalkVec F x).add_smul _ _ _
  }
  res := fun h => {
    toFun := fun s x hx => s x (h x hx)
    map_add := fun _ _ => rfl
    map_smul := fun _ _ => rfl
  }
  res_id := fun _ _ => rfl
  res_comp := fun _ _ _ => rfl
  locality := fun U I cov hcov s₁ s₂ h => funext fun x => funext fun hx => by
    rcases (hcov x).mp hx with ⟨i, hi⟩
    exact congrFun (congrFun (h i) x) hi
  gluing := fun U I cov hcov s h =>
    ⟨fun x hx =>
      let i := Classical.choose ((hcov x).mp hx)
      s i x (Classical.choose_spec ((hcov x).mp hx)),
     fun i => funext fun x => funext fun hx => by
       let j := Classical.choose ((hcov x).mp ((hcov x).mpr ⟨i, hx⟩))
       have hj : (cov j).1 x := Classical.choose_spec ((hcov x).mp ((hcov x).mpr ⟨i, hx⟩))
       exact congrFun (congrFun (h j i) x) ⟨hj, hx⟩⟩

private def godementUnit {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    (F : Shv KF T) : ShvHom F (Godement0 F) where
  app := fun U => {
    toFun := fun s x hx => Quot.mk _ ⟨U, hx, s⟩
    map_add := fun s t => funext fun x => funext fun hx => by
      apply Quot.sound
      refine ⟨U, hx, fun _ h => h, fun _ h => ⟨h, h⟩, ?_⟩
      dsimp only [StalkVec, stalkAdd]; erw [F.res_id, (F.res _).map_add, F.res_comp, F.res_comp, F.res_id, F.res_id]
    map_smul := fun c s => funext fun x => funext fun hx => by
      apply Quot.sound
      exact ⟨U, hx, fun _ h => h, fun _ h => h, rfl⟩
  }
  naturality := fun {U V} h s => funext fun x => funext fun hx =>
    Quot.sound ⟨V, hx, fun _ hy => hy, h, by rw [F.res_id]⟩

private def godementMap0 {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    {F G : Shv KF T} (φ : ShvHom F G) : ShvHom (Godement0 F) (Godement0 G) where
  app := fun _ => {
    toFun := fun s x hx => stalkMap φ x (s x hx)
    map_add := fun _ _ => funext fun x => funext fun _ => (stalkLinMap φ x).map_add _ _
    map_smul := fun _ _ => funext fun x => funext fun _ => (stalkLinMap φ x).map_smul _ _
  }
  naturality := fun _ _ => rfl

private theorem godementMap0_unit {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    {F G : Shv KF T} (φ : ShvHom F G) :
    ShvHom.comp (godementMap0 φ) (godementUnit F) = ShvHom.comp (godementUnit G) φ :=
  shvHom_ext fun _ _ => rfl

private theorem godementUnit_mono {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    (F : Shv KF T) : IsMonoShv (godementUnit F) := fun x a₁ a₂ h => by
  induction a₁ using Quot.ind with | _ g₁ =>
  induction a₂ using Quot.ind with | _ g₂ =>
  rcases germRel_exact (Godement0 F) x h with ⟨W, hxW, h₁, h₂, heq⟩
  have hst : (Quot.mk (GermRel F x) ⟨g₁.openSet, g₁.mem, g₁.val⟩ : Stalk F x) =
      Quot.mk _ ⟨g₂.openSet, g₂.mem, g₂.val⟩ := congrFun (congrFun heq x) hxW
  exact hst

private theorem godement0_flabby {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    (F : Shv KF T) : IsFlabby (Godement0 F) := fun U s => by
  refine ⟨fun x _ => @dite _ (U.1 x) (Classical.propDecidable _) (fun h => s x h) (fun _ => stalkZero F x),
    funext fun x => funext fun hx => ?_⟩
  change (@dite _ (U.1 x) (Classical.propDecidable _) (fun h => s x h) (fun _ => stalkZero F x)) = s x hx
  rw [dif_pos hx]

private theorem godement0_injective {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    (F : Shv KF T) : IsInjectiveShv (Godement0 F) := fun A B ι hι f => by
  let hfx : ∀ x : X, KLin (StalkVec A x) (StalkVec F x) := fun x => {
    toFun := Quot.lift
      (fun g => (f.app g.openSet).toFun g.val x g.mem)
      (fun g₁ g₂ ⟨W, hxW, h₁, h₂, heq⟩ => by
        have hn1 := congrFun (congrFun (f.naturality h₁ g₁.val) x) hxW
        have hn2 := congrFun (congrFun (f.naturality h₂ g₂.val) x) hxW
        exact Eq.trans hn1.symm (Eq.trans (congrFun (congrFun (congrArg (f.app W).toFun heq) x) hxW) hn2))
    map_add := fun a b => by
      induction a using Quot.ind with | _ g₁ =>
      induction b using Quot.ind with | _ g₂ =>
      change (f.app _).toFun _ x _ = _
      rw [(f.app _).map_add]
      have hn1 := congrFun (congrFun (f.naturality (V := openInter g₁.openSet g₂.openSet) (fun _ h => h.1) g₁.val) x) ⟨g₁.mem, g₂.mem⟩
      have hn2 := congrFun (congrFun (f.naturality (V := openInter g₁.openSet g₂.openSet) (fun _ h => h.2) g₂.val) x) ⟨g₁.mem, g₂.mem⟩
      exact congrArg₂ (StalkVec F x).add hn1 hn2
    map_smul := fun c a => by
      induction a using Quot.ind with | _ g =>
      change (f.app g.openSet).toFun ((A.sec g.openSet).smul c g.val) x g.mem = _
      rw [(f.app g.openSet).map_smul]
      rfl
  }
  have hex : ∀ x : X, ∃ g : KLin (StalkVec B x) (StalkVec F x),
      ∀ a, g.toFun (stalkMap ι x a) = (hfx x).toFun a :=
    fun x => klin_extend (stalkLinMap ι x) (hι x) (hfx x)
  let gx : ∀ x : X, KLin (StalkVec B x) (StalkVec F x) := fun x => Classical.choose (hex x)
  have hgx : ∀ x a, (gx x).toFun (stalkMap ι x a) = (hfx x).toFun a :=
    fun x => Classical.choose_spec (hex x)
  refine ⟨{
    app := fun U => {
      toFun := fun s x hx => (gx x).toFun (Quot.mk _ ⟨U, hx, s⟩)
      map_add := fun s t => funext fun x => funext fun hx => by
        have hsum : (Quot.mk (GermRel B x) ⟨U, hx, (B.sec U).add s t⟩ : Stalk B x) =
            (StalkVec B x).add (Quot.mk _ ⟨U, hx, s⟩) (Quot.mk _ ⟨U, hx, t⟩) := by
          apply Quot.sound
          refine ⟨U, hx, fun _ h => h, fun _ h => ⟨h, h⟩, ?_⟩
          dsimp only [StalkVec, stalkAdd]
          erw [B.res_id, (B.res _).map_add, B.res_comp, B.res_comp, B.res_id, B.res_id]
        exact Eq.trans (congrArg (gx x).toFun hsum) ((gx x).map_add _ _)
      map_smul := fun c s => funext fun x => funext fun hx =>
        (gx x).map_smul c (Quot.mk _ ⟨U, hx, s⟩)
    }
    naturality := fun {U V} h s => funext fun x => funext fun hx => by
      have hst : (Quot.mk (GermRel B x) ⟨V, hx, (B.res h).toFun s⟩ : Stalk B x) =
          Quot.mk _ ⟨U, h x hx, s⟩ :=
        Quot.sound ⟨V, hx, fun _ hy => hy, h, by rw [B.res_id]⟩
      exact congrArg (gx x).toFun hst
  }, shvHom_ext fun U s => funext fun x => funext fun hx => by
    exact hgx x (Quot.mk _ ⟨U, hx, s⟩)⟩

-- ============================================================================
-- 4. Sheaf Cokernel `CokerSheaf φ` and Iterated Functorial Godement Resolution
-- ============================================================================

private def CokerRel {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    {F G : Shv KF T} (φ : ShvHom F G) (x : X) (b₁ b₂ : Stalk G x) : Prop :=
  ∃ a : Stalk F x, stalkMap φ x a = (StalkVec G x).add b₁ ((StalkVec G x).neg b₂)

private theorem cokerRel_refl {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    {F G : Shv KF T} (φ : ShvHom F G) (x : X) (b : Stalk G x) : CokerRel φ x b b :=
  ⟨stalkZero F x, by change (stalkLinMap φ x).toFun (StalkVec F x).zero = _; rw [klin_map_zero (stalkLinMap φ x)]; exact (kvec_add_right_neg (StalkVec G x) b).symm⟩

private theorem cokerRel_symm {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    {F G : Shv KF T} (φ : ShvHom F G) (x : X) {b₁ b₂ : Stalk G x}
    (h : CokerRel φ x b₁ b₂) : CokerRel φ x b₂ b₁ := by
  rcases h with ⟨a, ha⟩
  refine ⟨(StalkVec F x).neg a, ?_⟩
  change (stalkLinMap φ x).toFun ((StalkVec F x).neg a) = _
  rw [klin_map_neg (stalkLinMap φ x), show (stalkLinMap φ x).toFun a = _ from ha,
      kvec_neg_add (StalkVec G x), kvec_neg_neg (StalkVec G x), (StalkVec G x).add_comm]

private theorem cokerRel_trans {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    {F G : Shv KF T} (φ : ShvHom F G) (x : X) {b₁ b₂ b₃ : Stalk G x}
    (h12 : CokerRel φ x b₁ b₂) (h23 : CokerRel φ x b₂ b₃) : CokerRel φ x b₁ b₃ := by
  rcases h12 with ⟨a₁, ha₁⟩
  rcases h23 with ⟨a₂, ha₂⟩
  refine ⟨(StalkVec F x).add a₁ a₂, ?_⟩
  change (stalkLinMap φ x).toFun ((StalkVec F x).add a₁ a₂) = _
  rw [(stalkLinMap φ x).map_add, show (stalkLinMap φ x).toFun a₁ = _ from ha₁,
      show (stalkLinMap φ x).toFun a₂ = _ from ha₂,
      (StalkVec G x).add_assoc, ← (StalkVec G x).add_assoc ((StalkVec G x).neg b₂),
      (StalkVec G x).add_left_neg, (StalkVec G x).zero_add]

private theorem cokerRel_exact {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    {F G : Shv KF T} (φ : ShvHom F G) (x : X) {b₁ b₂ : Stalk G x}
    (h : (Quot.mk (CokerRel φ x) b₁ : Quot (CokerRel φ x)) = Quot.mk _ b₂) : CokerRel φ x b₁ b₂ := by
  let P : Quot (CokerRel φ x) → Prop := Quot.lift (CokerRel φ x b₁)
    (fun _ _ hab => propext ⟨fun h1 => cokerRel_trans φ x h1 hab,
                             fun h2 => cokerRel_trans φ x h2 (cokerRel_symm φ x hab)⟩)
  have hp : P (Quot.mk _ b₁) := cokerRel_refl φ x b₁
  rw [h] at hp
  exact hp

private def CokerStalkVec {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    {F G : Shv KF T} (φ : ShvHom F G) (x : X) : KVec KF where
  Carrier := Quot (CokerRel φ x)
  zero := Quot.mk _ (stalkZero G x)
  add := Quot.lift
    (fun b₁ => Quot.lift
      (fun b₂ => Quot.mk _ ((StalkVec G x).add b₁ b₂))
      (fun b₂ b₂' ⟨a, ha⟩ => Quot.sound ⟨a, by
        rw [ha, kvec_neg_add (StalkVec G x), (StalkVec G x).add_assoc,
            ← (StalkVec G x).add_assoc b₂, (StalkVec G x).add_comm b₂ ((StalkVec G x).neg b₁),
            (StalkVec G x).add_assoc ((StalkVec G x).neg b₁),
            ← (StalkVec G x).add_assoc b₁ ((StalkVec G x).neg b₁),
            kvec_add_right_neg (StalkVec G x), (StalkVec G x).zero_add]⟩))
    (fun b₁ b₁' ⟨a, ha⟩ => funext fun q₂ => by
      induction q₂ using Quot.ind with | _ b₂ =>
      exact Quot.sound ⟨a, by
        rw [ha, kvec_neg_add (StalkVec G x), (StalkVec G x).add_assoc,
            ← (StalkVec G x).add_assoc b₂, (StalkVec G x).add_comm b₂ ((StalkVec G x).neg b₁'),
            (StalkVec G x).add_assoc ((StalkVec G x).neg b₁'),
            kvec_add_right_neg (StalkVec G x), kvec_add_zero (StalkVec G x)]⟩)
  neg := Quot.lift
    (fun b => Quot.mk _ ((StalkVec G x).neg b))
    (fun b₁ b₂ ⟨a, ha⟩ => Quot.sound ⟨(StalkVec F x).neg a, by
      change (stalkLinMap φ x).toFun ((StalkVec F x).neg a) = _
      rw [klin_map_neg (stalkLinMap φ x), show (stalkLinMap φ x).toFun a = _ from ha, kvec_neg_add (StalkVec G x)]⟩)
  smul := fun c => Quot.lift
    (fun b => Quot.mk _ ((StalkVec G x).smul c b))
    (fun b₁ b₂ ⟨a, ha⟩ => Quot.sound ⟨(StalkVec F x).smul c a, by
      change (stalkLinMap φ x).toFun ((StalkVec F x).smul c a) = _
      rw [(stalkLinMap φ x).map_smul, show (stalkLinMap φ x).toFun a = _ from ha,
          (StalkVec G x).smul_add, kvec_smul_neg (StalkVec G x)]⟩)
  add_assoc := fun a b c => by
    induction a using Quot.ind with | _ b₁ =>
    induction b using Quot.ind with | _ b₂ =>
    induction c using Quot.ind with | _ b₃ =>
    exact congrArg (Quot.mk _) ((StalkVec G x).add_assoc b₁ b₂ b₃)
  zero_add := fun a => by
    induction a using Quot.ind with | _ b =>
    exact congrArg (Quot.mk _) ((StalkVec G x).zero_add b)
  add_comm := fun a b => by
    induction a using Quot.ind with | _ b₁ =>
    induction b using Quot.ind with | _ b₂ =>
    exact congrArg (Quot.mk _) ((StalkVec G x).add_comm b₁ b₂)
  add_left_neg := fun a => by
    induction a using Quot.ind with | _ b =>
    exact congrArg (Quot.mk _) ((StalkVec G x).add_left_neg b)
  one_smul := fun a => by
    induction a using Quot.ind with | _ b =>
    exact congrArg (Quot.mk _) ((StalkVec G x).one_smul b)
  mul_smul := fun c d a => by
    induction a using Quot.ind with | _ b =>
    exact congrArg (Quot.mk _) ((StalkVec G x).mul_smul c d b)
  smul_add := fun c a b => by
    induction a using Quot.ind with | _ b₁ =>
    induction b using Quot.ind with | _ b₂ =>
    exact congrArg (Quot.mk _) ((StalkVec G x).smul_add c b₁ b₂)
  add_smul := fun c d a => by
    induction a using Quot.ind with | _ b =>
    exact congrArg (Quot.mk _) ((StalkVec G x).add_smul c d b)

private def IsLocRepCoker {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    {F G : Shv KF T} (φ : ShvHom F G) (U : OpenSet T)
    (s : ∀ x : X, U.1 x → (CokerStalkVec φ x).Carrier) : Prop :=
  ∀ x : X, U.1 x →
    ∃ (W : OpenSet T) (_hxW : W.1 x) (hWU : ∀ y, W.1 y → U.1 y) (t : (G.sec W).Carrier),
      ∀ (y : X) (hy : W.1 y), s y (hWU y hy) = Quot.mk _ (Quot.mk _ ⟨W, hy, t⟩)

private def CokerSec {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    {F G : Shv KF T} (φ : ShvHom F G) (U : OpenSet T) : KVec KF where
  Carrier := { s : ∀ x : X, U.1 x → (CokerStalkVec φ x).Carrier // IsLocRepCoker φ U s }
  zero := ⟨fun x _ => (CokerStalkVec φ x).zero, fun x hx =>
    ⟨U, hx, fun _ h => h, (G.sec U).zero, fun y hy => congrArg (Quot.mk _)
      (Quot.sound ⟨U, hy, fun _ _ => trivial, fun _ h => h, by rw [klin_map_zero, G.res_id]⟩)⟩⟩
  add := fun s t => ⟨fun x hx => (CokerStalkVec φ x).add (s.1 x hx) (t.1 x hx), fun x hx => by
    rcases s.2 x hx with ⟨W₁, hx₁, h₁, t₁, hs₁⟩
    rcases t.2 x hx with ⟨W₂, hx₂, h₂, t₂, ht₂⟩
    refine ⟨openInter W₁ W₂, ⟨hx₁, hx₂⟩, fun y hy => h₁ y hy.1,
      (G.sec (openInter W₁ W₂)).add ((G.res (V := openInter W₁ W₂) (fun _ h => h.1)).toFun t₁)
        ((G.res (V := openInter W₁ W₂) (fun _ h => h.2)).toFun t₂), fun y hy => ?_⟩
    change (CokerStalkVec φ y).add (s.1 y (h₁ y hy.1)) (t.1 y (h₂ y hy.2)) = _
    rw [hs₁ y hy.1, ht₂ y hy.2]
    rfl⟩
  neg := fun s => ⟨fun x hx => (CokerStalkVec φ x).neg (s.1 x hx), fun x hx => by
    rcases s.2 x hx with ⟨W, hxW, hWU, t, hs⟩
    refine ⟨W, hxW, hWU, (G.sec W).neg t, fun y hy => ?_⟩
    change (CokerStalkVec φ y).neg (s.1 y (hWU y hy)) = _
    rw [hs y hy]; rfl⟩
  smul := fun c s => ⟨fun x hx => (CokerStalkVec φ x).smul c (s.1 x hx), fun x hx => by
    rcases s.2 x hx with ⟨W, hxW, hWU, t, hs⟩
    refine ⟨W, hxW, hWU, (G.sec W).smul c t, fun y hy => ?_⟩
    change (CokerStalkVec φ y).smul c (s.1 y (hWU y hy)) = _
    rw [hs y hy]; rfl⟩
  add_assoc := fun a b c => Subtype.ext (funext fun x => funext fun hx => (CokerStalkVec φ x).add_assoc _ _ _)
  zero_add := fun a => Subtype.ext (funext fun x => funext fun hx => (CokerStalkVec φ x).zero_add _)
  add_comm := fun a b => Subtype.ext (funext fun x => funext fun hx => (CokerStalkVec φ x).add_comm _ _)
  add_left_neg := fun a => Subtype.ext (funext fun x => funext fun hx => (CokerStalkVec φ x).add_left_neg _)
  one_smul := fun a => Subtype.ext (funext fun x => funext fun hx => (CokerStalkVec φ x).one_smul _)
  mul_smul := fun c d a => Subtype.ext (funext fun x => funext fun hx => (CokerStalkVec φ x).mul_smul _ _ _)
  smul_add := fun c a b => Subtype.ext (funext fun x => funext fun hx => (CokerStalkVec φ x).smul_add _ _ _)
  add_smul := fun c d a => Subtype.ext (funext fun x => funext fun hx => (CokerStalkVec φ x).add_smul _ _ _)

private def CokerSheaf {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    {F G : Shv KF T} (φ : ShvHom F G) : Shv KF T where
  sec := CokerSec φ
  res := fun {U V} h => {
    toFun := fun s => ⟨fun x hx => s.1 x (h x hx), fun x hx => by
      rcases s.2 x (h x hx) with ⟨W, hxW, hWU, t, hs⟩
      refine ⟨openInter W V, ⟨hxW, hx⟩, fun _ hy => hy.2,
        (G.res (V := openInter W V) (fun _ hy => hy.1)).toFun t, fun y hy => ?_⟩
      exact Eq.trans (hs y hy.1) (congrArg (Quot.mk _)
        (Quot.sound ⟨openInter W V, hy, fun _ hz => hz.1, fun _ hz => hz, by rw [G.res_id]⟩))⟩
    map_add := fun _ _ => rfl
    map_smul := fun _ _ => rfl
  }
  res_id := fun _ _ => rfl
  res_comp := fun _ _ _ => rfl
  locality := fun U I cov hcov s₁ s₂ h => Subtype.ext (funext fun x => funext fun hx => by
    rcases (hcov x).mp hx with ⟨i, hi⟩
    exact congrFun (congrFun (congrArg Subtype.val (h i)) x) hi)
  gluing := fun U I cov hcov s h =>
    ⟨⟨fun x hx =>
        let i := Classical.choose ((hcov x).mp hx)
        (s i).1 x (Classical.choose_spec ((hcov x).mp hx)),
      fun x hx => by
        let i := Classical.choose ((hcov x).mp hx)
        have hi : (cov i).1 x := Classical.choose_spec ((hcov x).mp hx)
        rcases (s i).2 x hi with ⟨W, hxW, hWi, t, hsW⟩
        refine ⟨W, hxW, fun y hy => (hcov y).mpr ⟨i, hWi y hy⟩, t, fun y hy => ?_⟩
        let j := Classical.choose ((hcov y).mp ((hcov y).mpr ⟨i, hWi y hy⟩))
        have hj : (cov j).1 y := Classical.choose_spec ((hcov y).mp ((hcov y).mpr ⟨i, hWi y hy⟩))
        have hij := congrFun (congrFun (congrArg Subtype.val (h j i)) y) ⟨hj, hWi y hy⟩
        exact Eq.trans hij (hsW y hy)⟩,
     fun i => Subtype.ext (funext fun x => funext fun hx => by
       let j := Classical.choose ((hcov x).mp ((hcov x).mpr ⟨i, hx⟩))
       have hj : (cov j).1 x := Classical.choose_spec ((hcov x).mp ((hcov x).mpr ⟨i, hx⟩))
       exact congrFun (congrFun (congrArg Subtype.val (h j i)) x) ⟨hj, hx⟩)⟩

private def cokerProj {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    {F G : Shv KF T} (φ : ShvHom F G) : ShvHom G (CokerSheaf φ) where
  app := fun U => {
    toFun := fun t => ⟨fun x hx => Quot.mk _ (Quot.mk _ ⟨U, hx, t⟩),
      fun x hx => ⟨U, hx, fun _ h => h, t, fun _ _ => rfl⟩⟩
    map_add := fun s t => Subtype.ext (funext fun x => funext fun hx => by
      apply congrArg (Quot.mk _)
      apply Quot.sound
      refine ⟨U, hx, fun _ h => h, fun _ h => ⟨h, h⟩, ?_⟩
      dsimp only [StalkVec, stalkAdd]; erw [G.res_id, (G.res _).map_add, G.res_comp, G.res_comp, G.res_id, G.res_id])
    map_smul := fun c s => Subtype.ext (funext fun x => funext fun hx => rfl)
  }
  naturality := fun {U V} h s => Subtype.ext (funext fun x => funext fun hx =>
    congrArg (Quot.mk _) (Quot.sound ⟨V, hx, fun _ hy => hy, h, by rw [G.res_id]⟩))

private def cokerEvalStalk {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    {F G : Shv KF T} (φ : ShvHom F G) (x : X) :
    Stalk (CokerSheaf φ) x → (CokerStalkVec φ x).Carrier :=
  Quot.lift
    (fun g => g.val.1 x g.mem)
    (fun _ _ ⟨_, hxW, _, _, heq⟩ => congrFun (congrFun (congrArg Subtype.val heq) x) hxW)

private theorem cokerEvalStalk_inj {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    {F G : Shv KF T} (φ : ShvHom F G) (x : X) (q₁ q₂ : Stalk (CokerSheaf φ) x)
    (h : cokerEvalStalk φ x q₁ = cokerEvalStalk φ x q₂) : q₁ = q₂ := by
  induction q₁ using Quot.ind with | _ g₁ =>
  induction q₂ using Quot.ind with | _ g₂ =>
  rcases g₁.val.2 x g₁.mem with ⟨W₁, hx₁, h₁, t₁, hs₁⟩
  rcases g₂.val.2 x g₂.mem with ⟨W₂, hx₂, h₂, t₂, hs₂⟩
  have heq0 : (Quot.mk (CokerRel φ x) (Quot.mk _ ⟨W₁, hx₁, t₁⟩) : (CokerStalkVec φ x).Carrier) =
      Quot.mk _ (Quot.mk _ ⟨W₂, hx₂, t₂⟩) := by
    erw [← hs₁ x hx₁, ← hs₂ x hx₂]
    exact h
  rcases cokerRel_exact φ x heq0 with ⟨a, ha⟩
  induction a using Quot.ind with | _ ga =>
  rcases germRel_exact G x ha with ⟨W₃, hx₃, h3a, h3b, heq3⟩
  let W := openInter (openInter W₁ W₂) (openInter ga.openSet W₃)
  have hxW : W.1 x := ⟨⟨hx₁, hx₂⟩, ⟨ga.mem, hx₃⟩⟩
  apply Quot.sound
  refine ⟨W, hxW, fun y hy => h₁ y hy.1.1, fun y hy => h₂ y hy.1.2,
    Subtype.ext (funext fun y => funext fun hy => ?_)⟩
  change g₁.val.1 y (h₁ y hy.1.1) = g₂.val.1 y (h₂ y hy.1.2)
  rw [hs₁ y hy.1.1, hs₂ y hy.1.2]
  apply Quot.sound
  refine ⟨Quot.mk _ ⟨ga.openSet, hy.2.1, ga.val⟩, ?_⟩
  apply Quot.sound
  refine ⟨W, hy, fun z hz => hz.2.1, fun z hz => ⟨hz.1.1, hz.1.2⟩, ?_⟩
  have hW3 : ∀ z, W.1 z → W₃.1 z := fun z hz => hz.2.2
  have heqW := congrArg (G.res hW3).toFun heq3
  erw [G.res_comp, G.res_comp] at heqW
  exact heqW

private theorem cokerProj_epi {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    {F G : Shv KF T} (φ : ShvHom F G) : IsEpiShv (cokerProj φ) := fun x q => by
  induction q using Quot.ind with | _ g =>
  rcases g.val.2 x g.mem with ⟨W, hxW, hWU, t, hs⟩
  refine ⟨Quot.mk _ ⟨W, hxW, t⟩, cokerEvalStalk_inj φ x _ _ ?_⟩
  exact (hs x hxW).symm

private theorem cokerProj_exact {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    {F G : Shv KF T} (φ : ShvHom F G) : IsExactAt φ (cokerProj φ) := fun x => ⟨
  fun a => by
    apply cokerEvalStalk_inj φ x
    induction a using Quot.ind with | _ ga =>
    exact Quot.sound ⟨Quot.mk _ ga, by
      change stalkMap φ x (Quot.mk _ ga) = (StalkVec G x).add (stalkMap φ x (Quot.mk _ ga)) ((StalkVec G x).neg (stalkZero G x))
      rw [kvec_neg_zero, kvec_add_zero]⟩,
  fun b hb => by
    have hev : cokerEvalStalk φ x (stalkMap (cokerProj φ) x b) = (CokerStalkVec φ x).zero :=
      congrArg (cokerEvalStalk φ x) hb
    induction b using Quot.ind with | _ gb =>
    rcases cokerRel_exact φ x hev with ⟨a, ha⟩
    erw [kvec_neg_zero, kvec_add_zero] at ha
    exact ⟨a, ha⟩⟩

private def cokerMap {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    {F₁ G₁ F₂ G₂ : Shv KF T} {φ₁ : ShvHom F₁ G₁} {φ₂ : ShvHom F₂ G₂}
    (fF : ShvHom F₁ F₂) (fG : ShvHom G₁ G₂)
    (hsq : ShvHom.comp fG φ₁ = ShvHom.comp φ₂ fF) :
    ShvHom (CokerSheaf φ₁) (CokerSheaf φ₂) where
  app := fun U =>
    let liftX : ∀ x : X, KLin (CokerStalkVec φ₁ x) (CokerStalkVec φ₂ x) := fun x => {
      toFun := Quot.lift
        (fun b => Quot.mk _ (stalkMap fG x b))
        (fun b₁ b₂ ⟨a, ha⟩ => Quot.sound ⟨stalkMap fF x a, by
          have hc := congrFun (congrArg (fun h => stalkMap h x) hsq) a
          rw [stalkMap_comp, stalkMap_comp] at hc
          rw [← hc, ha]
          change (stalkLinMap fG x).toFun _ = _
          rw [(stalkLinMap fG x).map_add, klin_map_neg (stalkLinMap fG x)]; rfl⟩)
      map_add := fun q₁ q₂ => by
        induction q₁ using Quot.ind with | _ b₁ =>
        induction q₂ using Quot.ind with | _ b₂ =>
        exact congrArg (Quot.mk _) ((stalkLinMap fG x).map_add b₁ b₂)
      map_smul := fun c q => by
        induction q using Quot.ind with | _ b =>
        exact congrArg (Quot.mk _) ((stalkLinMap fG x).map_smul c b)
    }
    {
      toFun := fun s => ⟨fun x hx => (liftX x).toFun (s.1 x hx), fun x hx => by
        rcases s.2 x hx with ⟨W, hxW, hWU, t, hs⟩
        refine ⟨W, hxW, hWU, (fG.app W).toFun t, fun y hy => ?_⟩
        change (liftX y).toFun (s.1 y (hWU y hy)) = _; rw [hs y hy]; rfl⟩
      map_add := fun s t => Subtype.ext (funext fun x => funext fun hx => (liftX x).map_add _ _)
      map_smul := fun c s => Subtype.ext (funext fun x => funext fun hx => (liftX x).map_smul _ _)
    }
  naturality := fun _ _ => rfl

private theorem cokerMap_comm {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    {F₁ G₁ F₂ G₂ : Shv KF T} {φ₁ : ShvHom F₁ G₁} {φ₂ : ShvHom F₂ G₂}
    (fF : ShvHom F₁ F₂) (fG : ShvHom G₁ G₂)
    (hsq : ShvHom.comp fG φ₁ = ShvHom.comp φ₂ fF) :
    ShvHom.comp (cokerMap fF fG hsq) (cokerProj φ₁) = ShvHom.comp (cokerProj φ₂) fG :=
  shvHom_ext fun _ _ => rfl

/-- Iterated Godement resolution `G^n(F)` via `godementIter`. -/
private def godementIter {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X} :
    Nat → Shv KF T → Shv KF T
  | 0, F => F
  | n + 1, F => CokerSheaf (godementUnit (godementIter n F))

private def godementRes {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    (F : Shv KF T) : ShvResolution F where
  obj := fun n => Godement0 (godementIter n F)
  aug := godementUnit F
  d := fun n => ShvHom.comp (godementUnit (godementIter (n + 1) F))
    (cokerProj (godementUnit (godementIter n F)))
  mono_aug := godementUnit_mono F
  exact_zero := fun x => ⟨
    fun a => by
      erw [stalkMap_comp, (cokerProj_exact (godementUnit F) x).1 a]
      exact klin_map_zero (stalkLinMap (godementUnit (godementIter 1 F)) x),
    fun b hb => by
      erw [stalkMap_comp] at hb
      have h0 : stalkMap (cokerProj (godementUnit F)) x b = stalkZero (godementIter 1 F) x :=
        godementUnit_mono (godementIter 1 F) x _ _
          (Eq.trans hb (klin_map_zero (stalkLinMap (godementUnit (godementIter 1 F)) x)).symm)
      exact (cokerProj_exact (godementUnit F) x).2 b h0⟩
  exact_succ := fun n x => ⟨
    fun a => by
      erw [stalkMap_comp, stalkMap_comp, (cokerProj_exact (godementUnit (godementIter (n + 1) F)) x).1]
      exact klin_map_zero (stalkLinMap (godementUnit (godementIter (n + 2) F)) x),
    fun b hb => by
      erw [stalkMap_comp] at hb
      have h0 : stalkMap (cokerProj (godementUnit (godementIter (n + 1) F))) x b =
          stalkZero (godementIter (n + 2) F) x :=
        godementUnit_mono (godementIter (n + 2) F) x _ _
          (Eq.trans hb (klin_map_zero (stalkLinMap (godementUnit (godementIter (n + 2) F)) x)).symm)
      rcases (cokerProj_exact (godementUnit (godementIter (n + 1) F)) x).2 b h0 with ⟨c, hc⟩
      rcases cokerProj_epi (godementUnit (godementIter n F)) x c with ⟨a, ha⟩
      exact ⟨a, by erw [stalkMap_comp, ha, hc]⟩⟩

private theorem godementRes_flabby_inj {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    (F : Shv KF T) : IsFlabbyInjectiveRes (godementRes F) :=
  fun n => ⟨godement0_flabby (godementIter n F), godement0_injective (godementIter n F)⟩


-- ============================================================================
-- 5. Part 2: Direct Image `i_*` on Closed Subsets, Left Adjoint `i⁻¹`,
--    Preservation of Flabbiness, Injectivity, and Exactness
-- ============================================================================

private def pushforwardHom {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    (P : X → Prop) {F G : Shv KF (subspaceTop T P)} (φ : ShvHom F G) :
    ShvHom (pushforwardShv P F) (pushforwardShv P G) where
  app := fun V => φ.app (preimageOpen P V)
  naturality := fun h s => φ.naturality (fun z hz => h z.1 hz) s

private theorem pushforward_flabby {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    (P : X → Prop) {F : Shv KF (subspaceTop T P)} (hF : IsFlabby F) :
    IsFlabby (pushforwardShv P F) :=
  fun V s => hF (preimageOpen P V) s

private def IsLocRepPullback {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    (P : X → Prop) (A : Shv KF T) (W : OpenSet (subspaceTop T P))
    (s : ∀ z : { x : X // P x }, W.1 z → Stalk A z.1) : Prop :=
  ∀ z : { x : X // P x }, W.1 z →
    ∃ (V : OpenSet T) (_hzV : V.1 z.1)
      (hVW : ∀ w : { x : X // P x }, V.1 w.1 → W.1 w)
      (t : (A.sec V).Carrier),
      ∀ (w : { x : X // P x }) (hw : V.1 w.1),
        s w (hVW w hw) = Quot.mk _ ⟨V, hw, t⟩

private def PullbackSec {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    (P : X → Prop) (A : Shv KF T) (W : OpenSet (subspaceTop T P)) : KVec KF where
  Carrier := { s : ∀ z : { x : X // P x }, W.1 z → Stalk A z.1 // IsLocRepPullback P A W s }
  zero := ⟨fun z _ => stalkZero A z.1, fun z hz => by
    let V0 : OpenSet T := Classical.choose W.2
    have hV0 : ∀ w : { x : X // P x }, W.1 w ↔ V0.1 w.1 := Classical.choose_spec W.2
    exact ⟨V0, (hV0 z).mp hz, fun w hw => (hV0 w).mpr hw, (A.sec V0).zero, fun w hw =>
      Quot.sound ⟨V0, hw, fun _ _ => trivial, fun _ h => h, by rw [klin_map_zero, A.res_id]⟩⟩⟩
  add := fun s t => ⟨fun z hz => (StalkVec A z.1).add (s.1 z hz) (t.1 z hz), fun z hz => by
    rcases s.2 z hz with ⟨V₁, hz₁, h₁, t₁, hs₁⟩
    rcases t.2 z hz with ⟨V₂, hz₂, h₂, t₂, ht₂⟩
    refine ⟨openInter V₁ V₂, ⟨hz₁, hz₂⟩, fun w hw => h₁ w hw.1,
      (A.sec (openInter V₁ V₂)).add
        ((A.res (V := openInter V₁ V₂) (fun _ h => h.1)).toFun t₁)
        ((A.res (V := openInter V₁ V₂) (fun _ h => h.2)).toFun t₂), fun w hw => ?_⟩
    change (StalkVec A w.1).add (s.1 w (h₁ w hw.1)) (t.1 w (h₂ w hw.2)) = _
    rw [hs₁ w hw.1, ht₂ w hw.2]
    rfl⟩
  neg := fun s => ⟨fun z hz => (StalkVec A z.1).neg (s.1 z hz), fun z hz => by
    rcases s.2 z hz with ⟨V, hzV, hVW, t, hs⟩
    refine ⟨V, hzV, hVW, (A.sec V).neg t, fun w hw => ?_⟩
    change (StalkVec A w.1).neg (s.1 w (hVW w hw)) = _
    rw [hs w hw]; rfl⟩
  smul := fun c s => ⟨fun z hz => (StalkVec A z.1).smul c (s.1 z hz), fun z hz => by
    rcases s.2 z hz with ⟨V, hzV, hVW, t, hs⟩
    refine ⟨V, hzV, hVW, (A.sec V).smul c t, fun w hw => ?_⟩
    change (StalkVec A w.1).smul c (s.1 w (hVW w hw)) = _
    rw [hs w hw]; rfl⟩
  add_assoc := fun a b c => Subtype.ext (funext fun z => funext fun hz => (StalkVec A z.1).add_assoc _ _ _)
  zero_add := fun a => Subtype.ext (funext fun z => funext fun hz => (StalkVec A z.1).zero_add _)
  add_comm := fun a b => Subtype.ext (funext fun z => funext fun hz => (StalkVec A z.1).add_comm _ _)
  add_left_neg := fun a => Subtype.ext (funext fun z => funext fun hz => (StalkVec A z.1).add_left_neg _)
  one_smul := fun a => Subtype.ext (funext fun z => funext fun hz => (StalkVec A z.1).one_smul _)
  mul_smul := fun c d a => Subtype.ext (funext fun z => funext fun hz => (StalkVec A z.1).mul_smul _ _ _)
  smul_add := fun c a b => Subtype.ext (funext fun z => funext fun hz => (StalkVec A z.1).smul_add _ _ _)
  add_smul := fun c d a => Subtype.ext (funext fun z => funext fun hz => (StalkVec A z.1).add_smul _ _ _)

private def pullbackShv {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    (P : X → Prop) (A : Shv KF T) : Shv KF (subspaceTop T P) where
  sec := PullbackSec P A
  res := fun {W₁ W₂} h => {
    toFun := fun s => ⟨fun z hz => s.1 z (h z hz), fun z hz => by
      rcases s.2 z (h z hz) with ⟨V, hzV, hVW₁, t, hs⟩
      let V2 : OpenSet T := Classical.choose W₂.2
      have hV2 : ∀ w : { x : X // P x }, W₂.1 w ↔ V2.1 w.1 := Classical.choose_spec W₂.2
      refine ⟨openInter V V2, ⟨hzV, (hV2 z).mp hz⟩, fun w hw => (hV2 w).mpr hw.2,
        (A.res (V := openInter V V2) (fun _ hw => hw.1)).toFun t, fun w hw => ?_⟩
      exact Eq.trans (hs w hw.1)
        (Quot.sound ⟨openInter V V2, hw, fun _ hy => hy.1, fun _ hy => hy, by rw [A.res_id]⟩)⟩
    map_add := fun _ _ => rfl
    map_smul := fun _ _ => rfl
  }
  res_id := fun _ _ => rfl
  res_comp := fun _ _ _ => rfl
  locality := fun W I cov hcov s₁ s₂ h => Subtype.ext (funext fun z => funext fun hz => by
    rcases (hcov z).mp hz with ⟨i, hi⟩
    exact congrFun (congrFun (congrArg Subtype.val (h i)) z) hi)
  gluing := fun W I cov hcov s h =>
    ⟨⟨fun z hz =>
        let i := Classical.choose ((hcov z).mp hz)
        (s i).1 z (Classical.choose_spec ((hcov z).mp hz)),
      fun z hz => by
        let i := Classical.choose ((hcov z).mp hz)
        have hi : (cov i).1 z := Classical.choose_spec ((hcov z).mp hz)
        rcases (s i).2 z hi with ⟨V, hzV, hVi, t, hsV⟩
        refine ⟨V, hzV, fun w hw => (hcov w).mpr ⟨i, hVi w hw⟩, t, fun w hw => ?_⟩
        let j := Classical.choose ((hcov w).mp ((hcov w).mpr ⟨i, hVi w hw⟩))
        have hj : (cov j).1 w := Classical.choose_spec ((hcov w).mp ((hcov w).mpr ⟨i, hVi w hw⟩))
        have hij := congrFun (congrFun (congrArg Subtype.val (h j i)) w) ⟨hj, hVi w hw⟩
        exact Eq.trans hij (hsV w hw)⟩,
     fun i => Subtype.ext (funext fun z => funext fun hz => by
       let j := Classical.choose ((hcov z).mp ((hcov z).mpr ⟨i, hz⟩))
       have hj : (cov j).1 z := Classical.choose_spec ((hcov z).mp ((hcov z).mpr ⟨i, hz⟩))
       exact congrFun (congrFun (congrArg Subtype.val (h j i)) z) ⟨hj, hz⟩)⟩

private def pullbackHom {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    (P : X → Prop) {A B : Shv KF T} (ι : ShvHom A B) :
    ShvHom (pullbackShv P A) (pullbackShv P B) where
  app := fun _ => {
    toFun := fun s => ⟨fun z hz => stalkMap ι z.1 (s.1 z hz), fun z hz => by
      rcases s.2 z hz with ⟨V, hzV, hVW, t, hs⟩
      refine ⟨V, hzV, hVW, (ι.app V).toFun t, fun w hw => ?_⟩
      change stalkMap ι w.1 (s.1 w (hVW w hw)) = _; rw [hs w hw]; rfl⟩
    map_add := fun _ _ => Subtype.ext (funext fun z => funext fun _ => (stalkLinMap ι z.1).map_add _ _)
    map_smul := fun _ _ => Subtype.ext (funext fun z => funext fun _ => (stalkLinMap ι z.1).map_smul _ _)
  }
  naturality := fun _ _ => rfl

private def pullbackEvalStalk {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    (P : X → Prop) (A : Shv KF T) (z : { x : X // P x }) :
    Stalk (pullbackShv P A) z → Stalk A z.1 :=
  Quot.lift
    (fun g => g.val.1 z g.mem)
    (fun _ _ ⟨_, hzW, _, _, heq⟩ => congrFun (congrFun (congrArg Subtype.val heq) z) hzW)

private theorem pullbackEvalStalk_inj {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    (P : X → Prop) (A : Shv KF T) (z : { x : X // P x })
    (q₁ q₂ : Stalk (pullbackShv P A) z)
    (h : pullbackEvalStalk P A z q₁ = pullbackEvalStalk P A z q₂) : q₁ = q₂ := by
  induction q₁ using Quot.ind with | _ g₁ =>
  induction q₂ using Quot.ind with | _ g₂ =>
  rcases g₁.val.2 z g₁.mem with ⟨V₁, hz₁, h₁, t₁, hs₁⟩
  rcases g₂.val.2 z g₂.mem with ⟨V₂, hz₂, h₂, t₂, hs₂⟩
  have heq0 : (Quot.mk (GermRel A z.1) ⟨V₁, hz₁, t₁⟩ : Stalk A z.1) =
      Quot.mk _ ⟨V₂, hz₂, t₂⟩ := by
    erw [← hs₁ z hz₁, ← hs₂ z hz₂]
    exact h
  rcases germRel_exact A z.1 heq0 with ⟨V₃, hz₃, h31, h32, heq3⟩
  let V := openInter (openInter V₁ V₂) V₃
  have hzV : V.1 z.1 := ⟨⟨hz₁, hz₂⟩, hz₃⟩
  apply Quot.sound
  refine ⟨preimageOpen P V, hzV, fun w hw => h₁ w hw.1.1, fun w hw => h₂ w hw.1.2,
    Subtype.ext (funext fun w => funext fun hw => ?_)⟩
  change g₁.val.1 w (h₁ w hw.1.1) = g₂.val.1 w (h₂ w hw.1.2)
  rw [hs₁ w hw.1.1, hs₂ w hw.1.2]
  exact Quot.sound ⟨V₃, hw.2, h31, h32, heq3⟩

private theorem pullbackHom_mono {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    (P : X → Prop) {A B : Shv KF T} {ι : ShvHom A B} (hι : IsMonoShv ι) :
    IsMonoShv (pullbackHom P ι) := fun z q₁ q₂ h => by
  apply pullbackEvalStalk_inj P A z
  apply hι z.1
  have hev := congrArg (pullbackEvalStalk P B z) h
  induction q₁ using Quot.ind with | _ g₁ =>
  induction q₂ using Quot.ind with | _ g₂ =>
  exact hev

private theorem exists_adjToPullback {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    (P : X → Prop) {A : Shv KF T} {I : Shv KF (subspaceTop T P)}
    (f : ShvHom A (pushforwardShv P I)) :
    ∃ φ : ShvHom (pullbackShv P A) I,
      ∀ (V : OpenSet T) (t : (A.sec V).Carrier),
        (φ.app (preimageOpen P V)).toFun
          ⟨fun _ hz => Quot.mk _ ⟨V, hz, t⟩,
           fun _ hz => ⟨V, hz, fun _ hw => hw, t, fun _ _ => rfl⟩⟩ = (f.app V).toFun t := by
  have hgl : ∀ (W : OpenSet (subspaceTop T P)) (s : ((pullbackShv P A).sec W).Carrier),
      ∃ g : (I.sec W).Carrier,
        ∀ (V : OpenSet T) (hVW : ∀ w : { x : X // P x }, V.1 w.1 → W.1 w)
          (t : (A.sec V).Carrier),
          (∀ (w : { x : X // P x }) (hw : V.1 w.1), s.1 w (hVW w hw) = Quot.mk _ ⟨V, hw, t⟩) →
          (I.res (V := preimageOpen P V) hVW).toFun g = (f.app V).toFun t := by
    intro W s
    let Idx := { z : { x : X // P x } // W.1 z }
    let V_of : Idx → OpenSet T := fun i => Classical.choose (s.2 i.1 i.2)
    have hV_spec : ∀ i : Idx,
        ∃ (_hzV : (V_of i).1 i.1.1)
          (hVW : ∀ w : { x : X // P x }, (V_of i).1 w.1 → W.1 w)
          (t : (A.sec (V_of i)).Carrier),
          ∀ (w : { x : X // P x }) (hw : (V_of i).1 w.1),
            s.1 w (hVW w hw) = Quot.mk _ ⟨V_of i, hw, t⟩ :=
      fun i => Classical.choose_spec (s.2 i.1 i.2)
    have hVW_of : ∀ i : Idx, ∀ w : { x : X // P x }, (V_of i).1 w.1 → W.1 w :=
      fun i => Classical.choose (Classical.choose_spec (hV_spec i))
    have hzV_of : ∀ i : Idx, (V_of i).1 i.1.1 :=
      fun i => Classical.choose (hV_spec i)
    let t_of : ∀ i : Idx, (A.sec (V_of i)).Carrier :=
      fun i => Classical.choose (Classical.choose_spec (Classical.choose_spec (hV_spec i)))
    have hs_of : ∀ i : Idx, ∀ (w : { x : X // P x }) (hw : (V_of i).1 w.1),
        s.1 w (hVW_of i w hw) = Quot.mk _ ⟨V_of i, hw, t_of i⟩ :=
      fun i => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hV_spec i)))
    have hcov : ∀ z : { x : X // P x }, W.1 z ↔ ∃ i : Idx, (preimageOpen P (V_of i)).1 z :=
      fun z => ⟨fun hz => ⟨⟨z, hz⟩, hzV_of ⟨z, hz⟩⟩, fun ⟨i, hi⟩ => hVW_of i z hi⟩
    have hcompat : ∀ (V₁ V₂ : OpenSet T)
        (h₁ : ∀ w : { x : X // P x }, V₁.1 w.1 → W.1 w)
        (h₂ : ∀ w : { x : X // P x }, V₂.1 w.1 → W.1 w)
        (t₁ : (A.sec V₁).Carrier) (t₂ : (A.sec V₂).Carrier),
        (∀ w hw, s.1 w (h₁ w hw) = Quot.mk _ ⟨V₁, hw, t₁⟩) →
        (∀ w hw, s.1 w (h₂ w hw) = Quot.mk _ ⟨V₂, hw, t₂⟩) →
        (I.res (V := openInter (preimageOpen P V₁) (preimageOpen P V₂)) (fun _ h => h.1)).toFun
          ((f.app V₁).toFun t₁) =
        (I.res (V := openInter (preimageOpen P V₁) (preimageOpen P V₂)) (fun _ h => h.2)).toFun
          ((f.app V₂).toFun t₂) := by
      intro V₁ V₂ h₁ h₂ t₁ t₂ hs₁ hs₂
      let J := { w : { x : X // P x } // (openInter (preimageOpen P V₁) (preimageOpen P V₂)).1 w }
      have hloc : ∀ j : J, ∃ (U : OpenSet T) (_hjU : U.1 j.1.1)
          (hU1 : ∀ y, U.1 y → V₁.1 y) (hU2 : ∀ y, U.1 y → V₂.1 y),
          (A.res hU1).toFun t₁ = (A.res hU2).toFun t₂ := by
        intro j
        have heq : (Quot.mk (GermRel A j.1.1) ⟨V₁, j.2.1, t₁⟩ : Stalk A j.1.1) =
            Quot.mk _ ⟨V₂, j.2.2, t₂⟩ :=
          Eq.trans (hs₁ j.1 j.2.1).symm (hs₂ j.1 j.2.2)
        exact germRel_exact A j.1.1 heq
      let U_of : J → OpenSet T := fun j => Classical.choose (hloc j)
      have hU_spec : ∀ j : J, ∃ (_hjU : (U_of j).1 j.1.1)
          (hU1 : ∀ y, (U_of j).1 y → V₁.1 y) (hU2 : ∀ y, (U_of j).1 y → V₂.1 y),
          (A.res hU1).toFun t₁ = (A.res hU2).toFun t₂ := fun j => Classical.choose_spec (hloc j)
      have hjU : ∀ j : J, (U_of j).1 j.1.1 := fun j => Classical.choose (hU_spec j)
      have hU1 : ∀ j : J, ∀ y, (U_of j).1 y → V₁.1 y :=
        fun j => Classical.choose (Classical.choose_spec (hU_spec j))
      have hU2 : ∀ j : J, ∀ y, (U_of j).1 y → V₂.1 y :=
        fun j => Classical.choose (Classical.choose_spec (Classical.choose_spec (hU_spec j)))
      have hUeq : ∀ j : J, (A.res (hU1 j)).toFun t₁ = (A.res (hU2 j)).toFun t₂ :=
        fun j => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hU_spec j)))
      apply I.locality (openInter (preimageOpen P V₁) (preimageOpen P V₂)) J
        (fun j => preimageOpen P (U_of j))
        (fun w => ⟨fun hw => ⟨⟨w, hw⟩, hjU ⟨w, hw⟩⟩,
                   fun ⟨j, hj⟩ => ⟨hU1 j w.1 hj, hU2 j w.1 hj⟩⟩)
      intro j
      erw [I.res_comp, I.res_comp]
      have hn1 := f.naturality (hU1 j) t₁
      have hn2 := f.naturality (hU2 j) t₂
      exact Eq.trans hn1.symm (Eq.trans (congrArg (f.app (U_of j)).toFun (hUeq j)) hn2)
    rcases I.gluing W Idx (fun i => preimageOpen P (V_of i)) hcov
      (fun i => (f.app (V_of i)).toFun (t_of i))
      (fun i j => hcompat (V_of i) (V_of j) (hVW_of i) (hVW_of j) (t_of i) (t_of j) (hs_of i) (hs_of j))
      with ⟨g, hg⟩
    refine ⟨g, fun V hVW t hst => ?_⟩
    apply I.locality (preimageOpen P V) Idx
      (fun i => openInter (preimageOpen P (V_of i)) (preimageOpen P V))
      (fun w => ⟨fun hw => ⟨⟨w, hVW w hw⟩, ⟨hzV_of ⟨w, hVW w hw⟩, hw⟩⟩, fun ⟨_, h⟩ => h.2⟩)
    intro i
    erw [I.res_comp]
    have hgi := congrArg
      (I.res (V := openInter (preimageOpen P (V_of i)) (preimageOpen P V)) (fun _ h => h.1)).toFun (hg i)
    erw [I.res_comp] at hgi
    exact Eq.trans hgi (hcompat (V_of i) V (hVW_of i) hVW (t_of i) t (hs_of i) hst)
  have huniq : ∀ (W : OpenSet (subspaceTop T P)) (s : ((pullbackShv P A).sec W).Carrier)
      (g₁ g₂ : (I.sec W).Carrier),
      (∀ (V : OpenSet T) (hVW : ∀ w : { x : X // P x }, V.1 w.1 → W.1 w) (t : (A.sec V).Carrier),
        (∀ w hw, s.1 w (hVW w hw) = Quot.mk _ ⟨V, hw, t⟩) →
        (I.res (V := preimageOpen P V) hVW).toFun g₁ = (f.app V).toFun t) →
      (∀ (V : OpenSet T) (hVW : ∀ w : { x : X // P x }, V.1 w.1 → W.1 w) (t : (A.sec V).Carrier),
        (∀ w hw, s.1 w (hVW w hw) = Quot.mk _ ⟨V, hw, t⟩) →
        (I.res (V := preimageOpen P V) hVW).toFun g₂ = (f.app V).toFun t) →
      g₁ = g₂ := by
    intro W s g₁ g₂ hg₁ hg₂
    let Idx := { z : { x : X // P x } // W.1 z }
    let V_of : Idx → OpenSet T := fun i => Classical.choose (s.2 i.1 i.2)
    have hV_spec : ∀ i : Idx,
        ∃ (_hzV : (V_of i).1 i.1.1)
          (hVW : ∀ w : { x : X // P x }, (V_of i).1 w.1 → W.1 w)
          (t : (A.sec (V_of i)).Carrier),
          ∀ (w : { x : X // P x }) (hw : (V_of i).1 w.1),
            s.1 w (hVW w hw) = Quot.mk _ ⟨V_of i, hw, t⟩ :=
      fun i => Classical.choose_spec (s.2 i.1 i.2)
    apply I.locality W Idx (fun i => preimageOpen P (V_of i))
      (fun z => ⟨fun hz => ⟨⟨z, hz⟩, Classical.choose (hV_spec ⟨z, hz⟩)⟩,
                 fun ⟨i, hi⟩ => Classical.choose (Classical.choose_spec (hV_spec i)) z hi⟩)
    intro i
    have hVW := Classical.choose (Classical.choose_spec (hV_spec i))
    let t := Classical.choose (Classical.choose_spec (Classical.choose_spec (hV_spec i)))
    have hst := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hV_spec i)))
    exact Eq.trans (hg₁ (V_of i) hVW t hst) (hg₂ (V_of i) hVW t hst).symm
  refine ⟨{
    app := fun W => {
      toFun := fun s => Classical.choose (hgl W s)
      map_add := fun s₁ s₂ => by
        apply huniq W ((PullbackSec P A W).add s₁ s₂)
        · exact Classical.choose_spec (hgl W ((PullbackSec P A W).add s₁ s₂))
        · intro V hVW t hst
          let J := { w : { x : X // P x } // (preimageOpen P V).1 w }
          have hloc : ∀ j : J, ∃ (U : OpenSet T) (_hjU : U.1 j.1.1)
              (hUV : ∀ y, U.1 y → V.1 y) (t₁ t₂ : (A.sec U).Carrier),
              (∀ w hw, s₁.1 w (hVW w (hUV w.1 hw)) = Quot.mk _ ⟨U, hw, t₁⟩) ∧
              (∀ w hw, s₂.1 w (hVW w (hUV w.1 hw)) = Quot.mk _ ⟨U, hw, t₂⟩) ∧
              (A.res hUV).toFun t = (A.sec U).add t₁ t₂ := by
            intro j
            rcases s₁.2 j.1 (hVW j.1 j.2) with ⟨V₁, hj₁, h₁, u₁, hs₁⟩
            rcases s₂.2 j.1 (hVW j.1 j.2) with ⟨V₂, hj₂, h₂, u₂, hs₂⟩
            have heq : (Quot.mk (GermRel A j.1.1) ⟨V, j.2, t⟩ : Stalk A j.1.1) =
                (StalkVec A j.1.1).add (Quot.mk _ ⟨V₁, hj₁, u₁⟩) (Quot.mk _ ⟨V₂, hj₂, u₂⟩) := by
              have h0 := hst j.1 j.2
              change (StalkVec A j.1.1).add (s₁.1 j.1 (hVW j.1 j.2)) (s₂.1 j.1 (hVW j.1 j.2)) = _ at h0
              rw [hs₁ j.1 hj₁, hs₂ j.1 hj₂] at h0
              exact h0.symm
            rcases germRel_exact A j.1.1 heq with ⟨V₃, hj₃, h3V, h312, heq3⟩
            let U := openInter V₃ (openInter V (openInter V₁ V₂))
            have hjU : U.1 j.1.1 := ⟨hj₃, ⟨j.2, ⟨hj₁, hj₂⟩⟩⟩
            refine ⟨U, hjU, fun y hy => hy.2.1,
              (A.res (V := U) (fun y hy => hy.2.2.1)).toFun u₁,
              (A.res (V := U) (fun y hy => hy.2.2.2)).toFun u₂,
              fun w hw => Eq.trans (hs₁ w hw.2.2.1)
                (Quot.sound ⟨U, hw, fun _ hy => hy.2.2.1, fun _ hy => hy, by rw [A.res_id]⟩),
              fun w hw => Eq.trans (hs₂ w hw.2.2.2)
                (Quot.sound ⟨U, hw, fun _ hy => hy.2.2.2, fun _ hy => hy, by rw [A.res_id]⟩), ?_⟩
            have h3 := congrArg (A.res (V := U) (fun y hy => hy.1)).toFun heq3
            erw [A.res_comp, (A.res _).map_add, (A.res _).map_add, A.res_comp, A.res_comp, A.res_comp, A.res_comp] at h3
            exact h3
          let U_of : J → OpenSet T := fun j => Classical.choose (hloc j)
          have hU_spec : ∀ j : J, ∃ (_hjU : (U_of j).1 j.1.1)
              (hUV : ∀ y, (U_of j).1 y → V.1 y) (t₁ t₂ : (A.sec (U_of j)).Carrier),
              (∀ w hw, s₁.1 w (hVW w (hUV w.1 hw)) = Quot.mk _ ⟨U_of j, hw, t₁⟩) ∧
              (∀ w hw, s₂.1 w (hVW w (hUV w.1 hw)) = Quot.mk _ ⟨U_of j, hw, t₂⟩) ∧
              (A.res hUV).toFun t = (A.sec (U_of j)).add t₁ t₂ :=
            fun j => Classical.choose_spec (hloc j)
          apply I.locality (preimageOpen P V) J (fun j => preimageOpen P (U_of j))
            (fun w => ⟨fun hw => ⟨⟨w, hw⟩, Classical.choose (hU_spec ⟨w, hw⟩)⟩,
                       fun ⟨j, hj⟩ => Classical.choose (Classical.choose_spec (hU_spec j)) w.1 hj⟩)
          intro j
          have hUV := Classical.choose (Classical.choose_spec (hU_spec j))
          let t₁ := Classical.choose (Classical.choose_spec (Classical.choose_spec (hU_spec j)))
          let t₂ := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hU_spec j))))
          have ⟨hs₁, hs₂, hteq⟩ :=
            Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hU_spec j))))
          erw [(I.res _).map_add, (I.res _).map_add, I.res_comp, I.res_comp]
          erw [Classical.choose_spec (hgl W s₁) (U_of j) (fun w hw => hVW w (hUV w.1 hw)) t₁ hs₁,
               Classical.choose_spec (hgl W s₂) (U_of j) (fun w hw => hVW w (hUV w.1 hw)) t₂ hs₂,
               ← (f.app (U_of j)).map_add, ← hteq, f.naturality hUV t]
          rfl
      map_smul := fun c s => by
        apply huniq W ((PullbackSec P A W).smul c s)
        · exact Classical.choose_spec (hgl W ((PullbackSec P A W).smul c s))
        · intro V hVW t hst
          let J := { w : { x : X // P x } // (preimageOpen P V).1 w }
          have hloc : ∀ j : J, ∃ (U : OpenSet T) (_hjU : U.1 j.1.1)
              (hUV : ∀ y, U.1 y → V.1 y) (t₁ : (A.sec U).Carrier),
              (∀ w hw, s.1 w (hVW w (hUV w.1 hw)) = Quot.mk _ ⟨U, hw, t₁⟩) ∧
              (A.res hUV).toFun t = (A.sec U).smul c t₁ := by
            intro j
            rcases s.2 j.1 (hVW j.1 j.2) with ⟨V₁, hj₁, h₁, u₁, hs₁⟩
            have heq : (Quot.mk (GermRel A j.1.1) ⟨V, j.2, t⟩ : Stalk A j.1.1) =
                (StalkVec A j.1.1).smul c (Quot.mk _ ⟨V₁, hj₁, u₁⟩) := by
              have h0 := hst j.1 j.2
              change (StalkVec A j.1.1).smul c (s.1 j.1 (hVW j.1 j.2)) = _ at h0
              rw [hs₁ j.1 hj₁] at h0
              exact h0.symm
            rcases germRel_exact A j.1.1 heq with ⟨V₃, hj₃, h3V, h31, heq3⟩
            let U := openInter V₃ (openInter V V₁)
            have hjU : U.1 j.1.1 := ⟨hj₃, ⟨j.2, hj₁⟩⟩
            refine ⟨U, hjU, fun y hy => hy.2.1,
              (A.res (V := U) (fun y hy => hy.2.2)).toFun u₁,
              fun w hw => Eq.trans (hs₁ w hw.2.2)
                (Quot.sound ⟨U, hw, fun _ hy => hy.2.2, fun _ hy => hy, by rw [A.res_id]⟩), ?_⟩
            have h3 := congrArg (A.res (V := U) (fun y hy => hy.1)).toFun heq3
            erw [A.res_comp, (A.res _).map_smul, (A.res _).map_smul, A.res_comp] at h3
            exact h3
          let U_of : J → OpenSet T := fun j => Classical.choose (hloc j)
          have hU_spec : ∀ j : J, ∃ (_hjU : (U_of j).1 j.1.1)
              (hUV : ∀ y, (U_of j).1 y → V.1 y) (t₁ : (A.sec (U_of j)).Carrier),
              (∀ w hw, s.1 w (hVW w (hUV w.1 hw)) = Quot.mk _ ⟨U_of j, hw, t₁⟩) ∧
              (A.res hUV).toFun t = (A.sec (U_of j)).smul c t₁ :=
            fun j => Classical.choose_spec (hloc j)
          apply I.locality (preimageOpen P V) J (fun j => preimageOpen P (U_of j))
            (fun w => ⟨fun hw => ⟨⟨w, hw⟩, Classical.choose (hU_spec ⟨w, hw⟩)⟩,
                       fun ⟨j, hj⟩ => Classical.choose (Classical.choose_spec (hU_spec j)) w.1 hj⟩)
          intro j
          have hUV := Classical.choose (Classical.choose_spec (hU_spec j))
          let t₁ := Classical.choose (Classical.choose_spec (Classical.choose_spec (hU_spec j)))
          have ⟨hs₁, hteq⟩ := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hU_spec j)))
          erw [(I.res _).map_smul, (I.res _).map_smul, I.res_comp]
          erw [Classical.choose_spec (hgl W s) (U_of j) (fun w hw => hVW w (hUV w.1 hw)) t₁ hs₁,
               ← (f.app (U_of j)).map_smul, ← hteq, f.naturality hUV t]
          rfl
    }
    naturality := fun {W₁ W₂} h s => by
      apply huniq W₂ (((pullbackShv P A).res h).toFun s)
      · exact Classical.choose_spec (hgl W₂ (((pullbackShv P A).res h).toFun s))
      · intro V hVW₂ t hst
        erw [I.res_comp]
        exact Classical.choose_spec (hgl W₁ s) V (fun w hw => h w (hVW₂ w hw)) t hst
  }, fun V t => by
    have hspec := Classical.choose_spec (hgl (preimageOpen P V)
      ⟨fun z hz => Quot.mk _ ⟨V, hz, t⟩,
       fun z hz => ⟨V, hz, fun _ hw => hw, t, fun _ _ => rfl⟩⟩) V (fun _ h => h) t (fun _ _ => rfl)
    rw [I.res_id] at hspec
    exact hspec⟩

private def adjFromPullback {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    (P : X → Prop) {A : Shv KF T} {I : Shv KF (subspaceTop T P)}
    (g : ShvHom (pullbackShv P A) I) : ShvHom A (pushforwardShv P I) where
  app := fun V => {
    toFun := fun t => (g.app (preimageOpen P V)).toFun
      ⟨fun z hz => Quot.mk _ ⟨V, hz, t⟩,
       fun z hz => ⟨V, hz, fun _ hw => hw, t, fun _ _ => rfl⟩⟩
    map_add := fun t₁ t₂ => by
      have heq : (⟨fun z hz => Quot.mk _ ⟨V, hz, (A.sec V).add t₁ t₂⟩,
          fun z hz => ⟨V, hz, fun _ hw => hw, (A.sec V).add t₁ t₂, fun _ _ => rfl⟩⟩ :
          ((pullbackShv P A).sec (preimageOpen P V)).Carrier) =
        (PullbackSec P A (preimageOpen P V)).add
          ⟨fun z hz => Quot.mk _ ⟨V, hz, t₁⟩,
           fun z hz => ⟨V, hz, fun _ hw => hw, t₁, fun _ _ => rfl⟩⟩
          ⟨fun z hz => Quot.mk _ ⟨V, hz, t₂⟩,
           fun z hz => ⟨V, hz, fun _ hw => hw, t₂, fun _ _ => rfl⟩⟩ :=
        Subtype.ext (funext fun z => funext fun hz => by
          apply Quot.sound
          refine ⟨V, hz, fun _ h => h, fun _ h => ⟨h, h⟩, ?_⟩
          dsimp only [StalkVec, stalkAdd]
          erw [A.res_id, (A.res _).map_add, A.res_comp, A.res_comp, A.res_id, A.res_id])
      exact Eq.trans (congrArg (g.app (preimageOpen P V)).toFun heq) ((g.app _).map_add _ _)
    map_smul := fun c t =>
      (g.app (preimageOpen P V)).map_smul c
        ⟨fun z hz => Quot.mk _ ⟨V, hz, t⟩,
         fun z hz => ⟨V, hz, fun _ hw => hw, t, fun _ _ => rfl⟩⟩
  }
  naturality := fun {U V} h t => by
    let sU : ((pullbackShv P A).sec (preimageOpen P U)).Carrier :=
      ⟨fun z hz => Quot.mk _ ⟨U, hz, t⟩, fun z hz => ⟨U, hz, fun _ hw => hw, t, fun _ _ => rfl⟩⟩
    have hnat := g.naturality (U := preimageOpen P U) (V := preimageOpen P V)
      (fun z hz => h z.1 hz) sU
    have heq : (⟨fun z hz => Quot.mk _ ⟨V, hz, (A.res h).toFun t⟩,
        fun z hz => ⟨V, hz, fun _ hw => hw, (A.res h).toFun t, fun _ _ => rfl⟩⟩ :
        ((pullbackShv P A).sec (preimageOpen P V)).Carrier) =
      ((pullbackShv P A).res (fun z hz => h z.1 hz)).toFun sU :=
      Subtype.ext (funext fun z => funext fun hz =>
        Quot.sound ⟨V, hz, fun _ hy => hy, h, by rw [A.res_id]⟩)
    exact Eq.trans (congrArg (g.app (preimageOpen P V)).toFun heq) hnat

private theorem pushforward_injective {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    (P : X → Prop) {I : Shv KF (subspaceTop T P)} (hI : IsInjectiveShv I) :
    IsInjectiveShv (pushforwardShv P I) := fun A B ι hι f => by
  rcases exists_adjToPullback P f with ⟨f', hf'⟩
  rcases hI (pullbackShv P A) (pullbackShv P B) (pullbackHom P ι) (pullbackHom_mono P hι) f'
    with ⟨g', hg'⟩
  refine ⟨adjFromPullback P g', shvHom_ext fun V t => ?_⟩
  have h1 := congrFun (congrArg (fun h : ShvHom (pullbackShv P A) I => (h.app (preimageOpen P V)).toFun) hg')
    ⟨fun z hz => Quot.mk _ ⟨V, hz, t⟩, fun z hz => ⟨V, hz, fun _ hw => hw, t, fun _ _ => rfl⟩⟩
  exact Eq.trans h1 (hf' V t)

private theorem pushforward_stalk_zero_on_open {K : Type u} {KF : KField K} {X : Type u}
    {T : TopSpace X} (U : OpenSet T) (F : Shv KF (subspaceTop T (fun x => ¬ U.1 x)))
    {x : X} (hx : U.1 x) (q : Stalk (pushforwardShv (fun y => ¬ U.1 y) F) x) :
    q = stalkZero (pushforwardShv (fun y => ¬ U.1 y) F) x := by
  induction q using Quot.ind with | _ g =>
  apply Quot.sound
  refine ⟨openInter g.openSet U, ⟨g.mem, hx⟩, fun _ h => h.1, fun _ _ => trivial, ?_⟩
  apply F.locality (preimageOpen (fun y => ¬ U.1 y) (openInter g.openSet U)) PEmpty.{u + 1} PEmpty.elim
    (fun z => ⟨fun hz => False.elim (z.2 hz.2), fun ⟨e, _⟩ => PEmpty.elim e⟩)
  intro e
  exact PEmpty.elim e

private def pfStalkToSub {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    (P : X → Prop) (F : Shv KF (subspaceTop T P)) {x : X} (hx : P x) :
    Stalk (pushforwardShv P F) x → Stalk F ⟨x, hx⟩ :=
  Quot.lift
    (fun g => Quot.mk _ ⟨preimageOpen P g.openSet, g.mem, g.val⟩)
    (fun _ _ ⟨W, hxW, h₁, h₂, heq⟩ =>
      Quot.sound ⟨preimageOpen P W, hxW, fun z hz => h₁ z.1 hz, fun z hz => h₂ z.1 hz, heq⟩)

private noncomputable def pfStalkFromSub {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    (P : X → Prop) (F : Shv KF (subspaceTop T P)) {x : X} (hx : P x) :
    Stalk F ⟨x, hx⟩ → Stalk (pushforwardShv P F) x :=
  Quot.lift
    (fun g =>
      let V : OpenSet T := Classical.choose g.openSet.2
      have hV : ∀ z : { y : X // P y }, g.openSet.1 z ↔ V.1 z.1 := Classical.choose_spec g.openSet.2
      Quot.mk _ ⟨V, (hV ⟨x, hx⟩).mp g.mem, (F.res (fun z hz => (hV z).mpr hz)).toFun g.val⟩)
    (fun g₁ g₂ ⟨W, hxW, h₁, h₂, heq⟩ => by
      let VW : OpenSet T := Classical.choose W.2
      have hVW : ∀ z : { y : X // P y }, W.1 z ↔ VW.1 z.1 := Classical.choose_spec W.2
      let V₁ : OpenSet T := Classical.choose g₁.openSet.2
      have hV₁ : ∀ z : { y : X // P y }, g₁.openSet.1 z ↔ V₁.1 z.1 := Classical.choose_spec g₁.openSet.2
      let V₂ : OpenSet T := Classical.choose g₂.openSet.2
      have hV₂ : ∀ z : { y : X // P y }, g₂.openSet.1 z ↔ V₂.1 z.1 := Classical.choose_spec g₂.openSet.2
      let V := openInter VW (openInter V₁ V₂)
      apply Quot.sound
      refine ⟨V, ⟨(hVW ⟨x, hx⟩).mp hxW, ⟨(hV₁ ⟨x, hx⟩).mp g₁.mem, (hV₂ ⟨x, hx⟩).mp g₂.mem⟩⟩,
        fun _ hy => hy.2.1, fun _ hy => hy.2.2, ?_⟩
      change (F.res _).toFun ((F.res _).toFun g₁.val) = (F.res _).toFun ((F.res _).toFun g₂.val)
      erw [F.res_comp, F.res_comp]
      have hres := congrArg (F.res (V := preimageOpen P V) (fun z hz => (hVW z).mpr hz.1)).toFun heq
      erw [F.res_comp, F.res_comp] at hres
      exact hres)

private theorem pfStalkToSub_fromSub {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    (P : X → Prop) (F : Shv KF (subspaceTop T P)) {x : X} (hx : P x) (q : Stalk F ⟨x, hx⟩) :
    pfStalkToSub P F hx (pfStalkFromSub P F hx q) = q := by
  induction q using Quot.ind with | _ g =>
  let V : OpenSet T := Classical.choose g.openSet.2
  have hV : ∀ z : { y : X // P y }, g.openSet.1 z ↔ V.1 z.1 := Classical.choose_spec g.openSet.2
  apply Quot.sound
  exact ⟨g.openSet, g.mem, fun z hz => (hV z).mp hz, fun _ h => h,
    by erw [F.res_comp, F.res_id]⟩

private theorem pfStalkFromSub_toSub {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    (P : X → Prop) (F : Shv KF (subspaceTop T P)) {x : X} (hx : P x)
    (q : Stalk (pushforwardShv P F) x) :
    pfStalkFromSub P F hx (pfStalkToSub P F hx q) = q := by
  induction q using Quot.ind with | _ g =>
  let V : OpenSet T := Classical.choose (preimageOpen P g.openSet).2
  have hV : ∀ z : { y : X // P y }, (preimageOpen P g.openSet).1 z ↔ V.1 z.1 :=
    Classical.choose_spec (preimageOpen P g.openSet).2
  apply Quot.sound
  refine ⟨openInter V g.openSet, ⟨(hV ⟨x, hx⟩).mp g.mem, g.mem⟩,
    fun _ h => h.1, fun _ h => h.2, ?_⟩
  change (F.res _).toFun ((F.res _).toFun g.val) = (F.res _).toFun g.val
  erw [F.res_comp]

private theorem pfStalkToSub_map {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    (P : X → Prop) {F G : Shv KF (subspaceTop T P)} (φ : ShvHom F G) {x : X} (hx : P x)
    (q : Stalk (pushforwardShv P F) x) :
    pfStalkToSub P G hx (stalkMap (pushforwardHom P φ) x q) =
      stalkMap φ ⟨x, hx⟩ (pfStalkToSub P F hx q) := by
  induction q using Quot.ind with | _ g => rfl

private theorem pfStalkToSub_zero {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    (P : X → Prop) (F : Shv KF (subspaceTop T P)) {x : X} (hx : P x) :
    pfStalkToSub P F hx (stalkZero (pushforwardShv P F) x) = stalkZero F ⟨x, hx⟩ := rfl

private theorem pushforward_mono_closed {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    (U : OpenSet T) {F G : Shv KF (subspaceTop T (fun x => ¬ U.1 x))}
    {φ : ShvHom F G} (hφ : IsMonoShv φ) :
    IsMonoShv (pushforwardHom (fun x => ¬ U.1 x) φ) := fun x a₁ a₂ h => by
  by_cases hx : U.1 x
  · exact Eq.trans (pushforward_stalk_zero_on_open U F hx a₁)
      (pushforward_stalk_zero_on_open U F hx a₂).symm
  · have h1 := congrArg (pfStalkToSub (fun y => ¬ U.1 y) G hx) h
    rw [pfStalkToSub_map, pfStalkToSub_map] at h1
    have h2 := hφ ⟨x, hx⟩ _ _ h1
    rw [← pfStalkFromSub_toSub (fun y => ¬ U.1 y) F hx a₁,
        ← pfStalkFromSub_toSub (fun y => ¬ U.1 y) F hx a₂, h2]

private theorem pushforward_exact_closed {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    (U : OpenSet T) {F G H : Shv KF (subspaceTop T (fun x => ¬ U.1 x))}
    {φ : ShvHom F G} {ψ : ShvHom G H} (hex : IsExactAt φ ψ) :
    IsExactAt (pushforwardHom (fun x => ¬ U.1 x) φ) (pushforwardHom (fun x => ¬ U.1 x) ψ) := fun x => by
  by_cases hx : U.1 x
  · refine ⟨fun a => pushforward_stalk_zero_on_open U H hx _, fun b _ => ?_⟩
    refine ⟨stalkZero (pushforwardShv (fun y => ¬ U.1 y) F) x, ?_⟩
    exact Eq.trans (pushforward_stalk_zero_on_open U G hx _)
      (pushforward_stalk_zero_on_open U G hx b).symm
  · refine ⟨fun a => ?_, fun b hb => ?_⟩
    · rw [← pfStalkFromSub_toSub (fun y => ¬ U.1 y) H hx (stalkMap _ x _),
          ← pfStalkFromSub_toSub (fun y => ¬ U.1 y) H hx (stalkZero _ x),
          pfStalkToSub_map, pfStalkToSub_map, pfStalkToSub_zero, (hex ⟨x, hx⟩).1]
    · have hb' : stalkMap ψ ⟨x, hx⟩ (pfStalkToSub (fun y => ¬ U.1 y) G hx b) = stalkZero H ⟨x, hx⟩ := by
        rw [← pfStalkToSub_map, hb, pfStalkToSub_zero]
      rcases (hex ⟨x, hx⟩).2 _ hb' with ⟨a', ha'⟩
      refine ⟨pfStalkFromSub (fun y => ¬ U.1 y) F hx a', ?_⟩
      rw [← pfStalkFromSub_toSub (fun y => ¬ U.1 y) G hx (stalkMap _ x _),
          ← pfStalkFromSub_toSub (fun y => ¬ U.1 y) G hx b,
          pfStalkToSub_map, pfStalkToSub_fromSub, ha']

private def pushforwardRes {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    (U : OpenSet T) (J : ShvResolution (ConstShv KF (subspaceTop T (fun x => ¬ U.1 x)))) :
    ShvResolution (ConstClosedShv KF T U) where
  obj := fun n => pushforwardShv (fun x => ¬ U.1 x) (J.obj n)
  aug := pushforwardHom (fun x => ¬ U.1 x) J.aug
  d := fun n => pushforwardHom (fun x => ¬ U.1 x) (J.d n)
  mono_aug := pushforward_mono_closed U J.mono_aug
  exact_zero := pushforward_exact_closed U J.exact_zero
  exact_succ := fun n => pushforward_exact_closed U (J.exact_succ n)

-- ============================================================================
-- 6. Part 3: Excision Sequence `0 → K_U → K_X → K_Z → 0` and Functorial
--    Short Exactness of the Godement Resolution
-- ============================================================================

private theorem openToConstHom_mono {K : Type u} (KF : KField K) {X : Type u} (T : TopSpace X)
    (U : OpenSet T) : IsMonoShv (openToConstHom KF T U) := fun x a₁ a₂ h => by
  induction a₁ using Quot.ind with | _ g₁ =>
  induction a₂ using Quot.ind with | _ g₂ =>
  rcases germRel_exact (ConstShv KF T) x h with ⟨W, hxW, h₁, h₂, heq⟩
  exact Quot.sound ⟨W, hxW, h₁, h₂, Subtype.ext heq⟩

private theorem excision_exact {K : Type u} (KF : KField K) {X : Type u} (T : TopSpace X)
    (U : OpenSet T) : IsExactAt (openToConstHom KF T U) (constToClosedHom KF T U) := fun x => ⟨
  fun a => by
    induction a using Quot.ind with | _ g =>
    apply Quot.sound
    refine ⟨g.openSet, g.mem, fun _ h => h, fun _ _ => trivial,
      Subtype.ext (funext fun z => g.val.2 ⟨z.1.1, z.2⟩ z.1.2)⟩,
  fun b hb => by
    induction b using Quot.ind with | _ g =>
    by_cases hx : U.1 x
    · let W := openInter g.openSet U
      let sW : ((ConstOpenShv KF T U).sec W).Carrier :=
        ⟨((ConstShv KF T).res (V := W) (fun _ h => h.1)).toFun g.val,
         fun y hy => False.elim (hy y.2.2)⟩
      refine ⟨Quot.mk _ ⟨W, ⟨g.mem, hx⟩, sW⟩, Quot.sound ⟨W, ⟨g.mem, hx⟩, fun _ h => h, fun _ h => h.1, rfl⟩⟩
    · rcases germRel_exact (ConstClosedShv KF T U) x hb with ⟨W₁, hx₁, h₁, _, heq1⟩
      rcases g.val.2 ⟨x, g.mem⟩ with ⟨W₂, hx₂, h₂, hconst⟩
      let W := openInter W₁ W₂
      have hgx0 : g.val.1 ⟨x, g.mem⟩ = KF.zero :=
        congrFun (congrArg Subtype.val heq1) ⟨⟨x, hx⟩, hx₁⟩
      refine ⟨stalkZero (ConstOpenShv KF T U) x,
        Quot.sound ⟨W, ⟨hx₁, hx₂⟩, fun _ _ => trivial, fun y hy => h₂ y hy.2,
          Subtype.ext (funext fun y => Eq.symm (Eq.trans (hconst y.1 y.2.2) hgx0))⟩⟩⟩

private theorem constToClosedHom_epi {K : Type u} (KF : KField K) {X : Type u} (T : TopSpace X)
    (U : OpenSet T) : IsEpiShv (constToClosedHom KF T U) := fun x b => by
  by_cases hx : U.1 x
  · refine ⟨stalkZero (ConstShv KF T) x, ?_⟩
    exact Eq.trans (pushforward_stalk_zero_on_open U _ hx _)
      (pushforward_stalk_zero_on_open U _ hx b).symm
  · induction b using Quot.ind with | _ g =>
    rcases g.val.2 ⟨⟨x, hx⟩, g.mem⟩ with ⟨WZ, hxWZ, hWZ, hconst⟩
    let c : K := g.val.1 ⟨⟨x, hx⟩, g.mem⟩
    let V : OpenSet T := Classical.choose WZ.2
    have hV : ∀ z : { y : X // ¬ U.1 y }, WZ.1 z ↔ V.1 z.1 := Classical.choose_spec WZ.2
    let sc : ((ConstShv KF T).sec (openUniv T)).Carrier :=
      ⟨fun _ => c, fun _ => ⟨openUniv T, trivial, fun _ h => h, fun _ _ => rfl⟩⟩
    refine ⟨Quot.mk _ ⟨openUniv T, trivial, sc⟩,
      Quot.sound ⟨openInter V g.openSet, ⟨(hV ⟨x, hx⟩).mp hxWZ, g.mem⟩,
        fun _ _ => trivial, fun _ h => h.2,
        Subtype.ext (funext fun z => (hconst z.1 ((hV z.1).mpr z.2.1)).symm)⟩⟩

private theorem godementMap0_sec_exact {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    {F₁ F₂ F₃ : Shv KF T} {φ : ShvHom F₁ F₂} {ψ : ShvHom F₂ F₃}
    (hφ : IsMonoShv φ) (hex : IsExactAt φ ψ) (hψ : IsEpiShv ψ) (U : OpenSet T) :
    let aG := (godementMap0 φ).app U
    let bG := (godementMap0 ψ).app U
    (∀ s₁ s₂, aG.toFun s₁ = aG.toFun s₂ → s₁ = s₂) ∧
    (∀ s, bG.toFun (aG.toFun s) = ((Godement0 F₃).sec U).zero) ∧
    (∀ t, bG.toFun t = ((Godement0 F₃).sec U).zero → ∃ s, aG.toFun s = t) ∧
    (∀ r, ∃ t, bG.toFun t = r) :=
  ⟨fun _ _ h => funext fun x => funext fun hx => hφ x _ _ (congrFun (congrFun h x) hx),
   fun s => funext fun x => funext fun hx => (hex x).1 (s x hx),
   fun t ht =>
     ⟨fun x hx => Classical.choose ((hex x).2 (t x hx) (congrFun (congrFun ht x) hx)),
      funext fun x => funext fun hx => Classical.choose_spec ((hex x).2 (t x hx) (congrFun (congrFun ht x) hx))⟩,
   fun r =>
     ⟨fun x hx => Classical.choose (hψ x (r x hx)),
      funext fun x => funext fun hx => Classical.choose_spec (hψ x (r x hx))⟩⟩

private theorem godementMap0_ses {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    {F₁ F₂ F₃ : Shv KF T} {φ : ShvHom F₁ F₂} {ψ : ShvHom F₂ F₃}
    (hφ : IsMonoShv φ) (hex : IsExactAt φ ψ) (hψ : IsEpiShv ψ) :
    IsMonoShv (godementMap0 φ) ∧
    IsExactAt (godementMap0 φ) (godementMap0 ψ) ∧
    IsEpiShv (godementMap0 ψ) :=
  ⟨fun x a₁ a₂ h => by
    induction a₁ using Quot.ind with | _ g₁ =>
    induction a₂ using Quot.ind with | _ g₂ =>
    rcases germRel_exact (Godement0 F₂) x h with ⟨W, hxW, h₁, h₂, heq⟩
    exact Quot.sound ⟨W, hxW, h₁, h₂, (godementMap0_sec_exact hφ hex hψ W).1 _ _ heq⟩,
   fun x => ⟨
    fun a => by
      induction a using Quot.ind with | _ g =>
      exact Quot.sound ⟨g.openSet, g.mem, fun _ h => h, fun _ _ => trivial,
        (godementMap0_sec_exact hφ hex hψ g.openSet).2.1 g.val⟩,
    fun b hb => by
      induction b using Quot.ind with | _ g =>
      rcases germRel_exact (Godement0 F₃) x hb with ⟨W, hxW, h₁, _, heq⟩
      rcases (godementMap0_sec_exact hφ hex hψ W).2.2.1 _ heq with ⟨s, hs⟩
      exact ⟨Quot.mk _ ⟨W, hxW, s⟩, Quot.sound ⟨W, hxW, fun _ h => h, h₁, hs⟩⟩⟩,
   fun x b => by
     induction b using Quot.ind with | _ g =>
     rcases (godementMap0_sec_exact hφ hex hψ g.openSet).2.2.2 g.val with ⟨t, ht⟩
     exact ⟨Quot.mk _ ⟨g.openSet, g.mem, t⟩,
       Quot.sound ⟨g.openSet, g.mem, fun _ h => h, fun _ h => h, ht⟩⟩⟩

private theorem cokerEvalStalk_cokerMap {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    {F₁ G₁ F₂ G₂ : Shv KF T} {φ₁ : ShvHom F₁ G₁} {φ₂ : ShvHom F₂ G₂}
    (fF : ShvHom F₁ F₂) (fG : ShvHom G₁ G₂)
    (hsq : ShvHom.comp fG φ₁ = ShvHom.comp φ₂ fF)
    (x : X) (b : Stalk G₁ x) :
    cokerEvalStalk φ₂ x (stalkMap (cokerMap fF fG hsq) x (stalkMap (cokerProj φ₁) x b)) =
      Quot.mk (CokerRel φ₂ x) (stalkMap fG x b) := by
  induction b using Quot.ind with | _ g => rfl

private theorem cokerMap_ses {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    {F₁ F₂ F₃ : Shv KF T} {φ : ShvHom F₁ F₂} {ψ : ShvHom F₂ F₃}
    (hφ : IsMonoShv φ) (hex : IsExactAt φ ψ) (hψ : IsEpiShv ψ) :
    let cφ := cokerMap φ (godementMap0 φ) (godementMap0_unit φ)
    let cψ := cokerMap ψ (godementMap0 ψ) (godementMap0_unit ψ)
    IsMonoShv cφ ∧ IsExactAt cφ cψ ∧ IsEpiShv cψ := by
  have ⟨hgφ, hgex, hgψ⟩ := godementMap0_ses hφ hex hψ
  let cφ := cokerMap φ (godementMap0 φ) (godementMap0_unit φ)
  let cψ := cokerMap ψ (godementMap0 ψ) (godementMap0_unit ψ)
  have hcomm_ηφ : ∀ x a, stalkMap (godementMap0 φ) x (stalkMap (godementUnit F₁) x a) =
      stalkMap (godementUnit F₂) x (stalkMap φ x a) := fun x a => by
    have h := congrFun (congrArg (fun u => stalkMap u x) (godementMap0_unit φ)) a
    rw [stalkMap_comp, stalkMap_comp] at h
    exact h
  have hcomm_ηψ : ∀ x a, stalkMap (godementMap0 ψ) x (stalkMap (godementUnit F₂) x a) =
      stalkMap (godementUnit F₃) x (stalkMap ψ x a) := fun x a => by
    have h := congrFun (congrArg (fun u => stalkMap u x) (godementMap0_unit ψ)) a
    rw [stalkMap_comp, stalkMap_comp] at h
    exact h
  refine ⟨fun x q₁ q₂ hq => ?_, fun x => ⟨fun q => ?_, fun q hq => ?_⟩, fun x q => ?_⟩
  · -- Injectivity of cφ (Snake Lemma)
    rcases cokerProj_epi (godementUnit F₁) x q₁ with ⟨b₁, rfl⟩
    rcases cokerProj_epi (godementUnit F₁) x q₂ with ⟨b₂, rfl⟩
    apply cokerEvalStalk_inj (godementUnit F₁) x
    have hev : (Quot.mk (CokerRel (godementUnit F₂) x) (stalkMap (godementMap0 φ) x b₁) :
        (CokerStalkVec (godementUnit F₂) x).Carrier) =
      Quot.mk _ (stalkMap (godementMap0 φ) x b₂) := by
      have h1 := congrArg (cokerEvalStalk (godementUnit F₂) x) hq
      erw [cokerEvalStalk_cokerMap, cokerEvalStalk_cokerMap] at h1
      exact h1
    rcases cokerRel_exact (godementUnit F₂) x hev with ⟨a₂, ha₂⟩
    have hψa2_zero : stalkMap ψ x a₂ = stalkZero F₃ x := by
      apply godementUnit_mono F₃ x
      rw [← hcomm_ηψ x a₂, ha₂]
      change (stalkLinMap (godementMap0 ψ) x).toFun _ = _
      rw [(stalkLinMap (godementMap0 ψ) x).map_add, klin_map_neg (stalkLinMap (godementMap0 ψ) x),
          show (stalkLinMap (godementMap0 ψ) x).toFun (stalkMap (godementMap0 φ) x b₁) =
            stalkZero (Godement0 F₃) x from (hgex x).1 b₁,
          show (stalkLinMap (godementMap0 ψ) x).toFun (stalkMap (godementMap0 φ) x b₂) =
            stalkZero (Godement0 F₃) x from (hgex x).1 b₂,
          kvec_neg_zero, kvec_add_zero,
          show stalkMap (godementUnit F₃) x (stalkZero F₃ x) = stalkZero (Godement0 F₃) x from
            klin_map_zero (stalkLinMap (godementUnit F₃) x)]
    rcases (hex x).2 a₂ hψa2_zero with ⟨a₁, ha₁⟩
    have hdiff : stalkMap (godementUnit F₁) x a₁ =
        (StalkVec (Godement0 F₁) x).add b₁ ((StalkVec (Godement0 F₁) x).neg b₂) := by
      apply hgφ x
      rw [hcomm_ηφ x a₁, ha₁, ha₂]
      change _ = (stalkLinMap (godementMap0 φ) x).toFun _
      rw [(stalkLinMap (godementMap0 φ) x).map_add, klin_map_neg (stalkLinMap (godementMap0 φ) x)]
      rfl
    have hqeq : (Quot.mk (CokerRel (godementUnit F₁) x) b₁ : (CokerStalkVec (godementUnit F₁) x).Carrier) =
        Quot.mk _ b₂ := Quot.sound ⟨a₁, hdiff⟩
    induction b₁ using Quot.ind with | _ gb₁ =>
    induction b₂ using Quot.ind with | _ gb₂ =>
    exact hqeq
  · -- cψ ∘ cφ = 0
    rcases cokerProj_epi (godementUnit F₁) x q with ⟨b₁, rfl⟩
    apply cokerEvalStalk_inj (godementUnit F₃) x
    have hc1 : stalkMap cφ x (stalkMap (cokerProj (godementUnit F₁)) x b₁) =
        stalkMap (cokerProj (godementUnit F₂)) x (stalkMap (godementMap0 φ) x b₁) := by
      have h := congrFun (congrArg (fun u => stalkMap u x)
        (cokerMap_comm φ (godementMap0 φ) (godementMap0_unit φ))) b₁
      rw [stalkMap_comp, stalkMap_comp] at h
      exact h
    rw [hc1]
    erw [cokerEvalStalk_cokerMap, (hgex x).1 b₁]
    rfl
  · -- ker cψ ⊆ im cφ (Snake Lemma)
    rcases cokerProj_epi (godementUnit F₂) x q with ⟨b₂, rfl⟩
    have hev : (Quot.mk (CokerRel (godementUnit F₃) x) (stalkMap (godementMap0 ψ) x b₂) :
        (CokerStalkVec (godementUnit F₃) x).Carrier) = (CokerStalkVec (godementUnit F₃) x).zero := by
      have h1 := congrArg (cokerEvalStalk (godementUnit F₃) x) hq
      erw [cokerEvalStalk_cokerMap] at h1
      exact h1
    rcases cokerRel_exact (godementUnit F₃) x hev with ⟨a₃, ha₃⟩
    erw [kvec_neg_zero, kvec_add_zero] at ha₃
    rcases hψ x a₃ with ⟨a₂, ha₂⟩
    let b₂' : Stalk (Godement0 F₂) x :=
      (StalkVec (Godement0 F₂) x).add b₂ ((StalkVec (Godement0 F₂) x).neg (stalkMap (godementUnit F₂) x a₂))
    have hb₂'_ker : stalkMap (godementMap0 ψ) x b₂' = stalkZero (Godement0 F₃) x := by
      change (stalkLinMap (godementMap0 ψ) x).toFun _ = _
      rw [(stalkLinMap (godementMap0 ψ) x).map_add, klin_map_neg (stalkLinMap (godementMap0 ψ) x)]
      change (StalkVec (Godement0 F₃) x).add (stalkMap (godementMap0 ψ) x b₂)
        ((StalkVec (Godement0 F₃) x).neg (stalkMap (godementMap0 ψ) x (stalkMap (godementUnit F₂) x a₂))) = _
      rw [hcomm_ηψ x a₂, ha₂, ha₃]
      exact kvec_add_right_neg (StalkVec (Godement0 F₃) x) _
    rcases (hgex x).2 b₂' hb₂'_ker with ⟨b₁, hb₁⟩
    refine ⟨stalkMap (cokerProj (godementUnit F₁)) x b₁, cokerEvalStalk_inj (godementUnit F₂) x _ _ ?_⟩
    erw [cokerEvalStalk_cokerMap, hb₁]
    have hrel : (Quot.mk (CokerRel (godementUnit F₂) x) b₂' : (CokerStalkVec (godementUnit F₂) x).Carrier) =
        Quot.mk _ b₂ := Quot.sound ⟨(StalkVec F₂ x).neg a₂, by
      change (stalkLinMap (godementUnit F₂) x).toFun ((StalkVec F₂ x).neg a₂) = _
      rw [klin_map_neg (stalkLinMap (godementUnit F₂) x)]
      change (StalkVec (Godement0 F₂) x).neg (stalkMap (godementUnit F₂) x a₂) =
        (StalkVec (Godement0 F₂) x).add
          ((StalkVec (Godement0 F₂) x).add b₂ ((StalkVec (Godement0 F₂) x).neg (stalkMap (godementUnit F₂) x a₂)))
          ((StalkVec (Godement0 F₂) x).neg b₂)
      rw [(StalkVec (Godement0 F₂) x).add_comm b₂, (StalkVec (Godement0 F₂) x).add_assoc,
          kvec_add_right_neg (StalkVec (Godement0 F₂) x), kvec_add_zero (StalkVec (Godement0 F₂) x)]⟩
    induction b₂ using Quot.ind with | _ gb₂ =>
    exact hrel
  · -- Surjectivity of cψ
    rcases cokerProj_epi (godementUnit F₃) x q with ⟨b₃, rfl⟩
    rcases hgψ x b₃ with ⟨b₂, hb₂⟩
    refine ⟨stalkMap (cokerProj (godementUnit F₂)) x b₂, cokerEvalStalk_inj (godementUnit F₃) x _ _ ?_⟩
    erw [cokerEvalStalk_cokerMap, hb₂]
    induction b₃ using Quot.ind with | _ gb₃ => rfl

private structure GodementIterSES {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    (F₁ F₂ F₃ : Shv KF T) (n : Nat) where
  f : ShvHom (godementIter n F₁) (godementIter n F₂)
  g : ShvHom (godementIter n F₂) (godementIter n F₃)
  mono : IsMonoShv f
  exact : IsExactAt f g
  epi : IsEpiShv g

private def buildGodementIterSES {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    {F₁ F₂ F₃ : Shv KF T} (φ : ShvHom F₁ F₂) (ψ : ShvHom F₂ F₃)
    (hφ : IsMonoShv φ) (hex : IsExactAt φ ψ) (hψ : IsEpiShv ψ) :
    (n : Nat) → GodementIterSES F₁ F₂ F₃ n
  | 0 => ⟨φ, ψ, hφ, hex, hψ⟩
  | n + 1 =>
    let prev := buildGodementIterSES φ ψ hφ hex hψ n
    let h := cokerMap_ses prev.mono prev.exact prev.epi
    ⟨cokerMap prev.f (godementMap0 prev.f) (godementMap0_unit prev.f),
     cokerMap prev.g (godementMap0 prev.g) (godementMap0_unit prev.g),
     h.1, h.2.1, h.2.2⟩

private theorem shvHom_comp_assoc {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    {A B C D : Shv KF T} (h : ShvHom C D) (g : ShvHom B C) (f : ShvHom A B) :
    ShvHom.comp (ShvHom.comp h g) f = ShvHom.comp h (ShvHom.comp g f) :=
  shvHom_ext fun _ _ => rfl

-- ============================================================================
-- 7. Part 4: Sierpiński Counterexample for `j_!` and Main Solution
-- ============================================================================

private def sierpinskiTop : TopSpace (ULift.{u} Bool) where
  IsOpen := fun W => W (ULift.up false) → W (ULift.up true)
  isOpen_univ := fun _ => trivial
  isOpen_inter := fun _ _ hU hV h => ⟨hU h.1, hV h.2⟩
  isOpen_sUnion := fun _ _ hF ⟨i, hi⟩ => ⟨i, hF i hi⟩

private def sierpinskiOpen : OpenSet sierpinskiTop.{u} :=
  ⟨fun x => x = ULift.up true, fun h => False.elim (Bool.noConfusion (congrArg ULift.down h))⟩

private theorem sierpinski_not_flabby {K : Type u} (KF : KField K) :
    ¬ IsFlabby (ConstOpenShv KF sierpinskiTop.{u} sierpinskiOpen.{u}) := by
  intro hfl
  let s : ((ConstOpenShv KF sierpinskiTop.{u} sierpinskiOpen.{u}).sec sierpinskiOpen.{u}).Carrier :=
    ⟨⟨fun _ => KF.one, fun x => ⟨sierpinskiOpen.{u}, x.2, fun _ h => h, fun _ _ => rfl⟩⟩,
     fun x hx => False.elim (hx x.2)⟩
  rcases hfl sierpinskiOpen.{u} s with ⟨g, hg⟩
  have hfalse : g.1.1 ⟨ULift.up false, trivial⟩ = KF.zero :=
    g.2 ⟨ULift.up false, trivial⟩ (fun h => Bool.noConfusion (congrArg ULift.down h))
  rcases g.1.2 ⟨ULift.up false, trivial⟩ with ⟨W, hWf, _, hconst⟩
  have hWt : W.1 (ULift.up true) := W.2 hWf
  have htrue0 : g.1.1 ⟨ULift.up true, trivial⟩ = KF.zero :=
    Eq.trans (hconst (ULift.up true) hWt) hfalse
  have htrue1 : g.1.1 ⟨ULift.up true, trivial⟩ = KF.one :=
    congrFun (congrArg (fun t => t.1.1) hg) ⟨ULift.up true, rfl⟩
  exact KF.zero_ne_one (Eq.trans htrue0.symm htrue1)

end OMA.P_mo_337645

theorem OMA.solution : type_of% @OMA.S_mo_337645.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Flabby injective (Godement) resolution for every sheaf `F`
    intro K KF X T F
    exact ⟨OMA.P_mo_337645.godementRes F, OMA.P_mo_337645.godementRes_flabby_inj F⟩
  · -- Part 2: Closed subset `Z = X \ U`: pushforward `i_* J•` of flabby injective resolution
    intro K KF X T U J hJ
    refine ⟨OMA.P_mo_337645.pushforwardRes U J,
      fun n => ⟨OMA.P_mo_337645.pushforward_flabby _ (hJ n).1,
                OMA.P_mo_337645.pushforward_injective _ (hJ n).2⟩,
      fun _ => rfl,
      fun _ => { toFun := id, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl },
      fun _ => { toFun := id, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl },
      fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  · -- Part 3: Open subset `U` and Excision sequence lifted to Godement resolutions
    intro K KF X T U
    have hmono := OMA.P_mo_337645.openToConstHom_mono KF T U
    have hex := OMA.P_mo_337645.excision_exact KF T U
    have hepi := OMA.P_mo_337645.constToClosedHom_epi KF T U
    let ses := OMA.P_mo_337645.buildGodementIterSES
      (OMA.S_mo_337645.openToConstHom KF T U)
      (OMA.S_mo_337645.constToClosedHom KF T U) hmono hex hepi
    refine ⟨hmono, hex, hepi,
      OMA.P_mo_337645.godementRes (OMA.S_mo_337645.ConstOpenShv KF T U),
      OMA.P_mo_337645.godementRes (OMA.S_mo_337645.ConstShv KF T),
      OMA.P_mo_337645.godementRes (OMA.S_mo_337645.ConstClosedShv KF T U),
      fun n => OMA.P_mo_337645.godementMap0 (ses n).f,
      fun n => OMA.P_mo_337645.godementMap0 (ses n).g,
      OMA.P_mo_337645.godementRes_flabby_inj _,
      OMA.P_mo_337645.godementRes_flabby_inj _,
      OMA.P_mo_337645.godementRes_flabby_inj _,
      OMA.P_mo_337645.godementMap0_unit _,
      OMA.P_mo_337645.godementMap0_unit _,
      fun n => by
        dsimp only [OMA.P_mo_337645.godementRes]
        erw [← OMA.P_mo_337645.shvHom_comp_assoc, OMA.P_mo_337645.godementMap0_unit,
             OMA.P_mo_337645.shvHom_comp_assoc,
             OMA.P_mo_337645.cokerMap_comm (ses n).f (OMA.P_mo_337645.godementMap0 (ses n).f)
               (OMA.P_mo_337645.godementMap0_unit (ses n).f),
             ← OMA.P_mo_337645.shvHom_comp_assoc],
      fun n => by
        dsimp only [OMA.P_mo_337645.godementRes]
        erw [← OMA.P_mo_337645.shvHom_comp_assoc, OMA.P_mo_337645.godementMap0_unit,
             OMA.P_mo_337645.shvHom_comp_assoc,
             OMA.P_mo_337645.cokerMap_comm (ses n).g (OMA.P_mo_337645.godementMap0 (ses n).g)
               (OMA.P_mo_337645.godementMap0_unit (ses n).g),
             ← OMA.P_mo_337645.shvHom_comp_assoc],
      fun n => OMA.P_mo_337645.godementMap0_sec_exact (ses n).mono (ses n).exact (ses n).epi
        (OMA.S_mo_337645.openUniv T)⟩
  · -- Part 4: Obstruction for `j_!` on the Sierpiński space
    exact ⟨ULift Bool, OMA.P_mo_337645.sierpinskiTop, OMA.P_mo_337645.sierpinskiOpen,
      ⟨ULift.up true, rfl⟩,
      ⟨ULift.up false, fun h => Bool.noConfusion (congrArg ULift.down h)⟩,
      fun _ KF => OMA.P_mo_337645.sierpinski_not_flabby KF⟩
