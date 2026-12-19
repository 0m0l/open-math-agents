import OMAStatements.S_mo_468114

namespace OMA.P_mo_468114

open OMA.S_mo_468114

private def starMul {G H : SmallGroup} : StarCarrier G H → StarCarrier G H → StarCarrier G H :=
  Quot.lift₂ (fun w₁ w₂ => starMk (.mul w₁ w₂))
    (fun _ _ _ h => Quot.sound (.mul_congr (.linked ⟨fun _ => rfl, fun _ => rfl⟩) h))
    (fun _ _ _ h => Quot.sound (.mul_congr h (.linked ⟨fun _ => rfl, fun _ => rfl⟩)))

private def starInv {G H : SmallGroup} : StarCarrier G H → StarCarrier G H :=
  Quot.lift (fun w => starMk (.inv w)) (fun _ _ h => Quot.sound (.inv_congr h))

private def starGroup (G H : SmallGroup) : SmallGroup where
  Carrier := StarCarrier G H
  mul := starMul
  one := starMk .one
  inv := starInv
  mul_assoc a b c := Quot.inductionOn a fun _ => Quot.inductionOn b fun _ =>
    Quot.inductionOn c fun _ => Quot.sound (.mul_assoc _ _ _)
  one_mul a := Quot.inductionOn a fun _ => Quot.sound (.one_mul _)
  mul_one a := Quot.inductionOn a fun _ => Quot.sound (.mul_one _)
  inv_mul_cancel a := Quot.inductionOn a fun _ => Quot.sound (.inv_mul _)
  mul_inv_cancel a := Quot.inductionOn a fun _ => Quot.sound (.mul_inv _)

private theorem mul_interchange (S : SmallGroup) (a b c d : S.Carrier)
    (hbc : S.mul b c = S.mul c b) :
    S.mul (S.mul a b) (S.mul c d) = S.mul (S.mul a c) (S.mul b d) := by
  rw [S.mul_assoc, ← S.mul_assoc b c d, hbc, S.mul_assoc c b d, ← S.mul_assoc a c]

private theorem evalG_starRel {G H : SmallGroup} (σ : GroupHom H G) {w v : Word G H}
    (h : StarRel G H w v) : evalG σ.toFun w = evalG σ.toFun v := by
  induction h with
  | linked hl => exact hl.1 σ.toFun
  | inl_one => rfl
  | inl_mul _ _ => rfl
  | inl_inv _ => rfl
  | inr_one => exact σ.map_one
  | inr_mul a b => exact σ.map_mul a b
  | inr_inv a => exact σ.map_inv a
  | mul_assoc _ _ _ => exact G.mul_assoc _ _ _
  | one_mul _ => exact G.one_mul _
  | mul_one _ => exact G.mul_one _
  | inv_mul _ => exact G.inv_mul_cancel _
  | mul_inv _ => exact G.mul_inv_cancel _
  | mul_congr _ _ ih₁ ih₂ => dsimp [evalG]; rw [ih₁, ih₂]
  | inv_congr _ ih => dsimp [evalG]; rw [ih]

private theorem evalH_starRel {G H : SmallGroup} (τ : GroupHom G H) {w v : Word G H}
    (h : StarRel G H w v) : evalH τ.toFun w = evalH τ.toFun v := by
  induction h with
  | linked hl => exact hl.2 τ.toFun
  | inl_one => exact τ.map_one
  | inl_mul a b => exact τ.map_mul a b
  | inl_inv a => exact τ.map_inv a
  | inr_one => rfl
  | inr_mul _ _ => rfl
  | inr_inv _ => rfl
  | mul_assoc _ _ _ => exact H.mul_assoc _ _ _
  | one_mul _ => exact H.one_mul _
  | mul_one _ => exact H.mul_one _
  | inv_mul _ => exact H.inv_mul_cancel _
  | mul_inv _ => exact H.mul_inv_cancel _
  | mul_congr _ _ ih₁ ih₂ => dsimp [evalH]; rw [ih₁, ih₂]
  | inv_congr _ ih => dsimp [evalH]; rw [ih]

private def starEvalGHom {G H : SmallGroup} (σ : GroupHom H G) : GroupHom (starGroup G H) G where
  toFun := Quot.lift (evalG σ.toFun) (fun _ _ h => evalG_starRel σ h)
  map_mul a b := Quot.inductionOn a fun _ => Quot.inductionOn b fun _ => rfl
  map_one := rfl
  map_inv a := Quot.inductionOn a fun _ => rfl

private def starEvalHHom {G H : SmallGroup} (τ : GroupHom G H) : GroupHom (starGroup G H) H where
  toFun := Quot.lift (evalH τ.toFun) (fun _ _ h => evalH_starRel τ h)
  map_mul a b := Quot.inductionOn a fun _ => Quot.inductionOn b fun _ => rfl
  map_one := rfl
  map_inv a := Quot.inductionOn a fun _ => rfl

private def trivHom (A B : SmallGroup) : GroupHom A B where
  toFun _ := B.one
  map_mul _ _ := (B.one_mul B.one).symm
  map_one := rfl
  map_inv _ := by
    have h : B.mul (B.inv B.one) B.one = B.one := B.inv_mul_cancel B.one
    rw [B.mul_one] at h; exact h.symm

private def iota1 (G H : SmallGroup) : GroupHom G (starGroup G H) where
  toFun g := starMk (.inl g)
  map_mul a b := Quot.sound (.inl_mul a b)
  map_one := Quot.sound .inl_one
  map_inv a := Quot.sound (.inl_inv a)

private def iota2 (G H : SmallGroup) : GroupHom H (starGroup G H) where
  toFun h := starMk (.inr h)
  map_mul a b := Quot.sound (.inr_mul a b)
  map_one := Quot.sound .inr_one
  map_inv a := Quot.sound (.inr_inv a)

private def projProd (G H : SmallGroup) : GroupHom (starGroup G H) (prodGroup G H) where
  toFun q := ((starEvalGHom (trivHom H G)).toFun q, (starEvalHHom (trivHom G H)).toFun q)
  map_mul a b := Quot.inductionOn a fun _ => Quot.inductionOn b fun _ => rfl
  map_one := rfl
  map_inv a := Quot.inductionOn a fun _ => rfl

private theorem starGroup_properties (G H : SmallGroup) :
    ∃ (S : SmallGroup) (hS : S.Carrier = StarCarrier G H),
      ∃ (ι₁ : GroupHom G S) (ι₂ : GroupHom H S) (Φ : GroupHom S (prodGroup G H)),
        (∀ g, hS ▸ ι₁.toFun g = starMk (.inl g)) ∧
        (∀ h, hS ▸ ι₂.toFun h = starMk (.inr h)) ∧
        (∀ σ : GroupHom H G, ∃ e : GroupHom S G,
          (∀ g, e.toFun (ι₁.toFun g) = g) ∧ (∀ h, e.toFun (ι₂.toFun h) = σ.toFun h)) ∧
        (∀ τ : GroupHom G H, ∃ e : GroupHom S H,
          (∀ g, e.toFun (ι₁.toFun g) = τ.toFun g) ∧ (∀ h, e.toFun (ι₂.toFun h) = h)) ∧
        Function.Injective ι₁.toFun ∧
        Function.Injective ι₂.toFun ∧
        Function.Surjective Φ.toFun ∧
        (∀ g, Φ.toFun (ι₁.toFun g) = (g, H.one)) ∧
        (∀ h, Φ.toFun (ι₂.toFun h) = (G.one, h)) ∧
        (∀ g h, IsCentral G g → IsCentral H h →
          S.mul (ι₁.toFun g) (ι₂.toFun h) = S.mul (ι₂.toFun h) (ι₁.toFun g)) ∧
        (∀ g₁ g₂ h₁ h₂, IsCentral G g₁ → IsCentral G g₂ → IsCentral H h₁ → IsCentral H h₂ →
          S.mul (S.mul (ι₁.toFun g₁) (ι₂.toFun h₁)) (S.mul (ι₁.toFun g₂) (ι₂.toFun h₂)) =
            S.mul (ι₁.toFun (G.mul g₁ g₂)) (ι₂.toFun (H.mul h₁ h₂))) ∧
        (∀ g₁ g₂ h₁ h₂,
          S.mul (ι₁.toFun g₁) (ι₂.toFun h₁) = S.mul (ι₁.toFun g₂) (ι₂.toFun h₂) →
            g₁ = g₂ ∧ h₁ = h₂) ∧
        ((∀ a b, G.mul a b = G.mul b a) → (∀ a b, H.mul a b = H.mul b a) →
          Function.Bijective Φ.toFun) := by
  refine ⟨starGroup G H, rfl, iota1 G H, iota2 G H, projProd G H,
    fun _ => rfl, fun _ => rfl,
    fun σ => ⟨starEvalGHom σ, fun _ => rfl, fun _ => rfl⟩,
    fun τ => ⟨starEvalHHom τ, fun _ => rfl, fun _ => rfl⟩,
    ?_, ?_, ?_, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro g₁ g₂ h
    exact congrArg Prod.fst (congrArg (projProd G H).toFun h)
  · intro h₁ h₂ h
    exact congrArg Prod.snd (congrArg (projProd G H).toFun h)
  · intro ⟨g, h⟩
    refine ⟨(starGroup G H).mul ((iota1 G H).toFun g) ((iota2 G H).toFun h), ?_⟩
    exact Prod.ext (G.mul_one g) (H.one_mul h)
  · intro g h hg hh
    exact Quot.sound (.linked ⟨fun σ => hg (σ h), fun τ => (hh (τ g)).symm⟩)
  · intro g₁ g₂ h₁ h₂ _ hg₂ hh₁ _
    have hcomm : (starGroup G H).mul ((iota2 G H).toFun h₁) ((iota1 G H).toFun g₂) =
        (starGroup G H).mul ((iota1 G H).toFun g₂) ((iota2 G H).toFun h₁) :=
      (Quot.sound (.linked ⟨fun σ => hg₂ (σ h₁), fun τ => (hh₁ (τ g₂)).symm⟩)).symm
    exact (mul_interchange (starGroup G H) _ _ _ _ hcomm).trans
      (by rw [(iota1 G H).map_mul, (iota2 G H).map_mul])
  · intro g₁ g₂ h₁ h₂ h
    have hp := congrArg (projProd G H).toFun h
    have h1 : G.mul g₁ G.one = G.mul g₂ G.one := congrArg Prod.fst hp
    have h2 : H.mul H.one h₁ = H.mul H.one h₂ := congrArg Prod.snd hp
    rw [G.mul_one, G.mul_one] at h1
    rw [H.one_mul, H.one_mul] at h2
    exact ⟨h1, h2⟩
  · intro hGc hHc
    refine ⟨?_, fun ⟨g, h⟩ => ⟨(starGroup G H).mul ((iota1 G H).toFun g) ((iota2 G H).toFun h),
      Prod.ext (G.mul_one g) (H.one_mul h)⟩⟩
    have hword : ∀ w : Word G H,
        starMk w = (starGroup G H).mul ((iota1 G H).toFun (evalG (fun _ => G.one) w))
          ((iota2 G H).toFun (evalH (fun _ => H.one) w)) := by
      intro w
      induction w with
      | one =>
        symm
        dsimp [evalG, evalH]
        rw [(iota1 G H).map_one, (iota2 G H).map_one, (starGroup G H).one_mul]
        rfl
      | inl g =>
        symm
        dsimp [evalG, evalH]
        rw [(iota2 G H).map_one, (starGroup G H).mul_one]
        rfl
      | inr h =>
        symm
        dsimp [evalG, evalH]
        rw [(iota1 G H).map_one, (starGroup G H).one_mul]
        rfl
      | mul w₁ w₂ ih₁ ih₂ =>
        change (starGroup G H).mul (starMk w₁) (starMk w₂) = _
        rw [ih₁, ih₂]
        have hcomm : (starGroup G H).mul ((iota2 G H).toFun (evalH (fun _ => H.one) w₁))
            ((iota1 G H).toFun (evalG (fun _ => G.one) w₂)) =
            (starGroup G H).mul ((iota1 G H).toFun (evalG (fun _ => G.one) w₂))
            ((iota2 G H).toFun (evalH (fun _ => H.one) w₁)) :=
          Quot.sound (.linked ⟨fun _ => hGc _ _, fun _ => hHc _ _⟩)
        exact (mul_interchange (starGroup G H) _ _ _ _ hcomm).trans
          (by dsimp [evalG, evalH]; rw [(iota1 G H).map_mul, (iota2 G H).map_mul])
      | inv w ih =>
        change (starGroup G H).inv (starMk w) = _
        rw [ih]
        dsimp [evalG, evalH]
        have hcomm : (starGroup G H).mul ((iota1 G H).toFun (G.inv (evalG (fun _ => G.one) w)))
            ((iota2 G H).toFun (H.inv (evalH (fun _ => H.one) w))) =
            (starGroup G H).mul ((iota2 G H).toFun (H.inv (evalH (fun _ => H.one) w)))
            ((iota1 G H).toFun (G.inv (evalG (fun _ => G.one) w))) :=
          Quot.sound (.linked ⟨fun _ => hGc _ _, fun _ => hHc _ _⟩)
        have hinv_eq : ∀ a b : (starGroup G H).Carrier,
            (starGroup G H).mul a b = (starGroup G H).one → a = (starGroup G H).inv b :=
          fun a b hab => by
            calc a = (starGroup G H).mul a (starGroup G H).one := ((starGroup G H).mul_one a).symm
              _ = (starGroup G H).mul a ((starGroup G H).mul b ((starGroup G H).inv b)) := by
                  rw [(starGroup G H).mul_inv_cancel]
              _ = (starGroup G H).mul ((starGroup G H).mul a b) ((starGroup G H).inv b) :=
                  ((starGroup G H).mul_assoc a b _).symm
              _ = (starGroup G H).inv b := by rw [hab, (starGroup G H).one_mul]
        symm
        apply hinv_eq
        rw [hcomm, (starGroup G H).mul_assoc, ← (starGroup G H).mul_assoc ((iota1 G H).toFun _),
          ← (iota1 G H).map_mul, G.inv_mul_cancel, (iota1 G H).map_one, (starGroup G H).one_mul,
          ← (iota2 G H).map_mul, H.inv_mul_cancel, (iota2 G H).map_one]
    intro a b hab
    refine Quot.inductionOn a (fun wa => Quot.inductionOn b fun wb h => ?_) hab
    have h1 : evalG (fun _ => G.one) wa = evalG (fun _ => G.one) wb := congrArg Prod.fst h
    have h2 : evalH (fun _ => H.one) wa = evalH (fun _ => H.one) wb := congrArg Prod.snd h
    have hmid : (starGroup G H).mul ((iota1 G H).toFun (evalG (fun _ => G.one) wa))
        ((iota2 G H).toFun (evalH (fun _ => H.one) wa)) =
        (starGroup G H).mul ((iota1 G H).toFun (evalG (fun _ => G.one) wb))
        ((iota2 G H).toFun (evalH (fun _ => H.one) wb)) := by rw [h1, h2]
    exact (hword wa).trans (hmid.trans (hword wb).symm)

end OMA.P_mo_468114

open OMA.S_mo_468114 OMA.P_mo_468114 in
theorem OMA.solution : type_of% @OMA.S_mo_468114.main :=
  starGroup_properties
