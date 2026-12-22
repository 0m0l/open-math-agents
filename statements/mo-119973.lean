import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_119973

/-- A semantic framework of vocabularies, vocabulary expansions, structures, and reducts. -/
structure VocSystem where
  Voc : Type
  SubVoc : Voc → Voc → Type
  subId : ∀ τ : Voc, SubVoc τ τ
  subComp : ∀ {τ σ ρ : Voc}, SubVoc τ σ → SubVoc σ ρ → SubVoc τ ρ
  Str : Voc → Type
  reduct : ∀ {τ σ : Voc}, SubVoc τ σ → Str σ → Str τ
  reduct_id : ∀ {τ : Voc} (M : Str τ), reduct (subId τ) M = M
  reduct_comp : ∀ {τ σ ρ : Voc} (h₁ : SubVoc τ σ) (h₂ : SubVoc σ ρ) (M : Str ρ),
    reduct (subComp h₁ h₂) M = reduct h₁ (reduct h₂ M)

/-- An abstract logic over a vocabulary system V with Boolean connectives and reduct compatibility. -/
structure AbstractLogic (V : VocSystem) where
  Sent : V.Voc → Type
  Sat : ∀ {τ : V.Voc}, V.Str τ → Sent τ → Prop
  neg : ∀ {τ : V.Voc}, Sent τ → Sent τ
  sat_neg : ∀ {τ : V.Voc} (M : V.Str τ) (φ : Sent τ), Sat M (neg φ) ↔ ¬ Sat M φ
  conj : ∀ {τ : V.Voc}, Sent τ → Sent τ → Sent τ
  sat_conj : ∀ {τ : V.Voc} (M : V.Str τ) (φ ψ : Sent τ),
    Sat M (conj φ ψ) ↔ (Sat M φ ∧ Sat M ψ)
  embed : ∀ {τ σ : V.Voc}, V.SubVoc τ σ → Sent τ → Sent σ
  sat_embed : ∀ {τ σ : V.Voc} (h : V.SubVoc τ σ) (M : V.Str σ) (φ : Sent τ),
    Sat M (embed h φ) ↔ Sat (V.reduct h M) φ

/-- An elementary class EC(L) in vocabulary τ: defined by a single τ-sentence. -/
def IsEC {V : VocSystem} (L : AbstractLogic V) {τ : V.Voc} (K : V.Str τ → Prop) : Prop :=
  ∃ φ : L.Sent τ, ∀ M : V.Str τ, K M ↔ L.Sat M φ

/-- A projective class PC(L) in vocabulary τ: the reduct of an elementary class in some expansion σ. -/
def IsPC {V : VocSystem} (L : AbstractLogic V) {τ : V.Voc} (K : V.Str τ → Prop) : Prop :=
  ∃ (σ : V.Voc) (h : V.SubVoc τ σ) (φ : L.Sent σ),
    ∀ M : V.Str τ, K M ↔ ∃ M' : V.Str σ, V.reduct h M' = M ∧ L.Sat M' φ

/-- A Boolean-valued class K : Str τ → Bool is in Δ(L) when both K = true and K = false are PC(L). -/
def IsDelta {V : VocSystem} (L : AbstractLogic V) {τ : V.Voc} (K : V.Str τ → Bool) : Prop :=
  IsPC L (fun M => K M = true) ∧ IsPC L (fun M => K M = false)

/-- Regularity closure assumptions on Δ(L) classes (closure under conjunction and reduct pullback),
allowing constructive formation of the Δ-closure logic Δ(L). -/
structure DeltaRegular {V : VocSystem} (L : AbstractLogic V) : Prop where
  conj_closed : ∀ {τ : V.Voc} (K₁ K₂ : V.Str τ → Bool),
    IsDelta L K₁ → IsDelta L K₂ → IsDelta L (fun M => Bool.and (K₁ M) (K₂ M))
  reduct_closed : ∀ {τ σ : V.Voc} (h : V.SubVoc τ σ) (K : V.Str τ → Bool),
    IsDelta L K → IsDelta L (fun M => K (V.reduct h M))

/-- A Δ-closure sentence in vocabulary τ: a Boolean class witnessed to lie in Δ(L). -/
structure DeltaSent {V : VocSystem} (L : AbstractLogic V) (τ : V.Voc) where
  cls : V.Str τ → Bool
  isDelta : IsDelta L cls

/-- The Δ-closure abstract logic Δ(L) constructed from any Δ-regular abstract logic L. -/
def deltaClosure {V : VocSystem} (L : AbstractLogic V) (hreg : DeltaRegular L) :
    AbstractLogic V where
  Sent τ := DeltaSent L τ
  Sat M d := d.cls M = true
  neg d :=
    { cls := fun M => Bool.not (d.cls M)
      isDelta :=
        ⟨by
           rcases d.isDelta.2 with ⟨σ, h, φ, hspec⟩
           refine ⟨σ, h, φ, fun M => ?_⟩
           dsimp only
           cases hc : d.cls M with
           | false =>
             constructor
             · intro _; exact (hspec M).mp hc
             · intro _; rfl
           | true =>
             constructor
             · intro h1; exact Bool.noConfusion h1
             · intro hex; exact Bool.noConfusion (hc.symm.trans ((hspec M).mpr hex)),
         by
           rcases d.isDelta.1 with ⟨σ, h, φ, hspec⟩
           refine ⟨σ, h, φ, fun M => ?_⟩
           dsimp only
           cases hc : d.cls M with
           | false =>
             constructor
             · intro h1; exact Bool.noConfusion h1
             · intro hex; exact Bool.noConfusion (hc.symm.trans ((hspec M).mpr hex))
           | true =>
             constructor
             · intro _; exact (hspec M).mp hc
             · intro _; rfl⟩ }
  sat_neg M d := by
    dsimp only
    cases d.cls M with
    | false =>
      constructor
      · intro _ h1; exact Bool.noConfusion h1
      · intro _; rfl
    | true =>
      constructor
      · intro h1; exact Bool.noConfusion h1
      · intro hn; exact False.elim (hn rfl)
  conj d₁ d₂ :=
    { cls := fun M => Bool.and (d₁.cls M) (d₂.cls M)
      isDelta := hreg.conj_closed d₁.cls d₂.cls d₁.isDelta d₂.isDelta }
  sat_conj M d₁ d₂ := by
    dsimp only; rw [show (d₁.cls M && d₂.cls M) = Bool.and (d₁.cls M) (d₂.cls M) from rfl]; cases d₁.cls M <;> cases d₂.cls M <;> constructor
    · intro h; exact Bool.noConfusion h
    · rintro ⟨h, _⟩; exact Bool.noConfusion h
    · intro h; exact Bool.noConfusion h
    · rintro ⟨h, _⟩; exact Bool.noConfusion h
    · intro h; exact Bool.noConfusion h
    · rintro ⟨_, h⟩; exact Bool.noConfusion h
    · intro _; exact ⟨rfl, rfl⟩
    · intro _; rfl
  embed h d :=
    { cls := fun M => d.cls (V.reduct h M)
      isDelta := hreg.reduct_closed h d.cls d.isDelta }
  sat_embed _ _ _ := Iff.rfl

/-- Logic L' extends L on Boolean classes if every Boolean EC(L) class is EC(L'). -/
def ExtendsBool {V : VocSystem} (L L' : AbstractLogic V) : Prop :=
  ∀ (τ : V.Voc) (K : V.Str τ → Bool),
    IsEC L (fun M => K M = true) → IsEC L' (fun M => K M = true)

/-- Δ-interpolation (Suslin-Kleene / Δ(L) = L on Boolean classes):
every Δ(L) class is already EC(L). -/
def HasDeltaInterp {V : VocSystem} (L : AbstractLogic V) : Prop :=
  ∀ (τ : V.Voc) (K : V.Str τ → Bool), IsDelta L K → IsEC L (fun M => K M = true)

/-- Craig / PC-separation interpolation: any two disjoint PC(L) classes are separated by an EC(L) sentence. -/
def HasCraigInterp {V : VocSystem} (L : AbstractLogic V) : Prop :=
  ∀ (τ : V.Voc) (K₁ K₂ : V.Str τ → Prop),
    IsPC L K₁ → IsPC L K₂ → (∀ M : V.Str τ, ¬ (K₁ M ∧ K₂ M)) →
    ∃ φ : L.Sent τ, (∀ M : V.Str τ, K₁ M → L.Sat M φ) ∧ (∀ M : V.Str τ, K₂ M → ¬ L.Sat M φ)

/-- Lindstrom maximality of L for a property P of abstract logics:
P L holds, and any extension L' satisfying P L' adds no new Boolean elementary classes over L. -/
def IsLindstromMaximal {V : VocSystem} (P : AbstractLogic V → Prop) (L : AbstractLogic V) : Prop :=
  P L ∧ ∀ L' : AbstractLogic V, ExtendsBool L L' → P L' → ExtendsBool L' L

/-- Three-element structure space {a, b, c} for finite separation witnesses. -/
inductive Fin3 : Type where
  | a : Fin3
  | b : Fin3
  | c : Fin3

/-- Concrete 2-vocabulary system: false = base vocabulary (Str = Fin3),
true = expanded vocabulary (Str = Fin3 × Bool), reduct = Prod.fst. -/
def Fin3Voc : VocSystem where
  Voc := Bool
  SubVoc τ σ := PLift (τ = false ∨ σ = true)
  subId τ := ⟨by cases τ with | false => exact Or.inl rfl | true => exact Or.inr rfl⟩
  subComp {τ σ ρ} h₁ h₂ := ⟨by
    rcases h₁.down with h1 | h1
    · exact Or.inl h1
    · rcases h₂.down with h2 | h2
      · rw [h1] at h2; exact Bool.noConfusion h2
      · exact Or.inr h2⟩
  Str τ := match τ with | false => Fin3 | true => Fin3 × Bool
  reduct {τ σ} h M :=
    match τ, σ, h, M with
    | false, false, _, M => M
    | false, true, _, M => M.1
    | true, true, _, M => M
    | true, false, h, _ =>
      False.elim (by rcases h.down with h1 | h1 <;> exact Bool.noConfusion h1)
  reduct_id {τ} M := by cases τ <;> rfl
  reduct_comp {τ σ ρ} h₁ h₂ M := by
    cases τ <;> cases σ <;> cases ρ
    · rfl
    · rfl
    · rcases h₂.down with h | h <;> exact Bool.noConfusion h
    · rfl
    · rcases h₁.down with h | h <;> exact Bool.noConfusion h
    · rcases h₁.down with h | h <;> exact Bool.noConfusion h
    · rcases h₂.down with h | h <;> exact Bool.noConfusion h
    · rfl

/-- Satisfaction of a 3-bit atom mask (m_a, m_b, m_rest) on Fin3 × Bool,
where atoms are {(a, true)}, {(b, true)}, and the complement of their union. -/
def gapSatTrue (p : Fin3 × Bool) (m : Bool × Bool × Bool) : Prop :=
  match p with
  | (Fin3.a, true) => m.1 = true
  | (Fin3.b, true) => m.2.1 = true
  | _ => m.2.2 = true

/-- Contrast Witness (GapLogic): a genuine Boolean abstract logic over Fin3Voc whose
base EC classes are {∅, Fin3}, while base PC classes are {∅, {a}, {b}, {a, b}, Fin3}.
Satisfies Δ-interpolation (HasDeltaInterp) yet strictly fails Craig interpolation (¬ HasCraigInterp). -/
def GapLogic : AbstractLogic Fin3Voc where
  Sent τ := match τ with | false => Bool | true => Bool × Bool × Bool
  Sat {τ} M φ :=
    match τ, M, φ with
    | false, _, b => b = true
    | true, p, m => gapSatTrue p m
  neg {τ} φ :=
    match τ, φ with
    | false, b => Bool.not b
    | true, (m1, m2, m3) => (Bool.not m1, Bool.not m2, Bool.not m3)
  sat_neg {τ} M φ := by
    cases τ
    · cases φ with
      | false =>
        constructor
        · intro _ h; exact Bool.noConfusion h
        · intro _; rfl
      | true =>
        constructor
        · intro h; exact Bool.noConfusion h
        · intro hn; exact False.elim (hn rfl)
    · rcases M with ⟨x, y⟩
      rcases φ with ⟨m1, m2, m3⟩
      cases x <;> cases y
      · cases m3 <;> constructor
        · intro _ h; exact Bool.noConfusion h
        · intro _; rfl
        · intro h; exact Bool.noConfusion h
        · intro hn; exact False.elim (hn rfl)
      · cases m1 <;> constructor
        · intro _ h; exact Bool.noConfusion h
        · intro _; rfl
        · intro h; exact Bool.noConfusion h
        · intro hn; exact False.elim (hn rfl)
      · cases m3 <;> constructor
        · intro _ h; exact Bool.noConfusion h
        · intro _; rfl
        · intro h; exact Bool.noConfusion h
        · intro hn; exact False.elim (hn rfl)
      · cases m2 <;> constructor
        · intro _ h; exact Bool.noConfusion h
        · intro _; rfl
        · intro h; exact Bool.noConfusion h
        · intro hn; exact False.elim (hn rfl)
      · cases m3 <;> constructor
        · intro _ h; exact Bool.noConfusion h
        · intro _; rfl
        · intro h; exact Bool.noConfusion h
        · intro hn; exact False.elim (hn rfl)
      · cases m3 <;> constructor
        · intro _ h; exact Bool.noConfusion h
        · intro _; rfl
        · intro h; exact Bool.noConfusion h
        · intro hn; exact False.elim (hn rfl)
  conj {τ} φ ψ :=
    match τ, φ, ψ with
    | false, b1, b2 => Bool.and b1 b2
    | true, (a1, a2, a3), (b1, b2, b3) => (Bool.and a1 b1, Bool.and a2 b2, Bool.and a3 b3)
  sat_conj {τ} M φ ψ := by
    cases τ
    · cases φ <;> cases ψ <;> constructor
      · intro h; exact Bool.noConfusion h
      · rintro ⟨h, _⟩; exact Bool.noConfusion h
      · intro h; exact Bool.noConfusion h
      · rintro ⟨h, _⟩; exact Bool.noConfusion h
      · intro h; exact Bool.noConfusion h
      · rintro ⟨_, h⟩; exact Bool.noConfusion h
      · intro _; exact ⟨rfl, rfl⟩
      · intro _; rfl
    · rcases M with ⟨x, y⟩
      rcases φ with ⟨a1, a2, a3⟩
      rcases ψ with ⟨b1, b2, b3⟩
      cases x <;> cases y
      · cases a3 <;> cases b3 <;> constructor <;>
          first | (intro h; exact Bool.noConfusion h)
                | (rintro ⟨h, _⟩; exact Bool.noConfusion h)
                | (rintro ⟨_, h⟩; exact Bool.noConfusion h)
                | (intro _; exact ⟨rfl, rfl⟩)
                | (intro _; rfl)
      · cases a1 <;> cases b1 <;> constructor <;>
          first | (intro h; exact Bool.noConfusion h)
                | (rintro ⟨h, _⟩; exact Bool.noConfusion h)
                | (rintro ⟨_, h⟩; exact Bool.noConfusion h)
                | (intro _; exact ⟨rfl, rfl⟩)
                | (intro _; rfl)
      · cases a3 <;> cases b3 <;> constructor <;>
          first | (intro h; exact Bool.noConfusion h)
                | (rintro ⟨h, _⟩; exact Bool.noConfusion h)
                | (rintro ⟨_, h⟩; exact Bool.noConfusion h)
                | (intro _; exact ⟨rfl, rfl⟩)
                | (intro _; rfl)
      · cases a2 <;> cases b2 <;> constructor <;>
          first | (intro h; exact Bool.noConfusion h)
                | (rintro ⟨h, _⟩; exact Bool.noConfusion h)
                | (rintro ⟨_, h⟩; exact Bool.noConfusion h)
                | (intro _; exact ⟨rfl, rfl⟩)
                | (intro _; rfl)
      · cases a3 <;> cases b3 <;> constructor <;>
          first | (intro h; exact Bool.noConfusion h)
                | (rintro ⟨h, _⟩; exact Bool.noConfusion h)
                | (rintro ⟨_, h⟩; exact Bool.noConfusion h)
                | (intro _; exact ⟨rfl, rfl⟩)
                | (intro _; rfl)
      · cases a3 <;> cases b3 <;> constructor <;>
          first | (intro h; exact Bool.noConfusion h)
                | (rintro ⟨h, _⟩; exact Bool.noConfusion h)
                | (rintro ⟨_, h⟩; exact Bool.noConfusion h)
                | (intro _; exact ⟨rfl, rfl⟩)
                | (intro _; rfl)
  embed {τ σ} h φ :=
    match τ, σ, h, φ with
    | false, false, _, b => b
    | false, true, _, b => (b, b, b)
    | true, true, _, m => m
    | true, false, h, _ =>
      False.elim (by rcases h.down with h1 | h1 <;> exact Bool.noConfusion h1)
  sat_embed {τ σ} h M φ := by
    cases τ <;> cases σ
    · exact Iff.rfl
    · rcases M with ⟨x, y⟩
      cases x <;> cases y <;> exact Iff.rfl
    · rcases h.down with h1 | h1 <;> exact Bool.noConfusion h1
    · exact Iff.rfl

/-- Positive Witness (CompleteFin3Logic): full Boolean logic over Fin3Voc where every
Boolean predicate is elementary; satisfies both Craig interpolation and Δ-interpolation. -/
def CompleteFin3Logic : AbstractLogic Fin3Voc where
  Sent τ := Fin3Voc.Str τ → Bool
  Sat M φ := φ M = true
  neg φ := fun M => Bool.not (φ M)
  sat_neg M φ := by
    dsimp only; cases φ M with
    | false =>
      constructor
      · intro _ h; exact Bool.noConfusion h
      · intro _; rfl
    | true =>
      constructor
      · intro h; exact Bool.noConfusion h
      · intro hn; exact False.elim (hn rfl)
  conj φ ψ := fun M => Bool.and (φ M) (ψ M)
  sat_conj M φ ψ := by
    dsimp only; cases φ M <;> cases ψ M <;> constructor
    · intro h; exact Bool.noConfusion h
    · rintro ⟨h, _⟩; exact Bool.noConfusion h
    · intro h; exact Bool.noConfusion h
    · rintro ⟨h, _⟩; exact Bool.noConfusion h
    · intro h; exact Bool.noConfusion h
    · rintro ⟨_, h⟩; exact Bool.noConfusion h
    · intro _; exact ⟨rfl, rfl⟩
    · intro _; rfl
  embed h φ := fun M => φ (Fin3Voc.reduct h M)
  sat_embed _ _ _ := Iff.rfl

/-- Main theorem for mo-119973 (Using Lindstrom's theorem to prove Craig interpolation):
(1a) Every Boolean elementary class EC(L) lies in Δ(L), and Δ(L) extends L while realizing
     every Δ(L) class as elementary;
(1b) Craig interpolation implies Δ-interpolation (HasCraigInterp L → HasDeltaInterp L);
(1c) Lindstrom maximality for any property P preserved under Δ-closure implies
     Δ-interpolation (Δ(L) = L);
(2a) Positive witness: CompleteFin3Logic satisfies both HasCraigInterp and HasDeltaInterp;
(2b) Sharp separation witness: GapLogic satisfies HasDeltaInterp yet strictly fails
     HasCraigInterp — proving that Lindstrom maximality / Δ-closure collapse alone does
     not automatically yield full Craig interpolation. -/
theorem main :
    -- (1a) EC(L) ⊆ Δ(L) and Δ(L) extends L while making all Δ(L) classes elementary
    (∀ (V : VocSystem) (L : AbstractLogic V) (τ : V.Voc) (K : V.Str τ → Bool),
      IsEC L (fun M => K M = true) → IsDelta L K) ∧
    (∀ (V : VocSystem) (L : AbstractLogic V) (hreg : DeltaRegular L),
      ExtendsBool L (deltaClosure L hreg) ∧
      ∀ (τ : V.Voc) (K : V.Str τ → Bool),
        IsDelta L K → IsEC (deltaClosure L hreg) (fun M => K M = true)) ∧
    -- (1b) Craig interpolation implies Δ-interpolation
    (∀ (V : VocSystem) (L : AbstractLogic V),
      HasCraigInterp L → HasDeltaInterp L) ∧
    -- (1c) Lindstrom maximality for any Δ-preserved property P implies Δ-interpolation
    (∀ (V : VocSystem) (P : AbstractLogic V → Prop) (L : AbstractLogic V)
        (hreg : DeltaRegular L),
      IsLindstromMaximal P L →
      (P L → P (deltaClosure L hreg)) →
      HasDeltaInterp L) ∧
    -- (2a) Positive witness: CompleteFin3Logic has both Craig and Δ-interpolation
    (HasCraigInterp CompleteFin3Logic ∧ HasDeltaInterp CompleteFin3Logic) ∧
    -- (2b) Sharp separation witness: GapLogic has Δ-interpolation but NOT Craig interpolation
    (HasDeltaInterp GapLogic ∧ ¬ HasCraigInterp GapLogic) := by
  sorry

end OMA.S_mo_119973
