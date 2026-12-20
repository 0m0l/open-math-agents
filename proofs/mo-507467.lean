import OMAStatements.S_mo_507467

/-!
# Proof of MathOverflow 507467: Borel Determinacy of Games of Length ω · n

All helper definitions and lemmas are `private` and reachable from `OMA.solution`.
-/

namespace OMA.S_mo_507467

/-! ## 1. Part 1: Block Factorization Theorem -/

private def defaultStrat1 {X : Type} (x0 : X) : (n : Nat) → LongStrat1 X n
  | 0 => ()
  | n + 1 => (fun _ => x0, fun _ => defaultStrat1 x0 n)

private def defaultStrat2 {X : Type} (x0 : X) : (n : Nat) → LongStrat2 X n
  | 0 => ()
  | n + 1 => (fun _ => x0, fun _ => defaultStrat2 x0 n)

private theorem wins1_not_wins2 {X : Type} {n : Nat} {A : Play X n → Prop}
    {σ : LongStrat1 X n} {τ : LongStrat2 X n}
    (h1 : Wins1 A σ) (h2 : Wins2 A τ) : False :=
  h2 σ (h1 τ)

private theorem block_factor_wins1 {X : Type} (hX : Nonempty X) (n : Nat)
    (A : Play X (n + 1) → Prop) :
    (∃ σ : LongStrat1 X (n + 1), Wins1 A σ) ↔
      (∃ σ₁ : List X → X, OmegaWins1 (winSlice1 A) σ₁) := by
  constructor
  · rintro ⟨⟨σ₁, σTail⟩, hσ⟩
    refine ⟨σ₁, fun τ₁ => ⟨σTail (playOmega σ₁ τ₁), fun τr => ?_⟩⟩
    exact hσ (τ₁, fun _ => τr)
  · rintro ⟨σ₁, hσ₁⟩
    rcases hX with ⟨x0⟩
    classical
    let σTail : (Nat → X) → LongStrat1 X n := fun x =>
      if h : winSlice1 A x then Classical.choose h else defaultStrat1 x0 n
    refine ⟨(σ₁, σTail), fun ⟨τ₁, τTail⟩ => ?_⟩
    have h : winSlice1 A (playOmega σ₁ τ₁) := hσ₁ τ₁
    dsimp only [playLong, σTail]
    rw [dif_pos h]
    exact Classical.choose_spec h (τTail (playOmega σ₁ τ₁))

private theorem block_factor_wins2 {X : Type} (hX : Nonempty X) (n : Nat)
    (A : Play X (n + 1) → Prop) :
    (∃ τ : LongStrat2 X (n + 1), Wins2 A τ) ↔
      (∃ τ₁ : List X → X, OmegaWins2 (fun x => ¬ winSlice2 A x) τ₁) := by
  constructor
  · rintro ⟨⟨τ₁, τTail⟩, hτ⟩
    refine ⟨τ₁, fun σ₁ hnot => hnot ⟨τTail (playOmega σ₁ τ₁), fun σr => ?_⟩⟩
    exact hτ (σ₁, fun _ => σr)
  · rintro ⟨τ₁, hτ₁⟩
    rcases hX with ⟨x0⟩
    classical
    let τTail : (Nat → X) → LongStrat2 X n := fun x =>
      if h : winSlice2 A x then Classical.choose h else defaultStrat2 x0 n
    refine ⟨(τ₁, τTail), fun ⟨σ₁, σTail⟩ => ?_⟩
    have h : winSlice2 A (playOmega σ₁ τ₁) := Classical.byContradiction (hτ₁ σ₁)
    dsimp only [playLong, τTail]
    rw [dif_pos h]
    exact Classical.choose_spec h (σTail (playOmega σ₁ τ₁))

private theorem block_factor_det {X : Type} (hX : Nonempty X) (n : Nat)
    (A : Play X (n + 1) → Prop)
    (hDet : ∀ x : Nat → X, Determined (slicePayoff A x)) :
    Determined A ↔ OmegaDetermined (winSlice1 A) := by
  have hSliceIff : ∀ x : Nat → X, winSlice1 A x ↔ ¬ winSlice2 A x := by
    intro x
    constructor
    · rintro ⟨σ, hσ⟩ ⟨τ, hτ⟩
      exact wins1_not_wins2 hσ hτ
    · intro hnot
      rcases hDet x with h1 | h2
      · exact h1
      · exact False.elim (hnot h2)
  have hW2 : (∃ τ₁ : List X → X, OmegaWins2 (fun x => ¬ winSlice2 A x) τ₁) ↔
      (∃ τ₁ : List X → X, OmegaWins2 (winSlice1 A) τ₁) := by
    constructor
    · rintro ⟨τ₁, hτ₁⟩
      exact ⟨τ₁, fun σ₁ h1 => hτ₁ σ₁ ((hSliceIff _).mp h1)⟩
    · rintro ⟨τ₁, hτ₁⟩
      exact ⟨τ₁, fun σ₁ hnot => hτ₁ σ₁ ((hSliceIff _).mpr hnot)⟩
  constructor
  · rintro (h1 | h2)
    · exact Or.inl ((block_factor_wins1 hX n A).mp h1)
    · exact Or.inr (hW2.mp ((block_factor_wins2 hX n A).mp h2))
  · rintro (h1 | h2)
    · exact Or.inl ((block_factor_wins1 hX n A).mpr h1)
    · exact Or.inr ((block_factor_wins2 hX n A).mpr (hW2.mpr h2))

/-! ## 2. Part 2a: Gale-Stewart Theorem for Open and Closed Length-ω Games -/

private def revPrefix {X : Type} (x : Nat → X) : Nat → List X
  | 0 => []
  | m + 1 => x m :: revPrefix x m

private theorem revPrefix_length {X : Type} (x : Nat → X) :
    ∀ m : Nat, (revPrefix x m).length = m
  | 0 => rfl
  | m + 1 => congrArg Nat.succ (revPrefix_length x m)

private theorem histStep_length {X : Type} (σ τ : List X → X) :
    ∀ m : Nat, (histStep σ τ m).length = m
  | 0 => rfl
  | m + 1 => congrArg Nat.succ (histStep_length σ τ m)

private theorem revPrefix_playOmega {X : Type} (σ τ : List X → X) :
    ∀ m : Nat, revPrefix (playOmega σ τ) m = histStep σ τ m
  | 0 => rfl
  | m + 1 => by
      dsimp only [revPrefix, histStep, playOmega]
      rw [revPrefix_playOmega σ τ m]

private theorem agreePrefix_of_revPrefix_eq {X : Type} {x y : Nat → X} :
    ∀ {m : Nat}, revPrefix x m = revPrefix y m → AgreePrefix m x y
  | 0, _, _, hi => False.elim (Nat.not_lt_zero _ hi)
  | m + 1, h, i, hi => by
      have ⟨hhead, htail⟩ := List.cons.inj h
      by_cases him : i = m
      · subst him
        exact hhead
      · exact agreePrefix_of_revPrefix_eq htail i (by omega)

private def revGet {X : Type} (x0 : X) : List X → Nat → X
  | [], _ => x0
  | a :: rest, k => if rest.length = k then a else revGet x0 rest k

private theorem revGet_revPrefix {X : Type} (x0 : X) (x : Nat → X) :
    ∀ {m k : Nat}, k < m → revGet x0 (revPrefix x m) k = x k
  | 0, _, hk => False.elim (Nat.not_lt_zero _ hk)
  | m + 1, k, hk => by
      dsimp only [revPrefix, revGet]
      rw [revPrefix_length]
      by_cases hmk : m = k
      · subst hmk
        simp only [↓reduceIte]
      · simp only [hmk, ↓reduceIte]
        exact revGet_revPrefix x0 x (by omega)

private def Follows1From {X : Type} (k : Nat) (σ : List X → X) (x : Nat → X) : Prop :=
  ∀ m : Nat, k ≤ m → m % 2 = 0 → x m = σ (revPrefix x m)

private def Follows2From {X : Type} (k : Nat) (τ : List X → X) (x : Nat → X) : Prop :=
  ∀ m : Nat, k ≤ m → m % 2 = 1 → x m = τ (revPrefix x m)

private def PosWins1 {X : Type} (B : (Nat → X) → Prop) (h : List X) : Prop :=
  ∃ σ : List X → X, ∀ x : Nat → X, revPrefix x h.length = h → Follows1From h.length σ x → B x

private def PosWins2 {X : Type} (B : (Nat → X) → Prop) (h : List X) : Prop :=
  ∃ τ : List X → X, ∀ x : Nat → X, revPrefix x h.length = h → Follows2From h.length τ x → ¬ B x

private theorem not_posWins1_even {X : Type} {B : (Nat → X) → Prop} {h : List X}
    (hnw : ¬ PosWins1 B h) (heven : h.length % 2 = 0) (a : X) :
    ¬ PosWins1 B (a :: h) := by
  rintro ⟨σ', hσ'⟩
  apply hnw
  classical
  refine ⟨fun l => if l = h then a else σ' l, fun x hpref hfol => ?_⟩
  have hstep : x h.length = a := by
    have h1 := hfol h.length (Nat.le_refl _) heven
    rw [hpref] at h1
    simp only [↓reduceIte] at h1
    exact h1
  have hpref' : revPrefix x (a :: h).length = a :: h := by
    dsimp only [List.length, revPrefix]
    rw [hstep, hpref]
  have hfol' : Follows1From (a :: h).length σ' x := by
    intro m hm hm2
    have h1 := hfol m (Nat.le_trans (Nat.le_succ _) hm) hm2
    have hne : revPrefix x m ≠ h := by
      intro heq
      have hlen := congrArg List.length heq
      rw [revPrefix_length] at hlen
      dsimp only [List.length] at hm
      omega
    simp only [hne, ↓reduceIte] at h1
    exact h1
  exact hσ' x hpref' hfol'

private theorem not_posWins1_odd {X : Type} (x0 : X) {B : (Nat → X) → Prop} {h : List X}
    (hnw : ¬ PosWins1 B h) (hodd : h.length % 2 = 1) :
    ∃ b : X, ¬ PosWins1 B (b :: h) := by
  classical
  apply Classical.byContradiction
  intro hall
  have hall' : ∀ b : X, PosWins1 B (b :: h) := fun b =>
    Classical.byContradiction (fun hnb => hall ⟨b, hnb⟩)
  apply hnw
  let σb : X → List X → X := fun b => Classical.choose (hall' b)
  refine ⟨fun l => σb (revGet x0 l h.length) l, fun x hpref hfol => ?_⟩
  let b : X := x h.length
  have hpref' : revPrefix x (b :: h).length = b :: h := by
    dsimp only [List.length, revPrefix]
    rw [hpref]
  have hfol' : Follows1From (b :: h).length (σb b) x := by
    intro m hm hm2
    have h1 := hfol m (Nat.le_trans (Nat.le_succ _) hm) hm2
    have hlt : h.length < m := by
      dsimp only [List.length] at hm
      omega
    dsimp only at h1
    rw [revGet_revPrefix x0 x hlt] at h1
    exact h1
  exact Classical.choose_spec (hall' b) x hpref' hfol'

private theorem gale_stewart_open {X : Type} (hX : Nonempty X) (B : (Nat → X) → Prop)
    (hOpen : IsOpenOmega B) : OmegaDetermined B := by
  rcases hX with ⟨x0⟩
  classical
  by_cases h0 : PosWins1 B []
  · rcases h0 with ⟨σ, hσ⟩
    refine Or.inl ⟨σ, fun τ => ?_⟩
    apply hσ (playOmega σ τ) rfl
    intro m _ hm2
    dsimp only [playOmega]
    rw [revPrefix_playOmega]
    simp only [hm2, ↓reduceIte]
  · let τ : List X → X := fun h =>
      if ex : ∃ b : X, ¬ PosWins1 B (b :: h) then Classical.choose ex else x0
    refine Or.inr ⟨τ, fun σ hB => ?_⟩
    have hInv : ∀ m : Nat, ¬ PosWins1 B (histStep σ τ m) := by
      intro m
      induction m with
      | zero => exact h0
      | succ m ih =>
          dsimp only [histStep]
          by_cases hm2 : m % 2 = 0
          · simp only [hm2, ↓reduceIte]
            have hlen : (histStep σ τ m).length % 2 = 0 := by
              rw [histStep_length]
              exact hm2
            exact not_posWins1_even ih hlen (σ (histStep σ τ m))
          · simp only [hm2, ↓reduceIte]
            have hlen : (histStep σ τ m).length % 2 = 1 := by
              rw [histStep_length]
              omega
            have ex : ∃ b : X, ¬ PosWins1 B (b :: histStep σ τ m) :=
              not_posWins1_odd x0 ih hlen
            dsimp only [τ]
            rw [dif_pos ex]
            exact Classical.choose_spec ex
    rcases hOpen (playOmega σ τ) hB with ⟨k, hk⟩
    apply hInv k
    refine ⟨fun _ => x0, fun y hpref _ => ?_⟩
    rw [histStep_length] at hpref
    rw [← revPrefix_playOmega σ τ k] at hpref
    exact hk y (agreePrefix_of_revPrefix_eq hpref.symm)

private theorem not_posWins2_odd {X : Type} {B : (Nat → X) → Prop} {h : List X}
    (hnw : ¬ PosWins2 B h) (hodd : h.length % 2 = 1) (b : X) :
    ¬ PosWins2 B (b :: h) := by
  rintro ⟨τ', hτ'⟩
  apply hnw
  classical
  refine ⟨fun l => if l = h then b else τ' l, fun x hpref hfol => ?_⟩
  have hstep : x h.length = b := by
    have h1 := hfol h.length (Nat.le_refl _) hodd
    rw [hpref] at h1
    simp only [↓reduceIte] at h1
    exact h1
  have hpref' : revPrefix x (b :: h).length = b :: h := by
    dsimp only [List.length, revPrefix]
    rw [hstep, hpref]
  have hfol' : Follows2From (b :: h).length τ' x := by
    intro m hm hm2
    have h1 := hfol m (Nat.le_trans (Nat.le_succ _) hm) hm2
    have hne : revPrefix x m ≠ h := by
      intro heq
      have hlen := congrArg List.length heq
      rw [revPrefix_length] at hlen
      dsimp only [List.length] at hm
      omega
    simp only [hne, ↓reduceIte] at h1
    exact h1
  exact hτ' x hpref' hfol'

private theorem not_posWins2_even {X : Type} (x0 : X) {B : (Nat → X) → Prop} {h : List X}
    (hnw : ¬ PosWins2 B h) (heven : h.length % 2 = 0) :
    ∃ a : X, ¬ PosWins2 B (a :: h) := by
  classical
  apply Classical.byContradiction
  intro hall
  have hall' : ∀ a : X, PosWins2 B (a :: h) := fun a =>
    Classical.byContradiction (fun hna => hall ⟨a, hna⟩)
  apply hnw
  let τa : X → List X → X := fun a => Classical.choose (hall' a)
  refine ⟨fun l => τa (revGet x0 l h.length) l, fun x hpref hfol => ?_⟩
  let a : X := x h.length
  have hpref' : revPrefix x (a :: h).length = a :: h := by
    dsimp only [List.length, revPrefix]
    rw [hpref]
  have hfol' : Follows2From (a :: h).length (τa a) x := by
    intro m hm hm2
    have h1 := hfol m (Nat.le_trans (Nat.le_succ _) hm) hm2
    have hlt : h.length < m := by
      dsimp only [List.length] at hm
      omega
    dsimp only at h1
    rw [revGet_revPrefix x0 x hlt] at h1
    exact h1
  exact Classical.choose_spec (hall' a) x hpref' hfol'

private theorem gale_stewart_closed {X : Type} (hX : Nonempty X) (B : (Nat → X) → Prop)
    (hClosed : IsClosedOmega B) : OmegaDetermined B := by
  rcases hX with ⟨x0⟩
  classical
  by_cases h0 : PosWins2 B []
  · rcases h0 with ⟨τ, hτ⟩
    refine Or.inr ⟨τ, fun σ => ?_⟩
    apply hτ (playOmega σ τ) rfl
    intro m _ hm2
    dsimp only [playOmega]
    rw [revPrefix_playOmega]
    have hne : m % 2 ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
  · let σ : List X → X := fun h =>
      if ex : ∃ a : X, ¬ PosWins2 B (a :: h) then Classical.choose ex else x0
    refine Or.inl ⟨σ, fun τ => ?_⟩
    apply Classical.byContradiction
    intro hnB
    have hInv : ∀ m : Nat, ¬ PosWins2 B (histStep σ τ m) := by
      intro m
      induction m with
      | zero => exact h0
      | succ m ih =>
          dsimp only [histStep]
          by_cases hm2 : m % 2 = 0
          · simp only [hm2, ↓reduceIte]
            have hlen : (histStep σ τ m).length % 2 = 0 := by
              rw [histStep_length]
              exact hm2
            have ex : ∃ a : X, ¬ PosWins2 B (a :: histStep σ τ m) :=
              not_posWins2_even x0 ih hlen
            dsimp only [σ]
            rw [dif_pos ex]
            exact Classical.choose_spec ex
          · simp only [hm2, ↓reduceIte]
            have hlen : (histStep σ τ m).length % 2 = 1 := by
              rw [histStep_length]
              omega
            exact not_posWins2_odd ih hlen (τ (histStep σ τ m))
    rcases hClosed (playOmega σ τ) hnB with ⟨k, hk⟩
    apply hInv k
    refine ⟨fun _ => x0, fun y hpref _ => ?_⟩
    rw [histStep_length] at hpref
    rw [← revPrefix_playOmega σ τ k] at hpref
    exact hk y (agreePrefix_of_revPrefix_eq hpref.symm)

/-! ## 3. Part 2b: Finitely Dependent Length-ω · n Games -/

private theorem agreeLong_refl {X : Type} :
    ∀ {n : Nat} (ks : Fin n → Nat) (p : Play X n), AgreeLong ks p p
  | 0, _, _ => trivial
  | _ + 1, ks, (_, r) => ⟨fun _ _ => rfl, agreeLong_refl (fun i => ks i.succ) r⟩

private theorem finitelyDependent_props {X : Type} (hX : Nonempty X) :
    ∀ (n : Nat) (A : Play X n → Prop), IsFinitelyDependent A →
      IsOpenLong A ∧ IsClosedLong A ∧ Determined A
  | 0, A, _ => by
      refine ⟨fun p hp => ⟨fun i => Fin.elim0 i, fun q _ => ?_⟩,
              fun p hnp => ⟨fun i => Fin.elim0 i, fun q _ => ?_⟩, ?_⟩
      · cases p; cases q; exact hp
      · cases p; cases q; exact hnp
      · by_cases h : A ()
        · exact Or.inl ⟨(), fun _ => h⟩
        · exact Or.inr ⟨(), fun _ => h⟩
  | n + 1, A, ⟨ks, hks⟩ => by
      have hOpen : IsOpenLong A := fun p hp => ⟨ks, fun q hq => (hks p q hq).mp hp⟩
      have hClosed : IsClosedLong A := fun p hnp => ⟨ks, fun q hq hpq => hnp ((hks p q hq).mpr hpq)⟩
      have hSliceDet : ∀ x : Nat → X, Determined (slicePayoff A x) := by
        intro x
        have hFD : IsFinitelyDependent (slicePayoff A x) :=
          ⟨fun i => ks i.succ, fun r s hrs =>
            hks (x, r) (x, s) ⟨fun _ _ => rfl, hrs⟩⟩
        exact (finitelyDependent_props hX n (slicePayoff A x) hFD).2.2
      have hWinOpen : IsOpenOmega (winSlice1 A) := by
        intro x ⟨σ, hσ⟩
        refine ⟨ks ⟨0, Nat.zero_lt_succ n⟩, fun y hxy => ⟨σ, fun τ => ?_⟩⟩
        have hA : A (x, playLong σ τ) := hσ τ
        exact (hks (x, playLong σ τ) (y, playLong σ τ)
          ⟨hxy, agreeLong_refl (fun i => ks i.succ) _⟩).mp hA
      have hOmegaDet : OmegaDetermined (winSlice1 A) :=
        gale_stewart_open hX (winSlice1 A) hWinOpen
      exact ⟨hOpen, hClosed, (block_factor_det hX n A hSliceDet).mpr hOmegaDet⟩

/-! ## 4. Part 3: Projective Determinacy Lower Bound -/

private def evenMoves (z : Nat → Nat) : Nat → Nat := fun i => z (2 * i)
private def oddMoves (z : Nat → Nat) : Nat → Nat := fun i => z (2 * i + 1)

private def constStrat1 (y : Nat → Nat) : List Nat → Nat := fun h => y (h.length / 2)
private def constStrat2 (y : Nat → Nat) : List Nat → Nat := fun h => y (h.length / 2)

private theorem evenMoves_constStrat1 (y : Nat → Nat) (τ : List Nat → Nat) :
    evenMoves (playOmega (constStrat1 y) τ) = y := by
  funext i
  dsimp only [evenMoves, playOmega, constStrat1]
  have hm : (2 * i) % 2 = 0 := by omega
  simp only [hm, ↓reduceIte]
  rw [histStep_length]
  have hd : 2 * i / 2 = i := by omega
  rw [hd]

private theorem oddMoves_constStrat2 (σ : List Nat → Nat) (y : Nat → Nat) :
    oddMoves (playOmega σ (constStrat2 y)) = y := by
  funext i
  dsimp only [oddMoves, playOmega, constStrat2]
  have hm : ¬ ((2 * i + 1) % 2 = 0) := by omega
  simp only [hm, ↓reduceIte]
  rw [histStep_length]
  have hd : (2 * i + 1) / 2 = i := by omega
  rw [hd]

private theorem agreePrefix_even {r : Nat} {z z' : Nat → Nat}
    (h : AgreePrefix (2 * r) z z') : AgreePrefix r (evenMoves z) (evenMoves z') :=
  fun i hi => h (2 * i) (by omega)

private theorem agreePrefix_odd {r : Nat} {z z' : Nat → Nat}
    (h : AgreePrefix (2 * r) z z') : AgreePrefix r (oddMoves z) (oddMoves z') :=
  fun i hi => h (2 * i + 1) (by omega)

private def IsOpenPair {m k : Nat} (A : Play Nat m → Play Nat k → Prop) : Prop :=
  ∀ (p : Play Nat m) (q : Play Nat k), A p q →
    ∃ (kp : Fin m → Nat) (kq : Fin k → Nat),
      ∀ (p' : Play Nat m) (q' : Play Nat k),
        AgreeLong kp p p' → AgreeLong kq q q' → A p' q'

private def IsClosedPair {m k : Nat} (A : Play Nat m → Play Nat k → Prop) : Prop :=
  IsOpenPair (fun p q => ¬ A p q)

private def initCutoffs {m : Nat} (ks : Fin (m + 1) → Nat) : Fin m → Nat :=
  fun i => ks ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩

private def lastCutoff {m : Nat} (ks : Fin (m + 1) → Nat) : Nat :=
  ks ⟨m, Nat.lt_succ_self m⟩

private theorem agreeLong_snoc {X : Type} :
    ∀ {m : Nat} (ks : Fin (m + 1) → Nat) (p p' : Play X m) (y y' : Nat → X),
      AgreeLong (initCutoffs ks) p p' →
      AgreePrefix (lastCutoff ks) y y' →
      AgreeLong ks (snocPlay p y) (snocPlay p' y')
  | 0, _, _, _, _, _, _, hy => ⟨hy, trivial⟩
  | _ + 1, ks, (_, r), (_, r'), y, y', ⟨hx, hr⟩, hy =>
      ⟨hx, agreeLong_snoc (fun i => ks i.succ) r r' y y' hr hy⟩

private def consCutoff {k : Nat} (r : Nat) (kq : Fin k → Nat) : Fin (k + 1) → Nat
  | ⟨0, _⟩ => r
  | ⟨i + 1, hi⟩ => kq ⟨i, Nat.lt_of_succ_lt_succ hi⟩

private theorem isOpenPair_pullback_even {m k : Nat} {A' : Play Nat (m + 1) → Play Nat k → Prop}
    (hOpen : IsOpenPair A') :
    IsOpenPair (fun (p : Play Nat m) (zq : Play Nat (k + 1)) =>
      A' (snocPlay p (evenMoves zq.1)) zq.2) := by
  intro p ⟨z, q⟩ hA
  rcases hOpen (snocPlay p (evenMoves z)) q hA with ⟨kp', kq, h⟩
  refine ⟨initCutoffs kp', consCutoff (2 * lastCutoff kp') kq, fun p' ⟨z', q'⟩ hp hzq => ?_⟩
  exact h (snocPlay p' (evenMoves z')) q'
    (agreeLong_snoc kp' p p' (evenMoves z) (evenMoves z') hp (agreePrefix_even hzq.1))
    hzq.2

private theorem isOpenPair_pullback_odd {m k : Nat} {A' : Play Nat (m + 1) → Play Nat k → Prop}
    (hOpen : IsOpenPair A') :
    IsOpenPair (fun (p : Play Nat m) (zq : Play Nat (k + 1)) =>
      A' (snocPlay p (oddMoves zq.1)) zq.2) := by
  intro p ⟨z, q⟩ hA
  rcases hOpen (snocPlay p (oddMoves z)) q hA with ⟨kp', kq, h⟩
  refine ⟨initCutoffs kp', consCutoff (2 * lastCutoff kp') kq, fun p' ⟨z', q'⟩ hp hzq => ?_⟩
  exact h (snocPlay p' (oddMoves z')) q'
    (agreeLong_snoc kp' p p' (oddMoves z) (oddMoves z') hp (agreePrefix_odd hzq.1))
    hzq.2

private theorem proj_sim :
    ∀ (k m : Nat),
      (∀ S : Play Nat m → Prop, ProjSigma k m S →
        ∃ A : Play Nat m → Play Nat k → Prop,
          (if k % 2 = 0 then IsOpenPair A else IsClosedPair A) ∧
          ∀ p : Play Nat m, Determined (A p) ∧ (S p ↔ ∃ σ : LongStrat1 Nat k, Wins1 (A p) σ)) ∧
      (∀ S : Play Nat m → Prop, ProjPi k m S →
        ∃ A : Play Nat m → Play Nat k → Prop,
          (if k % 2 = 0 then IsClosedPair A else IsOpenPair A) ∧
          ∀ p : Play Nat m, Determined (A p) ∧ (S p ↔ ∃ σ : LongStrat1 Nat k, Wins1 (A p) σ))
  | 0, m => by
      refine ⟨fun S hS => ?_, fun S hS => ?_⟩
      · refine ⟨fun p _ => S p, ?_, fun p => ?_⟩
        · intro p _ hp
          rcases hS p hp with ⟨kp, hkp⟩
          exact ⟨kp, fun i => Fin.elim0 i, fun p' _ hp' _ => hkp p' hp'⟩
        · refine ⟨?_, ⟨fun hp => ⟨(), fun _ => hp⟩, fun ⟨_, hσ⟩ => hσ ()⟩⟩
          by_cases hp : S p
          · exact Or.inl ⟨(), fun _ => hp⟩
          · exact Or.inr ⟨(), fun _ => hp⟩
      · refine ⟨fun p _ => S p, ?_, fun p => ?_⟩
        · intro p _ hnp
          rcases hS p hnp with ⟨kp, hkp⟩
          exact ⟨kp, fun i => Fin.elim0 i, fun p' _ hp' _ => hkp p' hp'⟩
        · refine ⟨?_, ⟨fun hp => ⟨(), fun _ => hp⟩, fun ⟨_, hσ⟩ => hσ ()⟩⟩
          by_cases hp : S p
          · exact Or.inl ⟨(), fun _ => hp⟩
          · exact Or.inr ⟨(), fun _ => hp⟩
  | k + 1, m => by
      have ih := proj_sim k (m + 1)
      refine ⟨fun S hS => ?_, fun S hS => ?_⟩
      · -- ProjSigma (k + 1): S p ↔ ∃ y, R (snocPlay p y) with ProjPi k (m + 1) R
        rcases hS with ⟨R, hR, hSR⟩
        rcases ih.2 R hR with ⟨A', hTop', hDet'⟩
        let A : Play Nat m → Play Nat (k + 1) → Prop :=
          fun p zq => A' (snocPlay p (evenMoves zq.1)) zq.2
        refine ⟨A, ?_, fun p => ?_⟩
        · by_cases hk : k % 2 = 0
          · have hk1 : ¬ ((k + 1) % 2 = 0) := by omega
            simp only [hk, ↓reduceIte] at hTop'
            simp only [hk1, ↓reduceIte]
            exact isOpenPair_pullback_even (A' := fun p' q' => ¬ A' p' q') hTop'
          · have hk1 : (k + 1) % 2 = 0 := by omega
            simp only [hk, ↓reduceIte] at hTop'
            simp only [hk1, ↓reduceIte]
            exact isOpenPair_pullback_even hTop'
        · have hFwd : S p → ∃ σ : LongStrat1 Nat (k + 1), Wins1 (A p) σ := by
            intro hp
            rcases (hSR p).mp hp with ⟨y, hy⟩
            rcases (hDet' (snocPlay p y)).2.mp hy with ⟨σr, hσr⟩
            refine ⟨(constStrat1 y, fun _ => σr), fun ⟨τ₁, τTail⟩ => ?_⟩
            dsimp only [A, playLong]
            rw [evenMoves_constStrat1]
            exact hσr (τTail (playOmega (constStrat1 y) τ₁))
          have hBwd : ¬ S p → ∃ τ : LongStrat2 Nat (k + 1), Wins2 (A p) τ := by
            intro hnp
            have hAll2 : ∀ z : Nat → Nat, ∃ τr : LongStrat2 Nat k,
                Wins2 (A' (snocPlay p (evenMoves z))) τr := by
              intro z
              have hnr : ¬ R (snocPlay p (evenMoves z)) :=
                fun hr => hnp ((hSR p).mpr ⟨evenMoves z, hr⟩)
              rcases (hDet' (snocPlay p (evenMoves z))).1 with h1 | h2
              · exact False.elim (hnr ((hDet' (snocPlay p (evenMoves z))).2.mpr h1))
              · exact h2
            refine ⟨(fun _ => 0, fun z => Classical.choose (hAll2 z)), fun ⟨σ₁, σTail⟩ => ?_⟩
            dsimp only [A, playLong]
            exact Classical.choose_spec (hAll2 (playOmega σ₁ (fun _ => 0)))
              (σTail (playOmega σ₁ (fun _ => 0)))
          by_cases hp : S p
          · exact ⟨Or.inl (hFwd hp), ⟨fun _ => hFwd hp, fun _ => hp⟩⟩
          · exact ⟨Or.inr (hBwd hp),
              ⟨fun hp' => False.elim (hp hp'),
               fun ⟨σ, hσ⟩ => by
                 rcases hBwd hp with ⟨τ, hτ⟩
                 exact False.elim (wins1_not_wins2 hσ hτ)⟩⟩
      · -- ProjPi (k + 1): S p ↔ ∀ y, R (snocPlay p y) with ProjSigma k (m + 1) R
        rcases hS with ⟨R, hR, hSR⟩
        rcases ih.1 R hR with ⟨A', hTop', hDet'⟩
        let A : Play Nat m → Play Nat (k + 1) → Prop :=
          fun p zq => A' (snocPlay p (oddMoves zq.1)) zq.2
        refine ⟨A, ?_, fun p => ?_⟩
        · by_cases hk : k % 2 = 0
          · have hk1 : ¬ ((k + 1) % 2 = 0) := by omega
            simp only [hk, ↓reduceIte] at hTop'
            simp only [hk1, ↓reduceIte]
            exact isOpenPair_pullback_odd hTop'
          · have hk1 : (k + 1) % 2 = 0 := by omega
            simp only [hk, ↓reduceIte] at hTop'
            simp only [hk1, ↓reduceIte]
            exact isOpenPair_pullback_odd (A' := fun p' q' => ¬ A' p' q') hTop'
        · have hFwd : S p → ∃ σ : LongStrat1 Nat (k + 1), Wins1 (A p) σ := by
            intro hp
            have hAll1 : ∀ z : Nat → Nat, ∃ σr : LongStrat1 Nat k,
                Wins1 (A' (snocPlay p (oddMoves z))) σr := by
              intro z
              exact (hDet' (snocPlay p (oddMoves z))).2.mp ((hSR p).mp hp (oddMoves z))
            refine ⟨(fun _ => 0, fun z => Classical.choose (hAll1 z)), fun ⟨τ₁, τTail⟩ => ?_⟩
            dsimp only [A, playLong]
            exact Classical.choose_spec (hAll1 (playOmega (fun _ => 0) τ₁))
              (τTail (playOmega (fun _ => 0) τ₁))
          have hBwd : ¬ S p → ∃ τ : LongStrat2 Nat (k + 1), Wins2 (A p) τ := by
            intro hnp
            have hex : ∃ y : Nat → Nat, ¬ R (snocPlay p y) := by
              apply Classical.byContradiction
              intro hnot
              exact hnp ((hSR p).mpr (fun y => Classical.byContradiction (fun hny => hnot ⟨y, hny⟩)))
            rcases hex with ⟨y, hny⟩
            rcases (hDet' (snocPlay p y)).1 with h1 | ⟨τr, hτr⟩
            · exact False.elim (hny ((hDet' (snocPlay p y)).2.mpr h1))
            · refine ⟨(constStrat2 y, fun _ => τr), fun ⟨σ₁, σTail⟩ => ?_⟩
              dsimp only [A, playLong]
              rw [oddMoves_constStrat2]
              exact hτr (σTail (playOmega σ₁ (constStrat2 y)))
          by_cases hp : S p
          · exact ⟨Or.inl (hFwd hp), ⟨fun _ => hFwd hp, fun _ => hp⟩⟩
          · exact ⟨Or.inr (hBwd hp),
              ⟨fun hp' => False.elim (hp hp'),
               fun ⟨σ, hσ⟩ => by
                 rcases hBwd hp with ⟨τ, hτ⟩
                 exact False.elim (wins1_not_wins2 hσ hτ)⟩⟩

private theorem isOpenLong_of_pair1 {k : Nat} {A : Play Nat 1 → Play Nat k → Prop}
    (hOpen : IsOpenPair A) :
    IsOpenLong (fun (xq : Play Nat (k + 1)) => A (xq.1, ()) xq.2) := by
  intro ⟨x, q⟩ hA
  rcases hOpen (x, ()) q hA with ⟨kp, kq, h⟩
  refine ⟨consCutoff (kp ⟨0, Nat.zero_lt_succ 0⟩) kq, fun ⟨x', q'⟩ hxq => ?_⟩
  exact h (x', ()) q' ⟨hxq.1, trivial⟩ hxq.2

private theorem omegaDetermined_iff_ext {X : Type} {B₁ B₂ : (Nat → X) → Prop}
    (h : ∀ x, B₁ x ↔ B₂ x) : OmegaDetermined B₁ → OmegaDetermined B₂ := by
  rintro (⟨σ, hσ⟩ | ⟨τ, hτ⟩)
  · exact Or.inl ⟨σ, fun τ => (h _).mp (hσ τ)⟩
  · exact Or.inr ⟨τ, fun σ hb => hτ σ ((h _).mpr hb)⟩

private theorem projPi_det_from_long (n : Nat)
    (hLong : ∀ A : Play Nat (n + 1) → Prop,
      (if n % 2 = 1 then IsOpenLong A else IsClosedLong A) → Determined A)
    (S : Play Nat 1 → Prop) (hS : ProjPi n 1 S) :
    OmegaDetermined (fun x => S (x, ())) := by
  rcases (proj_sim n 1).2 S hS with ⟨A, hTop, hDet⟩
  let B : Play Nat (n + 1) → Prop := fun xq => A (xq.1, ()) xq.2
  have hBTop : if n % 2 = 1 then IsOpenLong B else IsClosedLong B := by
    by_cases hn : n % 2 = 1
    · have hn0 : ¬ (n % 2 = 0) := by omega
      simp only [hn0, ↓reduceIte] at hTop
      simp only [hn, ↓reduceIte]
      exact isOpenLong_of_pair1 hTop
    · have hn0 : n % 2 = 0 := by omega
      simp only [hn0, ↓reduceIte] at hTop
      simp only [hn, ↓reduceIte]
      exact isOpenLong_of_pair1 (A := fun p q => ¬ A p q) hTop
  have hBDet : Determined B := hLong B hBTop
  have hOmega : OmegaDetermined (winSlice1 B) :=
    (block_factor_det ⟨0⟩ n B (fun x => (hDet (x, ())).1)).mp hBDet
  exact omegaDetermined_iff_ext (fun x => (hDet (x, ())).2.symm) hOmega

private theorem projSigma_det_from_long (n : Nat)
    (hLong : ∀ A : Play Nat (n + 1) → Prop,
      (if n % 2 = 1 then IsClosedLong A else IsOpenLong A) → Determined A)
    (S : Play Nat 1 → Prop) (hS : ProjSigma n 1 S) :
    OmegaDetermined (fun x => S (x, ())) := by
  rcases (proj_sim n 1).1 S hS with ⟨A, hTop, hDet⟩
  let B : Play Nat (n + 1) → Prop := fun xq => A (xq.1, ()) xq.2
  have hBTop : if n % 2 = 1 then IsClosedLong B else IsOpenLong B := by
    by_cases hn : n % 2 = 1
    · have hn0 : ¬ (n % 2 = 0) := by omega
      simp only [hn0, ↓reduceIte] at hTop
      simp only [hn, ↓reduceIte]
      exact isOpenLong_of_pair1 (A := fun p q => ¬ A p q) hTop
    · have hn0 : n % 2 = 0 := by omega
      simp only [hn0, ↓reduceIte] at hTop
      simp only [hn, ↓reduceIte]
      exact isOpenLong_of_pair1 hTop
  have hBDet : Determined B := hLong B hBTop
  have hOmega : OmegaDetermined (winSlice1 B) :=
    (block_factor_det ⟨0⟩ n B (fun x => (hDet (x, ())).1)).mp hBDet
  exact omegaDetermined_iff_ext (fun x => (hDet (x, ())).2.symm) hOmega

/-! ## 5. Part 4: Non-Degeneracy and Sharp Separation at Length ω · 2 -/

private theorem playOmega_const1_even (c : Nat) (τ : List Nat → Nat) (k : Nat) :
    playOmega (fun _ => c) τ (2 * k) = c := by
  dsimp only [playOmega]
  have hm : (2 * k) % 2 = 0 := by omega
  simp only [hm, ↓reduceIte]

private theorem playOmega_const2_odd (σ : List Nat → Nat) (c : Nat) (k : Nat) :
    playOmega σ (fun _ => c) (2 * k + 1) = c := by
  dsimp only [playOmega]
  have hm : ¬ ((2 * k + 1) % 2 = 0) := by omega
  simp only [hm, ↓reduceIte]

private theorem openGameI_props :
    IsOpenLong openGameI ∧ ¬ IsFinitelyDependent openGameI ∧
      ∃ σ : LongStrat1 Nat 2, Wins1 openGameI σ := by
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨x, ⟨y, ⟨⟩⟩⟩ hxy
    let ks : Fin 2 → Nat := fun i => if i.val = 0 then 1 else 2 * x 0 + 1
    refine ⟨ks, fun ⟨x', ⟨y', ⟨⟩⟩⟩ ⟨hx, hy, _⟩ => ?_⟩
    have hx0 : x 0 = x' 0 := hx 0 (Nat.zero_lt_one)
    have hy0 : y (2 * x 0) = y' (2 * x 0) := hy (2 * x 0) (Nat.lt_succ_self (2 * x 0))
    dsimp only [openGameI] at hxy ⊢
    rw [← hx0, ← hy0]
    exact hxy
  · rintro ⟨ks, hks⟩
    let k1 : Nat := ks ⟨1, by decide⟩
    let x : Nat → Nat := fun _ => k1
    let y1 : Nat → Nat := fun _ => 0
    let y2 : Nat → Nat := fun t => if t < k1 then 0 else 1
    have hAgree : AgreeLong ks (x, (y1, ())) (x, (y2, ())) := by
      refine ⟨fun _ _ => rfl, ⟨fun i hi => ?_, trivial⟩⟩
      dsimp only [y1, y2, k1]
      have hi' : i < ks ⟨1, by decide⟩ := hi
      simp only [hi', ↓reduceIte]
    have h1 : openGameI (x, (y1, ())) := rfl
    have h2 : openGameI (x, (y2, ())) := (hks _ _ hAgree).mp h1
    dsimp only [openGameI, x, y2] at h2
    have hge : ¬ (2 * k1 < k1) := by omega
    simp only [hge, ↓reduceIte] at h2
    exact Nat.noConfusion h2
  · refine ⟨(fun _ => 0, fun _ => (fun _ => 0, fun _ => ())), fun ⟨τ₁, τTail⟩ => ?_⟩
    exact playOmega_const1_even 0 (τTail (playOmega (fun _ => 0) τ₁)).1 (playOmega (fun _ => 0) τ₁ 0)

private theorem openGameII_props :
    IsOpenLong openGameII ∧ ¬ IsFinitelyDependent openGameII ∧
      ∃ τ : LongStrat2 Nat 2, Wins2 openGameII τ := by
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨x, ⟨y, ⟨⟩⟩⟩ hxy
    let ks : Fin 2 → Nat := fun i => if i.val = 0 then 1 else 2 * x 0 + 2
    refine ⟨ks, fun ⟨x', ⟨y', ⟨⟩⟩⟩ ⟨hx, hy, _⟩ => ?_⟩
    have hx0 : x 0 = x' 0 := hx 0 (Nat.zero_lt_one)
    have hy0 : y (2 * x 0 + 1) = y' (2 * x 0 + 1) :=
      hy (2 * x 0 + 1) (Nat.lt_succ_self (2 * x 0 + 1))
    dsimp only [openGameII] at hxy ⊢
    rw [← hx0, ← hy0]
    exact hxy
  · rintro ⟨ks, hks⟩
    let k1 : Nat := ks ⟨1, by decide⟩
    let x : Nat → Nat := fun _ => k1
    let y1 : Nat → Nat := fun _ => 0
    let y2 : Nat → Nat := fun t => if t < k1 then 0 else 1
    have hAgree : AgreeLong ks (x, (y1, ())) (x, (y2, ())) := by
      refine ⟨fun _ _ => rfl, ⟨fun i hi => ?_, trivial⟩⟩
      dsimp only [y1, y2, k1]
      have hi' : i < ks ⟨1, by decide⟩ := hi
      simp only [hi', ↓reduceIte]
    have h1 : openGameII (x, (y1, ())) := rfl
    have h2 : openGameII (x, (y2, ())) := (hks _ _ hAgree).mp h1
    dsimp only [openGameII, x, y2] at h2
    have hge : ¬ (2 * k1 + 1 < k1) := by omega
    simp only [hge, ↓reduceIte] at h2
    exact Nat.noConfusion h2
  · refine ⟨(fun _ => 0, fun _ => (fun _ => 1, fun _ => ())), fun ⟨σ₁, σTail⟩ hEq => ?_⟩
    have h1 := playOmega_const2_odd (σTail (playOmega σ₁ (fun _ => 0))).1 1 (playOmega σ₁ (fun _ => 0) 0)
    exact Nat.noConfusion (h1.symm.trans hEq)

end OMA.S_mo_507467

theorem OMA.solution : type_of% @OMA.S_mo_507467.main :=
  ⟨fun _ hX n A =>
      ⟨OMA.S_mo_507467.block_factor_wins1 hX n A,
       OMA.S_mo_507467.block_factor_wins2 hX n A,
       OMA.S_mo_507467.block_factor_det hX n A⟩,
   ⟨fun _ hX B =>
      ⟨OMA.S_mo_507467.gale_stewart_open hX B,
       OMA.S_mo_507467.gale_stewart_closed hX B⟩,
    fun _ hX n A => OMA.S_mo_507467.finitelyDependent_props hX n A⟩,
   ⟨OMA.S_mo_507467.projPi_det_from_long,
    OMA.S_mo_507467.projSigma_det_from_long,
    fun hOpen => OMA.S_mo_507467.projPi_det_from_long 1 hOpen,
    fun hClosed => OMA.S_mo_507467.projSigma_det_from_long 1 hClosed⟩,
   ⟨OMA.S_mo_507467.openGameI_props,
    OMA.S_mo_507467.openGameII_props⟩⟩
