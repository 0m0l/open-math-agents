import OMAStatements.S_mo_244470
import Mathlib

open OMA.S_mo_244470

namespace OMA.P_mo_244470

theorem hext {P Q : FinPos} {u v : PosetHom P Q} (h : u.toFun = v.toFun) : u = v := by
  cases u; cases v; cases h; rfl

abbrev GS (P : FinPos) {A Q : FinPos} (j : DownClosedEmb A Q) : Type :=
  Fin P.card ⊕ {q : Fin Q.card // ∀ a, j.toHom.toFun a ≠ q}

def gleB {A P Q : FinPos} (i : DownClosedEmb A P) (j : DownClosedEmb A Q) :
    GS P j → GS P j → Bool
  | Sum.inl p, Sum.inl p' => P.le p p'
  | Sum.inl p, Sum.inr q => (List.finRange A.card).any
      (fun a => P.le p (i.toHom.toFun a) && Q.le (j.toHom.toFun a) q.1)
  | Sum.inr _, Sum.inl _ => false
  | Sum.inr q, Sum.inr q' => Q.le q.1 q'.1

theorem gleB_mix {A P Q : FinPos} (i : DownClosedEmb A P) (j : DownClosedEmb A Q)
    (p : Fin P.card) (q : {q : Fin Q.card // ∀ a, j.toHom.toFun a ≠ q}) :
    gleB i j (Sum.inl p) (Sum.inr q) = true ↔
      ∃ a, P.le p (i.toHom.toFun a) = true ∧ Q.le (j.toHom.toFun a) q.1 = true := by
  simp [gleB, List.any_eq_true]

theorem gle_refl {A P Q : FinPos} (i : DownClosedEmb A P) (j : DownClosedEmb A Q) :
    ∀ s, gleB i j s s = true
  | Sum.inl p => P.le_refl p
  | Sum.inr q => Q.le_refl q.1

theorem gle_antisymm {A P Q : FinPos} (i : DownClosedEmb A P) (j : DownClosedEmb A Q) :
    ∀ s t, gleB i j s t = true → gleB i j t s = true → s = t
  | Sum.inl p, Sum.inl p', h1, h2 => congrArg Sum.inl (P.le_antisymm _ _ h1 h2)
  | Sum.inl _, Sum.inr _, _, h2 => by simp [gleB] at h2
  | Sum.inr _, Sum.inl _, h1, _ => by simp [gleB] at h1
  | Sum.inr q, Sum.inr q', h1, h2 => congrArg Sum.inr (Subtype.ext (Q.le_antisymm _ _ h1 h2))

theorem gle_trans {A P Q : FinPos} (i : DownClosedEmb A P) (j : DownClosedEmb A Q) :
    ∀ s t u, gleB i j s t = true → gleB i j t u = true → gleB i j s u = true
  | Sum.inl p, Sum.inl p', Sum.inl p'', h1, h2 => P.le_trans _ _ _ h1 h2
  | Sum.inl p, Sum.inl p', Sum.inr q, h1, h2 => by
      rw [gleB_mix] at h2 ⊢
      obtain ⟨a, ha1, ha2⟩ := h2
      exact ⟨a, P.le_trans _ _ _ h1 ha1, ha2⟩
  | Sum.inl _, Sum.inr _, Sum.inl _, _, h2 => by simp [gleB] at h2
  | Sum.inl p, Sum.inr q, Sum.inr q', h1, h2 => by
      rw [gleB_mix] at h1 ⊢
      obtain ⟨a, ha1, ha2⟩ := h1
      exact ⟨a, ha1, Q.le_trans _ _ _ ha2 h2⟩
  | Sum.inr _, Sum.inl _, _, h1, _ => by simp [gleB] at h1
  | Sum.inr _, Sum.inr _, Sum.inl _, _, h2 => by simp [gleB] at h2
  | Sum.inr q, Sum.inr q', Sum.inr q'', h1, h2 => Q.le_trans _ _ _ h1 h2

def gR {A P Q : FinPos} (i : DownClosedEmb A P) (j : DownClosedEmb A Q) {n : Nat}
    (e : GS P j ≃ Fin n) : FinPos where
  card := n
  le x y := gleB i j (e.symm x) (e.symm y)
  le_refl x := gle_refl i j _
  le_antisymm x y h1 h2 := e.symm.injective (gle_antisymm i j _ _ h1 h2)
  le_trans x y z h1 h2 := gle_trans i j _ _ _ h1 h2

theorem hR {A P Q : FinPos} (i : DownClosedEmb A P) (j : DownClosedEmb A Q) {n : Nat}
    (e : GS P j ≃ Fin n) (s t : GS P j) : (gR i j e).le (e s) (e t) = gleB i j s t := by
  simp [gR]

theorem glue (A P Q : FinPos) (i : DownClosedEmb A P) (j : DownClosedEmb A Q) {n : Nat}
    (e : GS P j ≃ Fin n) :
    ∃ (R : FinPos) (inl : DownClosedEmb P R) (inr : DownClosedEmb Q R),
      IsPushout (C := FinPosCat) i.toHom j.toHom inl.toHom inr.toHom ∧
      ∀ (p : Fin P.card) (q : Fin Q.card),
        (∀ a : Fin A.card, i.toHom.toFun a ≠ p) →
        (∀ a : Fin A.card, j.toHom.toFun a ≠ q) →
        R.le (inl.toHom.toFun p) (inr.toHom.toFun q) = false ∧
        R.le (inr.toHom.toFun q) (inl.toHom.toFun p) = false := by
  classical
  obtain ⟨g, hg1, hg2⟩ : ∃ g : Fin Q.card → Fin n,
      (∀ a, g (j.toHom.toFun a) = e (Sum.inl (i.toHom.toFun a))) ∧
      (∀ q (h : ∀ a, j.toHom.toFun a ≠ q), g q = e (Sum.inr ⟨q, h⟩)) := by
    refine ⟨fun q => if h : ∃ a, j.toHom.toFun a = q then e (Sum.inl (i.toHom.toFun h.choose))
      else e (Sum.inr ⟨q, fun a ha => h ⟨a, ha⟩⟩), ?_, ?_⟩
    · intro a
      have h : ∃ a', j.toHom.toFun a' = j.toHom.toFun a := ⟨a, rfl⟩
      dsimp only
      rw [dif_pos h, j.injective _ _ h.choose_spec]
    · intro q h
      dsimp only
      rw [dif_neg (fun ⟨a, ha⟩ => h a ha)]
  have hcase : ∀ q : Fin Q.card, (∃ a, j.toHom.toFun a = q) ∨ (∀ a, j.toHom.toFun a ≠ q) :=
    fun q => (em _).imp id (fun h a ha => h ⟨a, ha⟩)
  have hRe := hR i j e
  refine ⟨gR i j e, ⟨⟨fun p => e (Sum.inl p), ?_⟩, ?_, ?_, ?_⟩, ⟨⟨g, ?_⟩, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  -- inl monotone
  · intro x y h
    rw [hRe]; exact h
  -- inl injective
  · intro a b h
    exact Sum.inl_injective (e.injective h)
  -- inl reflects
  · intro a b h
    rw [hRe] at h; exact h
  -- inl downClosed
  · intro a x h
    obtain ⟨s, rfl⟩ := e.surjective x
    rw [hRe] at h
    cases s with
    | inl p => exact ⟨p, rfl⟩
    | inr q => simp [gleB] at h
  -- inr monotone
  · intro q q' h
    rcases hcase q with ⟨a, rfl⟩ | hq <;> rcases hcase q' with ⟨a', rfl⟩ | hq'
    · rw [hg1, hg1, hRe]
      exact i.toHom.monotone _ _ (j.reflects _ _ h)
    · rw [hg1, hg2 _ hq', hRe, gleB_mix]
      exact ⟨a, P.le_refl _, h⟩
    · exfalso
      obtain ⟨a'', ha''⟩ := j.downClosed a' q h
      exact hq a'' ha''
    · rw [hg2 _ hq, hg2 _ hq', hRe]; exact h
  -- inr injective
  · intro q q' h
    dsimp only at h
    rcases hcase q with ⟨a, rfl⟩ | hq <;> rcases hcase q' with ⟨a', rfl⟩ | hq'
    · rw [hg1, hg1] at h
      have := Sum.inl_injective (e.injective h)
      rw [i.injective _ _ this]
    · rw [hg1, hg2 _ hq'] at h
      exact absurd (e.injective h) Sum.inl_ne_inr
    · rw [hg2 _ hq, hg1] at h
      exact absurd (e.injective h) Sum.inr_ne_inl
    · rw [hg2 _ hq, hg2 _ hq'] at h
      exact congrArg Subtype.val (Sum.inr_injective (e.injective h))
  -- inr reflects
  · intro q q' h
    dsimp only at h
    rcases hcase q with ⟨a, rfl⟩ | hq <;> rcases hcase q' with ⟨a', rfl⟩ | hq'
    · rw [hg1, hg1, hRe] at h
      exact j.toHom.monotone _ _ (i.reflects _ _ h)
    · rw [hg1, hg2 _ hq', hRe, gleB_mix] at h
      obtain ⟨a'', h1, h2⟩ := h
      exact Q.le_trans _ _ _ (j.toHom.monotone _ _ (i.reflects _ _ h1)) h2
    · rw [hg2 _ hq, hg1, hRe] at h
      simp [gleB] at h
    · rw [hg2 _ hq, hg2 _ hq', hRe] at h; exact h
  -- inr downClosed
  · intro q x h
    dsimp only at h ⊢
    obtain ⟨s, rfl⟩ := e.surjective x
    rcases hcase q with ⟨a, rfl⟩ | hq
    · rw [hg1, hRe] at h
      cases s with
      | inl p =>
        obtain ⟨a'', rfl⟩ := i.downClosed a p h
        exact ⟨j.toHom.toFun a'', hg1 a''⟩
      | inr q'' => simp [gleB] at h
    · rw [hg2 _ hq, hRe] at h
      cases s with
      | inl p =>
        rw [gleB_mix] at h
        obtain ⟨a, h1, _⟩ := h
        obtain ⟨a'', rfl⟩ := i.downClosed a p h1
        exact ⟨_, hg1 a''⟩
      | inr q'' => exact ⟨q''.1, hg2 _ q''.2⟩
  -- pushout commutes
  · apply hext
    funext a
    exact (hg1 a).symm
  -- universal property
  · intro Z u v huv
    have huv' : ∀ a, u.toFun (i.toHom.toFun a) = v.toFun (j.toHom.toFun a) :=
      fun a => congrFun (congrArg PosetHom.toFun huv) a
    let wF : Fin n → Fin Z.card := fun x => Sum.elim u.toFun (fun q => v.toFun q.1) (e.symm x)
    have hw : ∀ s, wF (e s) = Sum.elim u.toFun (fun q => v.toFun q.1) s := by
      intro s; simp [wF]
    have hmono : ∀ x y, (gR i j e).le x y = true → Z.le (wF x) (wF y) = true := by
      intro x y h
      obtain ⟨s, rfl⟩ := e.surjective x
      obtain ⟨t, rfl⟩ := e.surjective y
      rw [hw, hw]
      rw [hRe] at h
      cases s with
      | inl p =>
        cases t with
        | inl p' => exact u.monotone _ _ h
        | inr q =>
          rw [gleB_mix] at h
          obtain ⟨a, h1, h2⟩ := h
          have k1 := u.monotone _ _ h1
          rw [huv' a] at k1
          exact Z.le_trans _ _ _ k1 (v.monotone _ _ h2)
      | inr q =>
        cases t with
        | inl p' => simp [gleB] at h
        | inr q' => exact v.monotone _ _ h
    refine ⟨⟨wF, hmono⟩, ?_, ?_, ?_⟩
    · apply hext
      funext p
      show wF (e (Sum.inl p)) = u.toFun p
      rw [hw]; rfl
    · apply hext
      funext q
      show wF (g q) = v.toFun q
      rcases hcase q with ⟨a, rfl⟩ | hq
      · rw [hg1, hw]; exact huv' a
      · rw [hg2 _ hq, hw]; rfl
    · intro w' h1 h2
      apply hext
      funext x
      obtain ⟨s, rfl⟩ := e.surjective x
      show w'.toFun (e s) = wF (e s)
      rw [hw]
      cases s with
      | inl p => exact congrFun (congrArg PosetHom.toFun h1) p
      | inr q =>
        have := congrFun (congrArg PosetHom.toFun h2) q.1
        change w'.toFun (g q.1) = v.toFun q.1 at this
        rw [hg2 _ q.2] at this
        exact this
  -- separation
  · intro p q hp hq
    show (gR i j e).le (e (Sum.inl p)) (g q) = false ∧ (gR i j e).le (g q) (e (Sum.inl p)) = false
    rw [hg2 _ hq, hRe, hRe]
    constructor
    · rw [Bool.eq_false_iff]
      intro h
      rw [gleB_mix] at h
      obtain ⟨a, h1, _⟩ := h
      obtain ⟨a', ha'⟩ := i.downClosed a p h1
      exact hp a' ha'
    · rfl

def anti2 : FinPos where
  card := 2
  le x y := decide (x = y)
  le_refl x := by simp
  le_antisymm x y h _ := by simpa using h
  le_trans x y z h1 h2 := by
    simp only [decide_eq_true_eq] at *
    exact h1.trans h2

theorem part2b : ∃ (A P Q : FinPos) (i : PosetHom A P) (j : PosetHom A Q),
        (∀ a₁ a₂, i.toFun a₁ = i.toFun a₂ → a₁ = a₂) ∧
        (∀ a₁ a₂, j.toFun a₁ = j.toFun a₂ → a₁ = a₂) ∧
        ∀ (Z : FinPos) (u : PosetHom P Z) (v : PosetHom Q Z),
          FinPosCat.comp u i = FinPosCat.comp v j →
          ∃ p₁ p₂ : Fin P.card, p₁ ≠ p₂ ∧ u.toFun p₁ = u.toFun p₂ := by
  refine ⟨anti2, simplexPoset 1, simplexPoset 1,
    ⟨fun x => x, fun x y h => ?_⟩, ⟨fun x => Fin.rev x, fun x y h => ?_⟩, ?_, ?_, ?_⟩
  · have : x = y := by simpa [anti2] using h
    subst this; exact (simplexPoset 1).le_refl _
  · have : x = y := by simpa [anti2] using h
    subst this; exact (simplexPoset 1).le_refl _
  · intro a b h; exact h
  · intro a b h; exact Fin.rev_injective h
  · intro Z u v huv
    have huv' : ∀ a, u.toFun a = v.toFun (Fin.rev a) :=
      fun a => congrFun (congrArg PosetHom.toFun huv) a
    have hu := u.monotone ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
    have hv := v.monotone ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
    have e0 : u.toFun ⟨0, by decide⟩ = v.toFun ⟨1, by decide⟩ := huv' ⟨0, by decide⟩
    have e1 : u.toFun ⟨1, by decide⟩ = v.toFun ⟨0, by decide⟩ := huv' ⟨1, by decide⟩
    refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, fun h => by simpa using congrArg Fin.val h, ?_⟩
    rw [← e0, ← e1] at hv
    exact Z.le_antisymm _ _ hu hv

theorem globe_aux (X Y : Nat) (f g : GlobeHom X Y) (h : globeMapFin f = globeMapFin g) :
    f = g := by
  cases f with
  | id =>
    cases g with
    | id => rfl
    | face hlt s => exact absurd hlt (Nat.lt_irrefl _)
  | face hlt s =>
    cases g with
    | id => exact absurd hlt (Nat.lt_irrefl _)
    | face hlt' s' =>
      have key := congrArg (fun F : PosetHom (globePoset X) (globePoset Y) =>
        (F.toFun ⟨2 * X, by show 2 * X < 2 * X + 1; omega⟩).val) h
      simp [globeMapFin] at key
      cases s <;> cases s' <;> first | rfl | simp_all

theorem globe_faithful : IsFaithful globeToFinPos := by
  intro X Y f g h
  exact globe_aux X Y f g h

theorem yoneda : ∀ (P : FinPos) (F : FinPosPresheaf),
        ∃ (toVal : FinPosPShHom (yonedaFinPos P) F → F.obj P)
          (ofVal : F.obj P → FinPosPShHom (yonedaFinPos P) F),
          (∀ α, ofVal (toVal α) = α) ∧ (∀ x, toVal (ofVal x) = x) := by
  intro P F
  refine ⟨fun α => α.app P (FinPosCat.id P), fun x => ⟨fun Q f => F.map f x, fun f y => ?_⟩, ?_, ?_⟩
  · exact F.map_comp y f x
  · intro α
    cases α with
    | mk app nat =>
      have hh : (fun Q f => F.map f (app P (FinPosCat.id P))) = app := by
        funext Q f
        exact (nat f (FinPosCat.id P)).symm
      have key : ∀ (a1 a2 : (P_1 : FinPos) → (yonedaFinPos P).obj P_1 → F.obj P_1) n1 n2,
          a1 = a2 → (FinPosPShHom.mk a1 n1 : FinPosPShHom (yonedaFinPos P) F) = FinPosPShHom.mk a2 n2 := by
        intro a1 a2 n1 n2 h; subst h; rfl
      exact key _ _ _ _ hh
  · intro x
    exact F.map_id P x

def triH : BaasHyperstructure where
  card := 4
  level x := if x.val = 3 then 1 else 0
  inc x y := decide (x.val ≠ 3 ∧ y.val = 3)
  inc_level x y h := by
    simp only [decide_eq_true_eq] at h
    simp [h.1, h.2]

theorem part3b : ∃ H : BaasHyperstructure, IsIsoObj (C := FinPosCat) (incidencePoset H) baasTriadPoset := by
  refine ⟨triH, ⟨fun x => x, ?_⟩, ⟨fun x => x, ?_⟩, rfl, rfl⟩
  · change ∀ x y : Fin 4, reachStep triH.inc (maxLevel triH) x y = true →
      decide (x.val = y.val ∨ y.val = 3) = true
    intro x y; fin_cases x <;> fin_cases y <;> decide +kernel
  · change ∀ x y : Fin 4, decide (x.val = y.val ∨ y.val = 3) = true →
      reachStep triH.inc (maxLevel triH) x y = true
    intro x y; fin_cases x <;> fin_cases y <;> decide +kernel

theorem iso_inv {X : FinPos} (h : IsIsoObj (C := FinPosCat) baasTriadPoset X) :
    ∃ (f : PosetHom baasTriadPoset X) (g : PosetHom X baasTriadPoset),
      ∀ x, g.toFun (f.toFun x) = x := by
  obtain ⟨f, g, hgf, _⟩ := h
  exact ⟨f, g, fun x => congrFun (congrArg PosetHom.toFun hgf) x⟩

theorem incomp {X : FinPos} (f : PosetHom baasTriadPoset X) (g : PosetHom X baasTriadPoset)
    (hgf : ∀ x, g.toFun (f.toFun x) = x) (a b : Fin 4) (hab : baasTriadPoset.le a b = false) :
    X.le (f.toFun a) (f.toFun b) = false := by
  rw [Bool.eq_false_iff]
  intro h
  have := g.monotone _ _ h
  rw [hgf a, hgf b] at this
  rw [this] at hab
  exact Bool.noConfusion hab

theorem triad_simplex : ∀ n : Nat, ¬ IsIsoObj (C := FinPosCat) baasTriadPoset (deltaToFinPos.obj n) := by
  intro n h
  obtain ⟨f, g, hgf⟩ := iso_inv h
  have h01 := incomp f g hgf 0 1 (by decide)
  have h10 := incomp f g hgf 1 0 (by decide)
  simp [deltaToFinPos, simplexPoset] at h01 h10
  omega

theorem triad_globe : ∀ n : Nat, ¬ IsIsoObj (C := FinPosCat) baasTriadPoset (globeToFinPos.obj n) := by
  intro n h
  obtain ⟨f, g, hgf⟩ := iso_inv h
  have h01 := incomp f g hgf 0 1 (by decide)
  have h10 := incomp f g hgf 1 0 (by decide)
  have h02 := incomp f g hgf 0 2 (by decide)
  have h20 := incomp f g hgf 2 0 (by decide)
  have h12 := incomp f g hgf 1 2 (by decide)
  have h21 := incomp f g hgf 2 1 (by decide)
  simp [globeToFinPos, globePoset] at h01 h10 h02 h20 h12 h21
  omega

theorem bitLe_zero : ∀ k b, bitLe k 0 b = true := by
  intro k
  induction k with
  | zero => intro b; rfl
  | succ k ih => intro b; simp [bitLe, ih]

theorem triad_cube : ∀ n : Nat, ¬ IsIsoObj (C := FinPosCat) baasTriadPoset (cubeToFinPos.obj n) := by
  intro n h
  obtain ⟨f, g, hgf⟩ := iso_inv h
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  have k0 := g.monotone ⟨0, hpos⟩ (f.toFun (0 : Fin 4)) (bitLe_zero n _)
  have k1 := g.monotone ⟨0, hpos⟩ (f.toFun (1 : Fin 4)) (bitLe_zero n _)
  rw [hgf (0 : Fin 4)] at k0
  rw [hgf (1 : Fin 4)] at k1
  simp [baasTriadPoset] at k0 k1
  omega

end OMA.P_mo_244470

open OMA.P_mo_244470 in
theorem OMA.solution : type_of% @OMA.S_mo_244470.main := by
  refine ⟨⟨⟨fun h => ⟨h, rfl⟩, fun f g h => h⟩, globe_faithful,
    ⟨fun h => ⟨h, rfl⟩, fun f g h => h⟩, ⟨fun h => ⟨h, rfl⟩, fun f g h => h⟩⟩,
    ⟨fun A P Q i j => ?_, part2b⟩, ⟨yoneda, part3b⟩, ⟨triad_simplex, triad_globe, triad_cube⟩⟩
  classical
  exact glue A P Q i j (Fintype.equivFin _)
