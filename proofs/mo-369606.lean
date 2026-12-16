import OMAStatements.S_mo_369606
import Mathlib
-- Credit: @pankajarm

namespace OMA.X369

open OMA.S_mo_369606

section
variable {m : Nat} {P : FinPoset m}

theorem dsExt {A B : DownSet P} (h : ∀ x, A.mem x = B.mem x) : A = B := by
  cases A; cases B
  simp only [DownSet.mk.injEq]
  funext x; exact h x

theorem part1 (A B C : DownSet P) :
      dsJoin A B = dsJoin B A ∧
      dsJoin (dsJoin A B) C = dsJoin A (dsJoin B C) ∧
      dsMeet A B = dsMeet B A ∧
      dsMeet (dsMeet A B) C = dsMeet A (dsMeet B C) ∧
      dsJoin A (dsBot P) = A ∧
      dsMeet A (dsTop P) = A ∧
      dsMeet A (dsJoin A B) = A ∧
      dsMeet A (dsJoin B C) = dsJoin (dsMeet A B) (dsMeet A C) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine dsExt fun x => ?_ <;>
    simp only [dsJoin, dsMeet, dsBot, dsTop] <;>
    cases A.mem x <;> cases B.mem x <;> cases C.mem x <;> rfl

theorem joinBot (X : DownSet P) : dsJoin (dsBot P) X = X := dsExt fun x => by
  simp only [dsJoin, dsBot, Bool.false_or]

theorem joinBotR (X : DownSet P) : dsJoin X (dsBot P) = X := dsExt fun x => by
  simp only [dsJoin, dsBot, Bool.or_false]

theorem principalInj {p q : Fin m} (h : principal P p = principal P q) : p = q := by
  have h1 := congrArg (fun I => I.mem p) h
  have h2 := congrArg (fun I => I.mem q) h
  simp only [principal] at h1 h2
  exact P.le_antisymm _ _ (h1 ▸ P.le_refl p) (h2 ▸ P.le_refl q)

theorem joinEqIff (A B : DownSet P) :
    dsJoin A B = B ↔ ∀ x, A.mem x = true → B.mem x = true := by
  constructor
  · intro h x hx
    have := congrArg (fun I => I.mem x) h
    simp only [dsJoin, hx, Bool.true_or] at this
    exact this.symm
  · intro h
    refine dsExt fun x => ?_
    simp only [dsJoin]
    cases hA : A.mem x
    · rfl
    · rw [h x hA]; rfl

theorem memIff (I : DownSet P) (x : Fin m) :
    I.mem x = true ↔ dsJoin (principal P x) I = I := by
  rw [joinEqIff]
  constructor
  · intro hx y hy
    exact I.closed y x hy hx
  · intro h
    exact h x (P.le_refl x)

theorem leIff (x y : Fin m) :
    P.le x y = true ↔ dsJoin (principal P x) (principal P y) = principal P y := by
  rw [← memIff]; rfl

theorem existsMax (I : DownSet P) (h : ∃ x, I.mem x = true) :
    ∃ p, I.mem p = true ∧ ∀ x, I.mem x = true → P.le p x = true → x = p := by
  classical
  let s := Finset.univ.filter (fun x => I.mem x = true)
  have hne : s.Nonempty := by
    obtain ⟨x, hx⟩ := h
    exact ⟨x, by simp [s, hx]⟩
  obtain ⟨p, hp, hmin⟩ :=
    s.exists_min_image (fun y => (Finset.univ.filter (fun z => P.le y z = true)).card) hne
  refine ⟨p, by simpa [s] using hp, fun x hx hpx => ?_⟩
  by_contra hne'
  have hlt : (Finset.univ.filter (fun z => P.le x z = true)).card <
      (Finset.univ.filter (fun z => P.le p z = true)).card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨p, by simp [P.le_refl], ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro hxp
      exact hne' (P.le_antisymm _ _ hxp hpx)
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact P.le_trans _ _ _ hpx hz
  have := hmin x (by simp [s, hx])
  omega

theorem joinIrredIff (I : DownSet P) : IsJoinIrred P I ↔ ∃ p : Fin m, I = principal P p := by
  constructor
  · rintro ⟨hne, hirr⟩
    have hex : ∃ x, I.mem x = true := by
      by_contra hc
      push Not at hc
      exact hne (dsExt fun x => by simpa [dsBot] using hc x)
    obtain ⟨p, hp, hmax⟩ := existsMax I hex
    let B : DownSet P := ⟨fun x => I.mem x && !P.le p x, fun x y hxy hy => by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hy ⊢
      refine ⟨I.closed x y hxy hy.1, ?_⟩
      cases hpx : P.le p x
      · rfl
      · have := P.le_trans _ _ _ hpx hxy
        rw [hy.2] at this
        exact absurd this (by simp)⟩
    have hI : I = dsJoin (principal P p) B := by
      refine dsExt fun x => ?_
      simp only [dsJoin, principal, B]
      cases hI : I.mem x
      · cases hxp : P.le x p
        · rfl
        · rw [I.closed x p hxp hp] at hI; exact absurd hI (by simp)
      · cases hpx : P.le p x
        · simp
        · have := hmax x hI hpx
          subst this
          simp [P.le_refl]
    rcases hirr _ _ hI with h | h
    · exact ⟨p, h⟩
    · exfalso
      have := congrArg (fun J => J.mem p) h
      simp only [B, hp, P.le_refl] at this
      exact absurd this (by simp)
  · rintro ⟨p, rfl⟩
    refine ⟨fun h => ?_, fun A B h => ?_⟩
    · have := congrArg (fun J => J.mem p) h
      simp only [principal, dsBot, P.le_refl] at this
      exact absurd this (by simp)
    · have hp := congrArg (fun J => J.mem p) h
      simp only [principal, dsJoin, P.le_refl] at hp
      have hA : ∀ x, A.mem x = true → P.le x p = true := fun x hx => by
        have := congrArg (fun J => J.mem x) h
        simp only [principal, dsJoin, hx, Bool.true_or] at this
        exact this
      have hB : ∀ x, B.mem x = true → P.le x p = true := fun x hx => by
        have := congrArg (fun J => J.mem x) h
        simp only [principal, dsJoin, hx, Bool.or_true] at this
        exact this
      cases hAp : A.mem p
      · rw [hAp, Bool.false_or] at hp
        right
        refine dsExt fun x => ?_
        simp only [principal]
        cases hx : B.mem x
        · cases hxp : P.le x p
          · rfl
          · rw [B.closed x p hxp hp.symm] at hx; exact absurd hx (by simp)
        · exact hB x hx
      · left
        refine dsExt fun x => ?_
        simp only [principal]
        cases hx : A.mem x
        · cases hxp : P.le x p
          · rfl
          · rw [A.closed x p hxp hAp] at hx; exact absurd hx (by simp)
        · exact hA x hx

theorem laInj (L : LatticeAut P) {A B : DownSet P} (h : L.toFun A = L.toFun B) : A = B := by
  rw [← L.left_inv A, h, L.left_inv]

theorem laInvInj (L : LatticeAut P) {A B : DownSet P} (h : L.invFun A = L.invFun B) : A = B := by
  rw [← L.right_inv A, h, L.right_inv]

theorem laInvJoin (L : LatticeAut P) (A B : DownSet P) :
    L.invFun (dsJoin A B) = dsJoin (L.invFun A) (L.invFun B) := by
  apply laInj L
  rw [L.map_join, L.right_inv, L.right_inv, L.right_inv]

theorem laInvMeet (L : LatticeAut P) (A B : DownSet P) :
    L.invFun (dsMeet A B) = dsMeet (L.invFun A) (L.invFun B) := by
  apply laInj L
  rw [L.map_meet, L.right_inv, L.right_inv, L.right_inv]

def laInv (L : LatticeAut P) : LatticeAut P :=
  ⟨L.invFun, L.toFun, L.right_inv, L.left_inv, laInvJoin L, laInvMeet L⟩

theorem laBot (L : LatticeAut P) : L.toFun (dsBot P) = dsBot P := by
  have h := L.map_join (dsBot P) (L.invFun (dsBot P))
  rw [joinBot, L.right_inv, joinBotR] at h
  rw [← h]

theorem laIrred (L : LatticeAut P) {I : DownSet P} (h : IsJoinIrred P I) :
    IsJoinIrred P (L.toFun I) := by
  obtain ⟨hne, hirr⟩ := h
  refine ⟨fun h0 => hne (laInj L (h0.trans (laBot L).symm)), fun A B hAB => ?_⟩
  have hI : I = dsJoin (L.invFun A) (L.invFun B) := by
    rw [← laInvJoin, ← hAB, L.left_inv]
  rcases hirr _ _ hI with h | h
  · left; rw [h, L.right_inv]
  · right; rw [h, L.right_inv]

theorem laPrincipal (L : LatticeAut P) (p : Fin m) :
    ∃ q, L.toFun (principal P p) = principal P q :=
  (joinIrredIff _).1 (laIrred L ((joinIrredIff _).2 ⟨p, rfl⟩))

theorem memL (L : LatticeAut P) (τ : Fin m → Fin m)
    (hτ : ∀ x, L.invFun (principal P x) = principal P (τ x)) (I : DownSet P) (x : Fin m) :
    (L.toFun I).mem x = I.mem (τ x) := by
  have : (L.toFun I).mem x = true ↔ I.mem (τ x) = true := by
    rw [memIff, memIff, ← hτ]
    constructor
    · intro h
      have := congrArg L.invFun h
      rw [laInvJoin, L.left_inv] at this
      exact this
    · intro h
      apply laInvInj L
      rw [laInvJoin, L.left_inv]
      exact h
  cases h1 : (L.toFun I).mem x <;> cases h2 : I.mem (τ x) <;> simp_all

theorem laExt (L M : LatticeAut P) (h : ∀ I, L.toFun I = M.toFun I) : L = M := by
  have hinv : ∀ I, L.invFun I = M.invFun I := by
    intro I
    apply laInj L
    rw [L.right_inv, h, M.right_inv]
  cases L; cases M
  simp only [LatticeAut.mk.injEq]
  exact ⟨funext h, funext hinv⟩

theorem paExt (f g : PosetAut P) (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  have hinv : ∀ x, f.invFun x = g.invFun x := by
    intro x
    have := f.left_inv (g.invFun x)
    rw [h, g.right_inv] at this
    exact this
  cases f; cases g
  simp only [PosetAut.mk.injEq]
  exact ⟨funext h, funext hinv⟩

theorem leInvF (f : PosetAut P) (x y : Fin m) :
    P.le (f.invFun x) (f.invFun y) = P.le x y := by
  rw [← f.map_le, f.right_inv, f.right_inv]

def phiF (f : PosetAut P) : LatticeAut P where
  toFun I := ⟨fun x => I.mem (f.invFun x), fun x y hxy hy =>
    I.closed _ _ (by rw [leInvF]; exact hxy) hy⟩
  invFun I := ⟨fun x => I.mem (f.toFun x), fun x y hxy hy =>
    I.closed _ _ (by rw [f.map_le]; exact hxy) hy⟩
  left_inv I := dsExt fun x => by simp only [f.left_inv]
  right_inv I := dsExt fun x => by simp only [f.right_inv]
  map_join A B := dsExt fun x => rfl
  map_meet A B := dsExt fun x => rfl

theorem phiPrincipal (f : PosetAut P) (p : Fin m) :
    (phiF f).toFun (principal P p) = principal P (f.toFun p) := dsExt fun x => by
  show P.le (f.invFun x) p = P.le x (f.toFun p)
  rw [← f.map_le, f.right_inv]

theorem phiBij : IsBijective (phiF (P := P)) := by
  classical
  refine ⟨fun f g h => paExt f g fun p => principalInj (P := P) ?_, fun L => ?_⟩
  · rw [← phiPrincipal, ← phiPrincipal, h]
  · let σ : Fin m → Fin m := fun p => Classical.choose (laPrincipal L p)
    let τ : Fin m → Fin m := fun p => Classical.choose (laPrincipal (laInv L) p)
    have hσ : ∀ p, L.toFun (principal P p) = principal P (σ p) :=
      fun p => Classical.choose_spec (laPrincipal L p)
    have hτ : ∀ p, L.invFun (principal P p) = principal P (τ p) :=
      fun p => Classical.choose_spec (laPrincipal (laInv L) p)
    have hl : ∀ x, τ (σ x) = x := fun x => principalInj (by rw [← hτ, ← hσ, L.left_inv])
    have hr : ∀ x, σ (τ x) = x := fun x => principalInj (by rw [← hσ, ← hτ, L.right_inv])
    have hle : ∀ x y, P.le (σ x) (σ y) = P.le x y := by
      intro x y
      have : P.le (σ x) (σ y) = true ↔ P.le x y = true := by
        rw [leIff, leIff, ← hσ, ← hσ, ← L.map_join]
        exact ⟨fun h => laInj L h, fun h => by rw [h]⟩
      cases h1 : P.le (σ x) (σ y) <;> cases h2 : P.le x y <;> simp_all
    refine ⟨⟨σ, τ, hl, hr, hle⟩, laExt _ _ fun I => dsExt fun x => ?_⟩
    rw [memL L τ hτ]
    rfl

theorem part2 :
      (∀ I : DownSet P, IsJoinIrred P I ↔ ∃ p : Fin m, I = principal P p) ∧
      (∃ Φ : PosetAut P → LatticeAut P,
        IsBijective Φ ∧
        Φ (posetAutId P) = latticeAutId P ∧
        ∀ f g : PosetAut P, Φ (posetAutComp f g) = latticeAutComp (Φ f) (Φ g)) :=
  ⟨joinIrredIff, phiF, phiBij, laExt _ _ fun I => dsExt fun x => rfl,
    fun f g => laExt _ _ fun I => dsExt fun x => rfl⟩

theorem fixLe (f : PosetAut P) (x : Fin m) (h : P.le x (f.toFun x) = true) : f.toFun x = x := by
  let e : Equiv.Perm (Fin m) := ⟨f.toFun, f.invFun, f.left_inv, f.right_inv⟩
  have hpos : 0 < orderOf e := orderOf_pos e
  have hk : (e ^ orderOf e) x = x := by rw [pow_orderOf_eq_one]; rfl
  rw [Equiv.Perm.coe_pow] at hk
  have h2 : ∀ i, P.le (f.toFun^[i] x) (f.toFun^[i + 1] x) = true := by
    intro i
    induction i with
    | zero => exact h
    | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' _ (i + 1), f.map_le]
      exact ih
  have h3 : ∀ i, P.le (f.toFun x) (f.toFun^[i + 1] x) = true := by
    intro i
    induction i with
    | zero => exact P.le_refl _
    | succ i ih => exact P.le_trans _ _ _ ih (h2 (i + 1))
  obtain ⟨j, hj⟩ : ∃ j, orderOf e = j + 1 := ⟨orderOf e - 1, by omega⟩
  have := h3 j
  rw [← hj] at this
  change P.le (f.toFun x) ((⇑e)^[orderOf e] x) = true at this
  rw [hk] at this
  exact P.le_antisymm _ _ this h

def iotaA {k : Nat} (e : Fin k → Fin m) (S : Fin k → Bool) : DownSet P :=
  ⟨fun x => decide (∃ i, S i = true ∧ P.le x (e i) = true), fun x y hxy hy => by
    simp only [decide_eq_true_eq] at hy ⊢
    obtain ⟨i, hi, hle⟩ := hy
    exact ⟨i, hi, P.le_trans _ _ _ hxy hle⟩⟩

theorem iotaMem {k : Nat} (e : Fin k → Fin m) (he : IsAntichain P e) (S : Fin k → Bool)
    (i : Fin k) : (iotaA (P := P) e S).mem (e i) = S i := by
  show decide _ = _
  cases hS : S i
  · simp only [decide_eq_false_iff_not]
    rintro ⟨j, hj, hle⟩
    have := he.2 i j hle
    subst this
    rw [hS] at hj
    exact absurd hj (by simp)
  · simp only [decide_eq_true_eq]
    exact ⟨i, hS, P.le_refl _⟩

theorem iotaInj {k : Nat} (e : Fin k → Fin m) (he : IsAntichain P e) :
    Function.Injective (iotaA (P := P) e) := by
  intro S S' h
  funext i
  rw [← iotaMem e he S, h, iotaMem e he S']

theorem part3 :
      (∀ (f : PosetAut P) (x : Fin m), P.le x (f.toFun x) = true → f.toFun x = x) ∧
      (∀ (k : Nat) (e : Fin k → Fin m),
        IsAntichain P e → ∃ ι : (Fin k → Bool) → DownSet P, Function.Injective ι) ∧
      (∀ (n μ : Nat) (G : FinGroup n) (φ : Fin n → LatticeAut P),
        2 ≤ n →
        (∀ g h : Fin n, φ (G.mul g h) = latticeAutComp (φ g) (φ h)) →
        (∀ g : Fin n, φ g = latticeAutId P → g = G.one) →
        (∀ (act : Fin n → PosetAut P),
          (∀ g : Fin n, ∀ p : Fin m,
            (φ g).toFun (principal P p) = principal P ((act g).toFun p)) →
          (∀ p : Fin m,
            (∃ g : Fin n, (act g).toFun p ≠ p) →
            ∃ e : Fin μ → Fin m, Function.Injective e ∧
              ∀ i : Fin μ, ∃ g : Fin n, e i = (act g).toFun p)) →
        ∃ ι : (Fin μ → Bool) → DownSet P, Function.Injective ι) := by
  refine ⟨fixLe, fun k e he => ⟨iotaA e, iotaInj e he⟩, ?_⟩
  intro n μ G φ hn hhom hfaith hall
  classical
  let act : Fin n → PosetAut P := fun g => Classical.choose (phiBij.2 (φ g))
  have hact : ∀ g p, (φ g).toFun (principal P p) = principal P ((act g).toFun p) := by
    intro g p
    rw [← phiPrincipal]
    have := Classical.choose_spec (phiBij.2 (φ g))
    rw [this]
  have horb := hall act hact
  have hφ1 : ∀ X, (φ G.one).toFun X = X := by
    intro X
    have h := congrArg (fun L => L.toFun X) (hhom G.one G.one)
    simp only [G.one_mul, latticeAutComp] at h
    exact (laInj _ h).symm
  have act1 : ∀ p, (act G.one).toFun p = p := fun p =>
    principalInj (P := P) (by rw [← hact, hφ1])
  have actMul : ∀ g h p, (act (G.mul g h)).toFun p = (act g).toFun ((act h).toFun p) := by
    intro g h p
    apply principalInj (P := P)
    rw [← hact, ← hact, ← hact, hhom]
    rfl
  have hmoved : ∃ p, ∃ g, (act g).toFun p ≠ p := by
    by_contra hc
    push Not at hc
    have hg0 : ∃ g0 : Fin n, g0 ≠ G.one := by
      by_cases h0 : (⟨0, by omega⟩ : Fin n) = G.one
      · refine ⟨⟨1, by omega⟩, fun h1 => ?_⟩
        rw [← h0] at h1
        exact absurd (congrArg Fin.val h1) (by simp)
      · exact ⟨_, h0⟩
    obtain ⟨g0, hg0⟩ := hg0
    apply hg0
    apply hfaith
    have hτ : ∀ x, (φ g0).invFun (principal P x) = principal P (id x) := by
      intro x
      have := hact g0 x
      rw [hc] at this
      rw [← this, (φ g0).left_inv]; rfl
    exact laExt _ _ fun I => dsExt fun x => memL (φ g0) id hτ I x
  obtain ⟨p, hp⟩ := hmoved
  obtain ⟨e, heinj, hein⟩ := horb p hp
  have hanti : IsAntichain P e := by
    refine ⟨heinj, fun i j hle => heinj ?_⟩
    obtain ⟨gi, hgi⟩ := hein i
    obtain ⟨gj, hgj⟩ := hein j
    rw [hgi, hgj] at hle ⊢
    have h1 := (act (G.inv gi)).map_le ((act gi).toFun p) ((act gj).toFun p)
    rw [hle, ← actMul, ← actMul, G.inv_mul, act1] at h1
    have h2 := fixLe _ _ h1
    rw [show (act gi).toFun p = (act gi).toFun ((act (G.mul (G.inv gi) gj)).toFun p) by rw [h2],
      ← actMul, ← G.mul_assoc, G.mul_inv, G.one_mul]
  exact ⟨iotaA e, iotaInj e hanti⟩

theorem part5 (k : Nat) :
      (∃ α : DownSet (antichainPoset k) → (Fin k → Bool), IsBijective α) ∧
      (∃ β : PosetAut (antichainPoset k) → LatticeAut (antichainPoset k),
        IsBijective β) := by
  refine ⟨⟨fun D => D.mem, fun A B h => dsExt fun x => congrFun h x, fun S => ?_⟩, ⟨phiF, phiBij⟩⟩
  refine ⟨⟨S, fun x y hxy hy => ?_⟩, rfl⟩
  have : x = y := of_decide_eq_true hxy
  rw [this]; exact hy

end

end OMA.X369

namespace OMA.X369

open OMA.S_mo_369606

section
variable {n : Nat} (G : FinGroup n)

theorem cancelL {g x y : Fin n} (h : G.mul g x = G.mul g y) : x = y := by
  have := congrArg (G.mul (G.inv g)) h
  rwa [← G.mul_assoc, ← G.mul_assoc, G.inv_mul, G.one_mul, G.one_mul] at this

theorem cancelR {g x y : Fin n} (h : G.mul x g = G.mul y g) : x = y := by
  have := congrArg (fun z => G.mul z (G.inv g)) h
  rwa [G.mul_assoc, G.mul_assoc, G.mul_inv, G.mul_one, G.mul_one] at this

abbrev Pt (n : Nat) : Type := Fin n ⊕ (Fin n × Fin (n + 2))

def hh (hn : 1 ≤ n) (j : Fin (n + 2)) : Fin n := ⟨min j.val (n - 1), by omega⟩

def leB (hn : 1 ≤ n) : Pt n → Pt n → Bool
  | .inl x, .inl y => decide (x = y)
  | .inl x, .inr (y, j) => decide (∃ i : Fin (n + 2), i ≤ j ∧ x = G.mul y (hh hn i))
  | .inr _, .inl _ => false
  | .inr (x, i), .inr (y, j) => decide (x = y ∧ i ≤ j)

variable {G}

theorem leLL (hn : 1 ≤ n) (x y : Fin n) : leB G hn (.inl x) (.inl y) = true ↔ x = y := by
  simp [leB]

theorem leLR (hn : 1 ≤ n) (x y : Fin n) (j : Fin (n + 2)) :
    leB G hn (.inl x) (.inr (y, j)) = true ↔ ∃ i : Fin (n + 2), i ≤ j ∧ x = G.mul y (hh hn i) := by
  simp [leB]

theorem leRL (hn : 1 ≤ n) (x y : Fin n) (j : Fin (n + 2)) :
    leB G hn (.inr (y, j)) (.inl x) = false := rfl

theorem leRR (hn : 1 ≤ n) (x y : Fin n) (i j : Fin (n + 2)) :
    leB G hn (.inr (x, i)) (.inr (y, j)) = true ↔ x = y ∧ i ≤ j := by
  simp [leB]

theorem leRefl (hn : 1 ≤ n) (u : Pt n) : leB G hn u u = true := by
  rcases u with x | ⟨x, j⟩
  · exact (leLL hn x x).2 rfl
  · exact (leRR hn x x j j).2 ⟨rfl, le_refl _⟩

theorem leAntisymm (hn : 1 ≤ n) (u v : Pt n) (h1 : leB G hn u v = true)
    (h2 : leB G hn v u = true) : u = v := by
  rcases u with x | ⟨x, i⟩ <;> rcases v with y | ⟨y, j⟩
  · rw [(leLL hn x y).1 h1]
  · rw [leRL] at h2; exact absurd h2 (by simp)
  · rw [leRL] at h1; exact absurd h1 (by simp)
  · obtain ⟨e1, l1⟩ := (leRR hn x y i j).1 h1
    obtain ⟨_, l2⟩ := (leRR hn y x j i).1 h2
    rw [e1, le_antisymm l1 l2]

theorem leTrans (hn : 1 ≤ n) (u v w : Pt n) (h1 : leB G hn u v = true)
    (h2 : leB G hn v w = true) : leB G hn u w = true := by
  rcases u with x | ⟨x, i⟩ <;> rcases v with y | ⟨y, j⟩ <;> rcases w with z | ⟨z, k⟩
  · rw [(leLL hn x y).1 h1]; exact h2
  · rw [(leLL hn x y).1 h1]; exact h2
  · rw [leRL] at h2; exact absurd h2 (by simp)
  · obtain ⟨i', hi', e⟩ := (leLR hn x y j).1 h1
    obtain ⟨e2, l2⟩ := (leRR hn y z j k).1 h2
    exact (leLR hn x z k).2 ⟨i', le_trans hi' l2, by rw [e, e2]⟩
  · rw [leRL] at h1; exact absurd h1 (by simp)
  · rw [leRL] at h1; exact absurd h1 (by simp)
  · rw [leRL] at h2; exact absurd h2 (by simp)
  · obtain ⟨e1, l1⟩ := (leRR hn x y i j).1 h1
    obtain ⟨e2, l2⟩ := (leRR hn y z j k).1 h2
    exact (leRR hn x z i k).2 ⟨e1.trans e2, le_trans l1 l2⟩

def lam (G : FinGroup n) (g : Fin n) : Pt n → Pt n
  | .inl x => .inl (G.mul g x)
  | .inr (x, j) => .inr (G.mul g x, j)

theorem lamLe (hn : 1 ≤ n) (g : Fin n) (u v : Pt n) :
    leB G hn (lam G g u) (lam G g v) = leB G hn u v := by
  rcases u with x | ⟨x, i⟩ <;> rcases v with y | ⟨y, j⟩
  · simp only [lam, leB]
    exact decide_eq_decide.mpr ⟨cancelL G, fun h => by rw [h]⟩
  · simp only [lam, leB]
    refine decide_eq_decide.mpr ⟨fun ⟨i', hi', e⟩ => ⟨i', hi', cancelL G (by rw [e, G.mul_assoc])⟩,
      fun ⟨i', hi', e⟩ => ⟨i', hi', by rw [e, G.mul_assoc]⟩⟩
  · rfl
  · simp only [lam, leB]
    exact decide_eq_decide.mpr ⟨fun ⟨e, l⟩ => ⟨cancelL G e, l⟩, fun ⟨e, l⟩ => ⟨by rw [e], l⟩⟩

theorem lamMul (g k : Fin n) (u : Pt n) : lam G (G.mul g k) u = lam G g (lam G k u) := by
  rcases u with x | ⟨x, j⟩ <;> simp [lam, G.mul_assoc]

theorem lamOne (u : Pt n) : lam G G.one u = u := by
  rcases u with x | ⟨x, j⟩ <;> simp [lam, G.one_mul]

/-- Classification of order automorphisms of the Birkhoff poset. -/
theorem classify (hn : 1 ≤ n) (s t : Pt n → Pt n) (hst : ∀ u, s (t u) = u) (hts : ∀ u, t (s u) = u)
    (hle : ∀ u v, leB G hn (s u) (s v) = leB G hn u v) : ∃ g, ∀ u, s u = lam G g u := by
  classical
  have hle' : ∀ u v, leB G hn (t u) (t v) = leB G hn u v := by
    intro u v
    rw [← hle, hst, hst]
  have sInj : ∀ u v, s u = s v → u = v := fun u v h => by rw [← hts u, h, hts]
  -- minimal elements go to minimal elements
  have inlGen : ∀ (a b : Pt n → Pt n), (∀ u, a (b u) = u) → (∀ u, b (a u) = u) →
      (∀ u v, leB G hn (b u) (b v) = leB G hn u v) → ∀ x, ∃ y, a (.inl x) = .inl y := by
    intro a b hab hba hleb x
    cases hs : a (.inl x) with
    | inl y => exact ⟨y, rfl⟩
    | inr q =>
      exfalso
      obtain ⟨y, j⟩ := q
      have h1 : leB G hn (.inl (G.mul y (hh hn 0))) (.inr (y, j)) = true :=
        (leLR hn _ y j).2 ⟨0, Fin.zero_le _, rfl⟩
      rw [← hs, ← hleb, hba] at h1
      cases hb : b (.inl (G.mul y (hh hn 0))) with
      | inl z =>
        rw [hb, leLL] at h1
        subst h1
        have := hab (.inl (G.mul y (hh hn 0)))
        rw [hb, hs] at this
        cases this
      | inr q' =>
        obtain ⟨z, k⟩ := q'
        rw [hb, leRL] at h1
        exact absurd h1 (by simp)
  have sL := inlGen s t hst hts hle'
  have tL := inlGen t s hts hst hle
  have sR : ∀ x j, ∃ y k, s (.inr (x, j)) = .inr (y, k) := by
    intro x j
    cases hs : s (.inr (x, j)) with
    | inl z =>
      exfalso
      obtain ⟨w, hw⟩ := tL z
      have := hts (.inr (x, j))
      rw [hs, hw] at this
      cases this
    | inr q => exact ⟨q.1, q.2, rfl⟩
  have tR : ∀ x j, ∃ y k, t (.inr (x, j)) = .inr (y, k) := by
    intro x j
    cases hs : t (.inr (x, j)) with
    | inl z =>
      exfalso
      obtain ⟨w, hw⟩ := sL z
      have := hst (.inr (x, j))
      rw [hs, hw] at this
      cases this
    | inr q => exact ⟨q.1, q.2, rfl⟩
  -- levels are preserved
  have level : ∀ j : Nat, ∀ (hj : j < n + 2) (x : Fin n), ∃ y,
      s (.inr (x, ⟨j, hj⟩)) = .inr (y, ⟨j, hj⟩) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj x
      obtain ⟨y, k, hk⟩ := sR x ⟨j, hj⟩
      have hge : j ≤ k.val := by
        rcases Nat.eq_zero_or_pos j with h0 | hpos
        · omega
        · obtain ⟨y', hy'⟩ := ih (j - 1) (by omega) (by omega) x
          have h1 : leB G hn (.inr (x, ⟨j - 1, by omega⟩)) (.inr (x, ⟨j, hj⟩)) = true :=
            (leRR hn _ _ _ _).2 ⟨rfl, by simp [Fin.le_def]⟩
          rw [← hle, hy', hk, leRR] at h1
          have hne : k.val ≠ j - 1 := by
            intro hkj
            have ek : k = ⟨j - 1, by omega⟩ := Fin.ext hkj
            have : s (.inr (x, ⟨j - 1, by omega⟩)) = s (.inr (x, ⟨j, hj⟩)) := by
              rw [hy', hk, h1.1, ek]
            have := sInj _ _ this
            simp at this
            omega
          have := h1.2
          rw [Fin.le_def] at this
          simp at this
          omega
      have hle2 : k.val ≤ j := by
        by_contra hc
        push Not at hc
        have h1 : leB G hn (.inr (y, ⟨j, hj⟩)) (.inr (y, k)) = true :=
          (leRR hn _ _ _ _).2 ⟨rfl, by rw [Fin.le_def]; simp; omega⟩
        rw [← hk, ← hle', hts] at h1
        obtain ⟨x', j'', hj''⟩ := tR y ⟨j, hj⟩
        rw [hj'', leRR] at h1
        obtain ⟨hx', hjj⟩ := h1
        subst hx'
        rcases Nat.lt_or_ge j''.val j with hlt | hge'
        · obtain ⟨y'', hy''⟩ := ih j''.val hlt j''.isLt x'
          have := hst (.inr (y, ⟨j, hj⟩))
          rw [hj''] at this
          have e : (⟨j''.val, j''.isLt⟩ : Fin (n + 2)) = j'' := rfl
          rw [e] at hy''
          rw [hy''] at this
          simp only [Sum.inr.injEq, Prod.mk.injEq] at this
          have := congrArg Fin.val this.2
          simp at this
          omega
        · have e : j'' = ⟨j, hj⟩ := by
            ext; rw [Fin.le_def] at hjj; simp at hjj ⊢; omega
          have := hst (.inr (y, ⟨j, hj⟩))
          rw [hj'', e, hk] at this
          simp only [Sum.inr.injEq, Prod.mk.injEq] at this
          have := congrArg Fin.val this.2
          simp at this
          omega
      have : k = ⟨j, hj⟩ := by ext; simp; omega
      exact ⟨y, by rw [hk, this]⟩
  -- the chain map τ and the base map π
  let τ : Fin n → Fin n := fun x => Classical.choose (level 0 (by omega) x)
  have hτ : ∀ x, s (.inr (x, 0)) = .inr (τ x, 0) := fun x =>
    Classical.choose_spec (level 0 (by omega) x)
  let π : Fin n → Fin n := fun x => Classical.choose (sL x)
  have hπ : ∀ x, s (.inl x) = .inl (π x) := fun x => Classical.choose_spec (sL x)
  have πInj : ∀ x y, π x = π y → x = y := by
    intro x y h
    have := sInj (.inl x) (.inl y) (by rw [hπ, hπ, h])
    cases this; rfl
  have chain : ∀ x j, s (.inr (x, j)) = .inr (τ x, j) := by
    intro x j
    obtain ⟨y, hy⟩ := level j.val j.isLt x
    have e : (⟨j.val, j.isLt⟩ : Fin (n + 2)) = j := rfl
    rw [e] at hy
    have h1 : leB G hn (.inr (x, 0)) (.inr (x, j)) = true :=
      (leRR hn _ _ _ _).2 ⟨rfl, Fin.zero_le _⟩
    rw [← hle, hτ, hy, leRR] at h1
    rw [hy, h1.1]
  have base : ∀ j : Nat, ∀ (hj : j < n) (x : Fin n),
      π (G.mul x (hh hn ⟨j, by omega⟩)) = G.mul (τ x) (hh hn ⟨j, by omega⟩) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj x
      have h1 : leB G hn (.inl (G.mul x (hh hn ⟨j, by omega⟩))) (.inr (x, ⟨j, by omega⟩)) = true :=
        (leLR hn _ _ _).2 ⟨⟨j, by omega⟩, le_refl _, rfl⟩
      rw [← hle, hπ, chain, leLR] at h1
      obtain ⟨i, hi, e⟩ := h1
      rcases Nat.lt_or_ge i.val j with hlt | hge
      · exfalso
        have h2 := ih i.val hlt (by omega) x
        have e' : (⟨i.val, by omega⟩ : Fin (n + 2)) = i := rfl
        rw [e', ← e] at h2
        have h3 := cancelL G (πInj _ _ h2)
        have := congrArg Fin.val h3
        simp only [hh] at this
        omega
      · have e' : i = ⟨j, by omega⟩ := by
          ext; rw [Fin.le_def] at hi; simp at hi ⊢; omega
        rw [e, e']
  have hhv : ∀ z : Fin n, hh hn ⟨z.val, by omega⟩ = z := by
    intro z; ext; simp only [hh]; omega
  have hπg : ∀ z, π z = G.mul (τ G.one) z := by
    intro z
    have := base z.val z.isLt G.one
    rw [hhv, G.one_mul] at this
    exact this
  have hτg : ∀ x, τ x = G.mul (τ G.one) x := by
    intro x
    have := base 0 (by omega) x
    rw [hπg, ← G.mul_assoc] at this
    exact (cancelR G this).symm
  refine ⟨τ G.one, fun u => ?_⟩
  rcases u with x | ⟨x, j⟩
  · rw [hπ, hπg]; rfl
  · rw [chain, hτg]; rfl

end

theorem cardPt (n : Nat) : Fintype.card (Pt n) = n * n + 3 * n := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

noncomputable def EE (n : Nat) : Fin (n * n + 3 * n) ≃ Pt n :=
  (Fintype.equivFinOfCardEq (cardPt n)).symm

noncomputable def Pfin {n : Nat} (G : FinGroup n) (hn : 1 ≤ n) : FinPoset (n * n + 3 * n) where
  le a b := leB G hn (EE n a) (EE n b)
  le_refl a := leRefl hn _
  le_antisymm a b h1 h2 := (EE n).injective (leAntisymm hn _ _ h1 h2)
  le_trans a b c h1 h2 := leTrans hn _ _ _ h1 h2

noncomputable def lamA {n : Nat} (G : FinGroup n) (hn : 1 ≤ n) (g : Fin n) : PosetAut (Pfin G hn) where
  toFun a := (EE n).symm (lam G g (EE n a))
  invFun a := (EE n).symm (lam G (G.inv g) (EE n a))
  left_inv a := by
    simp only [Equiv.apply_symm_apply]
    rw [← lamMul, G.inv_mul, lamOne, Equiv.symm_apply_apply]
  right_inv a := by
    simp only [Equiv.apply_symm_apply]
    rw [← lamMul, G.mul_inv, lamOne, Equiv.symm_apply_apply]
  map_le a b := by
    show leB G hn (EE n ((EE n).symm _)) (EE n ((EE n).symm _)) = leB G hn _ _
    simp only [Equiv.apply_symm_apply]
    exact lamLe hn g _ _

theorem part4 (n : Nat) (G : FinGroup n) (hn : 1 ≤ n) :
      ∃ (P : FinPoset (n * n + 3 * n)) (ψ : Fin n → LatticeAut P),
        IsBijective ψ ∧
        ψ G.one = latticeAutId P ∧
        ∀ g h : Fin n, ψ (G.mul g h) = latticeAutComp (ψ g) (ψ h) := by
  have lInj : Function.Injective (lamA G hn) := by
    intro g g' h
    have := congrArg (fun f => f.toFun ((EE n).symm (.inl G.one))) h
    simp only [lamA, Equiv.apply_symm_apply] at this
    have := (EE n).symm.injective this
    simp only [lam, Sum.inl.injEq, G.mul_one] at this
    exact this
  have lSurj : ∀ σ : PosetAut (Pfin G hn), ∃ g, lamA G hn g = σ := by
    intro σ
    obtain ⟨g, hg⟩ := classify hn (fun u => EE n (σ.toFun ((EE n).symm u)))
      (fun u => EE n (σ.invFun ((EE n).symm u)))
      (fun u => by simp only [Equiv.symm_apply_apply, σ.right_inv, Equiv.apply_symm_apply])
      (fun u => by simp only [Equiv.symm_apply_apply, σ.left_inv, Equiv.apply_symm_apply])
      (fun u v => by
        have := σ.map_le ((EE n).symm u) ((EE n).symm v)
        change leB G hn _ _ = leB G hn (EE n ((EE n).symm u)) (EE n ((EE n).symm v)) at this
        rw [this, Equiv.apply_symm_apply, Equiv.apply_symm_apply])
    refine ⟨g, paExt _ _ fun a => ?_⟩
    have := hg (EE n a)
    simp only [Equiv.symm_apply_apply] at this
    show (EE n).symm (lam G g (EE n a)) = σ.toFun a
    rw [← this, Equiv.symm_apply_apply]
  refine ⟨Pfin G hn, fun g => phiF (lamA G hn g), ⟨fun g g' h => lInj (phiBij.1 h), fun L => ?_⟩,
    ?_, fun g h => ?_⟩
  · obtain ⟨f, hf⟩ := phiBij.2 L
    obtain ⟨g, hg⟩ := lSurj f
    exact ⟨g, by show phiF (lamA G hn g) = L; rw [hg, hf]⟩
  · have : lamA G hn G.one = posetAutId _ := paExt _ _ fun a => by
      show (EE n).symm (lam G G.one (EE n a)) = a
      rw [lamOne, Equiv.symm_apply_apply]
    show phiF (lamA G hn G.one) = _
    rw [this]
    exact laExt _ _ fun I => dsExt fun x => rfl
  · have : lamA G hn (G.mul g h) = posetAutComp (lamA G hn g) (lamA G hn h) := paExt _ _ fun a => by
      show (EE n).symm (lam G (G.mul g h) (EE n a)) =
        (EE n).symm (lam G g (EE n ((EE n).symm (lam G h (EE n a)))))
      rw [Equiv.apply_symm_apply, lamMul]
    show phiF (lamA G hn (G.mul g h)) = latticeAutComp (phiF (lamA G hn g)) (phiF (lamA G hn h))
    rw [this]
    exact laExt _ _ fun I => dsExt fun x => rfl

end OMA.X369

theorem OMA.solution : type_of% @OMA.S_mo_369606.main :=
  ⟨fun _ _ A B C => OMA.X369.part1 A B C, fun _ _ => OMA.X369.part2, fun _ _ => OMA.X369.part3,
    fun n G hn => OMA.X369.part4 n G hn, OMA.X369.part5⟩
