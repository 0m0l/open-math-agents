import OMAStatements.S_mo_31748

open OMA.S_mo_31748

/-! ## Private Helpers for Pillar 1: Groups, Abelian Monodromy, Primary Obstruction -/

private lemma grp_mul_right_cancel {G : Grp} {a b c : G.Carrier}
    (h : G.mul a c = G.mul b c) : a = b := by
  have h1 := congrArg (fun x => G.mul x (G.inv c)) h
  rw [G.mul_assoc, G.mul_assoc, G.mul_inv, G.mul_one, G.mul_one] at h1
  exact h1

private lemma grpHom_map_one {G H : Grp} (phi : GrpHom G H) : phi.toFun G.one = H.one := by
  apply grp_mul_right_cancel (c := phi.toFun G.one)
  rw [← phi.map_mul, G.one_mul, H.one_mul]

private lemma grpHom_map_inv {G H : Grp} (phi : GrpHom G H) (g : G.Carrier) :
    phi.toFun (G.inv g) = H.inv (phi.toFun g) := by
  apply grp_mul_right_cancel (c := phi.toFun g)
  rw [← phi.map_mul, G.inv_mul, grpHom_map_one, H.inv_mul]

private lemma grp_inv_mul_rev {G : Grp} (a b : G.Carrier) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  apply grp_mul_right_cancel (c := G.mul a b)
  rw [G.inv_mul, G.mul_assoc, ← G.mul_assoc (G.inv a) a b, G.inv_mul, G.one_mul, G.inv_mul]

private lemma zModP_abelian (p : Nat) (hp : p ≥ 1) : IsAbelian (zModP p hp) := by
  intro a b
  apply Fin.ext
  dsimp only [zModP]
  rw [Nat.add_comm]

private lemma prove_pillar1 : Pillar1TrivialLocalSystem := by
  refine ⟨zModP_abelian, ?_⟩
  intro G A hAb phi
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact grpHom_map_one phi
  · intro g h hg hh
    unfold inKer at hg hh ⊢
    rw [phi.map_mul, hg, hh, A.one_mul]
  · intro g hg
    unfold inKer at hg ⊢
    rw [grpHom_map_inv, hg]
    apply grp_mul_right_cancel (c := A.one)
    rw [A.inv_mul, A.one_mul]
  · intro g k hk
    unfold inKer at hk ⊢
    rw [phi.map_mul, phi.map_mul, hk, A.mul_one, grpHom_map_inv, A.mul_inv]
  · intro g a
    unfold monodromyAction
    rw [hAb (phi.toFun g) a, A.mul_assoc, A.mul_inv, A.mul_one]
  · intro f
    refine ⟨?_, ?_, ?_⟩
    · intro g h
      unfold primaryObstruction
      rw [f.map_mul, phi.map_mul, phi.map_mul, grp_inv_mul_rev]
      rw [A.mul_assoc (phi.toFun (f.toFun g)) (phi.toFun (f.toFun h))]
      rw [← A.mul_assoc (phi.toFun (f.toFun h)) (A.inv (phi.toFun h)) (A.inv (phi.toFun g))]
      rw [hAb (A.mul (phi.toFun (f.toFun h)) (A.inv (phi.toFun h))) (A.inv (phi.toFun g))]
      rw [← A.mul_assoc (phi.toFun (f.toFun g)) (A.inv (phi.toFun g))]
    · constructor
      · intro h0 g
        have hg := h0 g
        unfold primaryObstruction at hg
        have h1 := congrArg (fun x => A.mul x (phi.toFun g)) hg
        rw [A.mul_assoc, A.inv_mul, A.mul_one, A.one_mul] at h1
        exact h1
      · intro heq g
        unfold primaryObstruction
        rw [heq g, A.mul_inv]
    · intro h0 k hk
      unfold inKer at hk ⊢
      have heq : phi.toFun (f.toFun k) = phi.toFun k := by
        have hg := h0 k
        unfold primaryObstruction at hg
        have h1 := congrArg (fun x => A.mul x (phi.toFun k)) hg
        rw [A.mul_assoc, A.inv_mul, A.mul_one, A.one_mul] at h1
        exact h1
      rw [heq, hk]

/-! ## Private Helpers for Pillar 2: Regular Abelian Covering and Equivariant Lift -/

private lemma hHatInv_equiv {G : Grp} {C : UnivCoverAction G} (D : EquivLiftData C)
    (g : G.Carrier) (u : C.U) :
    D.hHatInv (C.act g u) = C.act (D.fInv.toFun g) (D.hHatInv u) := by
  have h1 : D.hHat (C.act (D.fInv.toFun g) (D.hHatInv u)) = C.act g u := by
    rw [D.hHat_equiv, D.f_right_inv, D.hHat_right_inv]
  have h2 := congrArg D.hHatInv h1
  rw [D.hHat_left_inv] at h2
  exact h2.symm

private lemma prove_pillar2 : Pillar2CoveringLift := by
  intro G A hAb C phi D hobs
  have hphi : ∀ g : G.Carrier, phi.toFun (D.f.toFun g) = phi.toFun g := by
    intro g
    have hg := hobs g
    unfold primaryObstruction at hg
    have h1 := congrArg (fun x => A.mul x (phi.toFun g)) hg
    rw [A.mul_assoc, A.inv_mul, A.mul_one, A.one_mul] at h1
    exact h1
  have hphiInv : ∀ g : G.Carrier, phi.toFun (D.fInv.toFun g) = phi.toFun g := by
    intro g
    have h1 := hphi (D.fInv.toFun g)
    rw [D.f_right_inv] at h1
    exact h1.symm
  let hTilde : RegCover C phi → RegCover C phi :=
    Quot.lift (fun p => Quot.mk (BorelRel C phi) (D.hHat p.1, p.2)) (by
      intro p q hrel
      cases hrel with
      | step g u a =>
        rw [D.hHat_equiv, ← hphi g]
        exact Quot.sound (BorelRel.step (D.f.toFun g) (D.hHat u) a))
  let hTildeInv : RegCover C phi → RegCover C phi :=
    Quot.lift (fun p => Quot.mk (BorelRel C phi) (D.hHatInv p.1, p.2)) (by
      intro p q hrel
      cases hrel with
      | step g u a =>
        rw [hHatInv_equiv D, ← hphiInv g]
        exact Quot.sound (BorelRel.step (D.fInv.toFun g) (D.hHatInv u) a))
  refine ⟨hTilde, hTildeInv, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    induction x using Quot.ind with
    | _ p => rfl
  · intro x
    induction x using Quot.ind with
    | _ p =>
      change Quot.mk (BorelRel C phi) (D.hHatInv (D.hHat p.1), p.2) = Quot.mk (BorelRel C phi) p
      rw [D.hHat_left_inv]
  · intro x
    induction x using Quot.ind with
    | _ p =>
      change Quot.mk (BorelRel C phi) (D.hHat (D.hHatInv p.1), p.2) = Quot.mk (BorelRel C phi) p
      rw [D.hHat_right_inv]
  · intro b x
    induction x using Quot.ind with
    | _ p => rfl
  · intro b x
    induction x using Quot.ind with
    | _ p => rfl

/-! ## Private Helpers for Pillar 3: Integer Group Action & Infinite Cyclic Covering -/

private lemma iterNat_add {X : Type} (f : X → X) (m n : Nat) (x : X) :
    iterNat f (m + n) x = iterNat f m (iterNat f n x) := by
  induction m with
  | zero =>
    rw [Nat.zero_add]
    rfl
  | succ m ih =>
    rw [Nat.succ_add]
    change f (iterNat f (m + n) x) = f (iterNat f m (iterNat f n x))
    rw [ih]

private lemma iterNat_succ_right {X : Type} (f : X → X) (n : Nat) (x : X) :
    iterNat f (n + 1) x = iterNat f n (f x) := by
  exact iterNat_add f n 1 x

private lemma iterNat_mul {X : Type} (f : X → X) (m n : Nat) (x : X) :
    iterNat (iterNat f n) m x = iterNat f (m * n) x := by
  induction m with
  | zero =>
    rw [Nat.zero_mul]
    rfl
  | succ m ih =>
    change iterNat f n (iterNat (iterNat f n) m x) = iterNat f ((m + 1) * n) x
    rw [Nat.succ_mul, Nat.add_comm (m * n) n, iterNat_add, ih]

private lemma iterNat_left_inv {X : Type} {f g : X → X} (hfg : ∀ x, g (f x) = x)
    (n : Nat) (x : X) : iterNat g n (iterNat f n x) = x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [iterNat_succ_right f n x]
    change g (iterNat g n (iterNat f n (f x))) = x
    rw [ih (f x), hfg x]

private lemma iterInt_step_pos {X : Type} {f g : X → X}
    (hgf : ∀ x, f (g x) = x) (k : Int) (x : X) :
    iterInt f g (k + 1) x = f (iterInt f g k x) := by
  cases k with
  | ofNat n => rfl
  | negSucc n =>
    cases n with
    | zero =>
      change x = f (g x)
      exact (hgf x).symm
    | succ m =>
      have h1 : Int.negSucc (m + 1) + 1 = Int.negSucc m := rfl
      rw [h1]
      change iterNat g (m + 1) x = f (g (iterNat g (m + 1) x))
      exact (hgf (iterNat g (m + 1) x)).symm

private lemma iterInt_step_neg {X : Type} {f g : X → X}
    (hfg : ∀ x, g (f x) = x) (k : Int) (x : X) :
    iterInt f g (k - 1) x = g (iterInt f g k x) := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ m =>
      have h1 : Int.ofNat (m + 1) - 1 = Int.ofNat m := by
        change ((m + 1 : Nat) : Int) - 1 = (m : Int)
        omega
      rw [h1]
      change iterNat f m x = g (f (iterNat f m x))
      exact (hfg (iterNat f m x)).symm
  | negSucc n =>
    have h1 : Int.negSucc n - 1 = Int.negSucc (n + 1) := by omega
    rw [h1]
    rfl

private lemma iterInt_add {X : Type} {f g : X → X}
    (hfg : ∀ x, g (f x) = x) (hgf : ∀ x, f (g x) = x)
    (k₁ k₂ : Int) (x : X) :
    iterInt f g (k₁ + k₂) x = iterInt f g k₁ (iterInt f g k₂ x) := by
  cases k₁ with
  | ofNat n =>
    induction n with
    | zero =>
      have h0 : Int.ofNat 0 + k₂ = k₂ := Int.zero_add k₂
      rw [h0]
      rfl
    | succ m ih =>
      have h1 : Int.ofNat (m + 1) + k₂ = (Int.ofNat m + k₂) + 1 := by
        change ((m + 1 : Nat) : Int) + k₂ = ((m : Int) + k₂) + 1
        omega
      rw [h1, iterInt_step_pos hgf, ih]
      rfl
  | negSucc n =>
    induction n with
    | zero =>
      have h1 : Int.negSucc 0 + k₂ = k₂ - 1 := by omega
      rw [h1, iterInt_step_neg hfg]
      rfl
    | succ m ih =>
      have h1 : Int.negSucc (m + 1) + k₂ = (Int.negSucc m + k₂) - 1 := by omega
      rw [h1, iterInt_step_neg hfg, ih]
      rfl

private lemma iterInt_zero {X : Type} (f g : X → X) (x : X) :
    iterInt f g 0 x = x := rfl

private lemma iterInt_mul_nat {X : Type} (f g : X → X) (r : Nat) (k : Int) (x : X) :
    iterInt (iterNat f r) (iterNat g r) k x = iterInt f g (k * (r : Int)) x := by
  cases k with
  | ofNat n =>
    have h1 : (Int.ofNat n) * (r : Int) = Int.ofNat (n * r) := rfl
    rw [h1]
    exact iterNat_mul f n r x
  | negSucc n =>
    cases r with
    | zero =>
      have h1 : Int.negSucc n * ((0 : Nat) : Int) = 0 := Int.mul_zero (Int.negSucc n)
      rw [h1]
      change iterNat (iterNat g 0) (n + 1) x = x
      induction (n + 1) with
      | zero => rfl
      | succ m ih => exact ih
    | succ r' =>
      have hpos : (n + 1) * (r' + 1) ≥ 1 := Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos r')
      have hsub0 : (n + 1) * (r' + 1) - 1 + 1 = (n + 1) * (r' + 1) := Nat.sub_add_cancel hpos
      have h1 : Int.negSucc n * ((r' + 1 : Nat) : Int) =
          Int.negSucc ((n + 1) * (r' + 1) - 1) := by
        have hns : ∀ k : Nat, Int.negSucc k = - ((k + 1 : Nat) : Int) := fun _ => rfl
        rw [hns n, hns ((n + 1) * (r' + 1) - 1), hsub0, Int.neg_mul]
        rfl
      rw [h1]
      change iterNat (iterNat g (r' + 1)) (n + 1) x =
        iterNat g ((n + 1) * (r' + 1) - 1 + 1) x
      have hpos : (n + 1) * (r' + 1) ≥ 1 := Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos r')
      have hsub : (n + 1) * (r' + 1) - 1 + 1 = (n + 1) * (r' + 1) := Nat.sub_add_cancel hpos
      rw [hsub]
      exact iterNat_mul g (n + 1) (r' + 1) x

private lemma iterNat_continuous {X : Type} (TX : TopSpace X) (f : X → X)
    (hf : Continuous TX TX f) (n : Nat) : Continuous TX TX (iterNat f n) := by
  induction n with
  | zero =>
    intro V hV
    exact hV
  | succ n ih =>
    intro V hV
    exact ih (fun y => V (f y)) (hf V hV)

private lemma iterInt_continuous {X : Type} (TX : TopSpace X) (h : Homeo TX TX) (k : Int) :
    Continuous TX TX (iterInt h.toFun h.invFun k) := by
  cases k with
  | ofNat n => exact iterNat_continuous TX h.toFun h.cont_to n
  | negSucc n => exact iterNat_continuous TX h.invFun h.cont_inv (n + 1)

private lemma zQuotProj_eq_iff {X : Type} {f g : X → X}
    (hfg : ∀ x, g (f x) = x) (hgf : ∀ x, f (g x) = x) (x y : X) :
    zQuotProj f g x = zQuotProj f g y ↔ ∃ k : Int, iterInt f g k x = y := by
  constructor
  · intro heq
    let P : ZQuot f g → Prop :=
      Quot.lift (fun z => ∃ k : Int, iterInt f g k x = z) (by
        intro z₁ z₂ hrel
        cases hrel with
        | step m w =>
          apply propext
          constructor
          · rintro ⟨k, hk⟩
            refine ⟨-m + k, ?_⟩
            rw [iterInt_add hfg hgf, hk, ← iterInt_add hfg hgf]
            have hz : -m + m = 0 := by omega
            rw [hz, iterInt_zero]
          · rintro ⟨k, hk⟩
            refine ⟨m + k, ?_⟩
            rw [iterInt_add hfg hgf, hk])
    have hx : P (zQuotProj f g x) := ⟨0, rfl⟩
    rw [heq] at hx
    exact hx
  · rintro ⟨k, rfl⟩
    exact (Quot.sound (ZOrbitRel.step k x)).symm

private lemma pi_iterInt_cov {X Xtilde : Type}
    {f g : X → X} {ft gt : Xtilde → Xtilde}
    (hfg : ∀ x, g (f x) = x)
    (hgft : ∀ x, ft (gt x) = x)
    (r : Nat) (pi : Xtilde → X)
    (hcov : ∀ x, pi (ft x) = iterNat f r (pi x)) :
    ∀ (k : Int) (x : Xtilde),
      pi (iterInt ft gt k x) = iterInt (iterNat f r) (iterNat g r) k (pi x) := by
  have hcovInv : ∀ x : Xtilde, pi (gt x) = iterNat g r (pi x) := by
    intro x
    have h1 := hcov (gt x)
    rw [hgft x] at h1
    have h2 := congrArg (iterNat g r) h1
    rw [iterNat_left_inv hfg r (pi (gt x))] at h2
    exact h2.symm
  have hcovNat : ∀ (n : Nat) (x : Xtilde),
      pi (iterNat ft n x) = iterNat (iterNat f r) n (pi x) := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro x
      change pi (ft (iterNat ft n x)) = iterNat f r (iterNat (iterNat f r) n (pi x))
      rw [hcov, ih]
  have hcovNeg : ∀ (n : Nat) (x : Xtilde),
      pi (iterNat gt n x) = iterNat (iterNat g r) n (pi x) := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro x
      change pi (gt (iterNat gt n x)) = iterNat g r (iterNat (iterNat g r) n (pi x))
      rw [hcovInv, ih]
  intro k x
  cases k with
  | ofNat n => exact hcovNat n x
  | negSucc n => exact hcovNeg (n + 1) x

private lemma prove_pillar3 : Pillar3InfiniteCyclicCovering := by
  intro X Xtilde TX TXt h r hr pi hpi hTilde hcov hpd
  have hcovInt : ∀ (k : Int) (x : Xtilde),
      pi (iterInt hTilde.toFun hTilde.invFun k x) =
      iterInt h.toFun h.invFun (k * (r : Int)) (pi x) := by
    intro k x
    rw [pi_iterInt_cov h.left_inv hTilde.right_inv r pi hcov k x]
    exact iterInt_mul_nat h.toFun h.invFun r k (pi x)
  have hpd_tilde : ProperlyDiscontinuousZ TXt hTilde := by
    intro x
    obtain ⟨U, ⟨hUopen, hUwand⟩, hUx⟩ := hpd (pi x)
    refine ⟨fun y => U (pi y), ⟨hpi U hUopen, ?_⟩, hUx⟩
    intro k hk y hUy hUky
    rw [hcovInt k y] at hUky
    have hkr : k * (r : Int) ≠ 0 := by
      intro hz
      have : k = 0 ∨ (r : Int) = 0 := Int.mul_eq_zero.mp hz
      cases this with
      | inl h0 => exact hk h0
      | inr hr0 => omega
    exact hUwand (k * (r : Int)) hkr (pi y) hUy hUky
  have hcov_inf : IsInfiniteCyclicCover TXt hTilde := by
    let q := zQuotProj hTilde.toFun hTilde.invFun
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro V hV
      exact hV
    · intro y
      induction y using Quot.ind with
      | _ x => exact ⟨x, rfl⟩
    · intro U hU
      have hpre : (fun x : Xtilde => imageSet q U (q x)) =
          (fun x : Xtilde => ∃ k : Int, U (iterInt hTilde.toFun hTilde.invFun k x)) := by
        funext x
        apply propext
        constructor
        · rintro ⟨z, hUz, hqz⟩
          have ⟨k, hk⟩ := (zQuotProj_eq_iff hTilde.left_inv hTilde.right_inv x z).mp hqz.symm
          exact ⟨k, hk ▸ hUz⟩
        · rintro ⟨k, hUk⟩
          refine ⟨iterInt hTilde.toFun hTilde.invFun k x, hUk, ?_⟩
          exact (zQuotProj_eq_iff hTilde.left_inv hTilde.right_inv _ _).mpr ⟨-k, by
            rw [← iterInt_add hTilde.left_inv hTilde.right_inv]
            have hz : -k + k = 0 := by omega
            rw [hz, iterInt_zero]⟩
      change TXt.IsOpen (fun x => imageSet q U (q x))
      rw [hpre]
      exact TXt.isOpen_sUnion Int
        (fun k x => U (iterInt hTilde.toFun hTilde.invFun k x))
        (fun k => iterInt_continuous TXt hTilde k U hU)
    · intro x k₁ k₂ heq
      obtain ⟨U, ⟨_, hUwand⟩, hUx⟩ := hpd_tilde x
      have h0 : iterInt hTilde.toFun hTilde.invFun (k₁ - k₂) x = x := by
        have h1 := congrArg (iterInt hTilde.toFun hTilde.invFun (-k₂)) heq
        rw [← iterInt_add hTilde.left_inv hTilde.right_inv,
            ← iterInt_add hTilde.left_inv hTilde.right_inv] at h1
        have ha : -k₂ + k₁ = k₁ - k₂ := by omega
        have hb : -k₂ + k₂ = 0 := by omega
        rw [ha, hb, iterInt_zero] at h1
        exact h1
      if hne : k₁ - k₂ = 0 then
        omega
      else
        exact False.elim (hUwand (k₁ - k₂) hne x hUx (h0.symm ▸ hUx))
    · intro y
      induction y using Quot.ind with
      | _ x₀ =>
      obtain ⟨U, ⟨hUopen, hUwand⟩, hUx₀⟩ := hpd_tilde x₀
      let V : ZQuot hTilde.toFun hTilde.invFun → Prop := imageSet q U
      let sheet : Int → Xtilde → Prop :=
        fun k x => U (iterInt hTilde.toFun hTilde.invFun (-k) x)
      refine ⟨V, sheet, ?_, ⟨x₀, hUx₀, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
      · have hpre : (fun x : Xtilde => V (q x)) =
            (fun x : Xtilde => ∃ k : Int, U (iterInt hTilde.toFun hTilde.invFun k x)) := by
          funext x
          apply propext
          constructor
          · rintro ⟨z, hUz, hqz⟩
            have ⟨k, hk⟩ := (zQuotProj_eq_iff hTilde.left_inv hTilde.right_inv x z).mp hqz.symm
            exact ⟨k, hk ▸ hUz⟩
          · rintro ⟨k, hUk⟩
            refine ⟨iterInt hTilde.toFun hTilde.invFun k x, hUk, ?_⟩
            exact (zQuotProj_eq_iff hTilde.left_inv hTilde.right_inv _ _).mpr ⟨-k, by
              rw [← iterInt_add hTilde.left_inv hTilde.right_inv]
              have hz : -k + k = 0 := by omega
              rw [hz, iterInt_zero]⟩
        change TXt.IsOpen (fun x => V (q x))
        rw [hpre]
        exact TXt.isOpen_sUnion Int
          (fun k x => U (iterInt hTilde.toFun hTilde.invFun k x))
          (fun k => iterInt_continuous TXt hTilde k U hUopen)
      · intro k
        exact iterInt_continuous TXt hTilde (-k) U hUopen
      · intro k₁ k₂ hne x hx₁ hx₂
        have hdiff : k₁ - k₂ ≠ 0 := by omega
        have hrew : iterInt hTilde.toFun hTilde.invFun (k₁ - k₂)
            (iterInt hTilde.toFun hTilde.invFun (-k₁) x) =
            iterInt hTilde.toFun hTilde.invFun (-k₂) x := by
          rw [← iterInt_add hTilde.left_inv hTilde.right_inv]
          have hs : (k₁ - k₂) + (-k₁) = -k₂ := by omega
          rw [hs]
        exact hUwand (k₁ - k₂) hdiff _ hx₁ (hrew.symm ▸ hx₂)
      · intro x
        constructor
        · rintro ⟨z, hUz, hqz⟩
          have ⟨k, hk⟩ := (zQuotProj_eq_iff hTilde.left_inv hTilde.right_inv x z).mp hqz.symm
          refine ⟨-k, ?_⟩
          dsimp only [sheet]
          have hnn : -(-k) = k := by omega
          rw [hnn, hk]
          exact hUz
        · rintro ⟨k, hxk⟩
          refine ⟨iterInt hTilde.toFun hTilde.invFun (-k) x, hxk, ?_⟩
          exact (zQuotProj_eq_iff hTilde.left_inv hTilde.right_inv _ _).mpr ⟨k, by
            rw [← iterInt_add hTilde.left_inv hTilde.right_inv]
            have hz : k + (-k) = 0 := by omega
            rw [hz, iterInt_zero]⟩
      · intro k x₁ x₂ hx₁ hx₂ hqeq
        have ⟨m, hm⟩ := (zQuotProj_eq_iff hTilde.left_inv hTilde.right_inv x₁ x₂).mp hqeq
        if hm0 : m = 0 then
          rw [hm0, iterInt_zero] at hm
          exact hm
        else
          have hrew : iterInt hTilde.toFun hTilde.invFun m
              (iterInt hTilde.toFun hTilde.invFun (-k) x₁) =
              iterInt hTilde.toFun hTilde.invFun (-k) x₂ := by
            rw [← iterInt_add hTilde.left_inv hTilde.right_inv,
                ← hm, ← iterInt_add hTilde.left_inv hTilde.right_inv]
            have hs : m + (-k) = (-k) + m := by omega
            rw [hs]
          exact False.elim (hUwand m hm0 _ hx₁ (hrew.symm ▸ hx₂))
      · intro k z ⟨u, hUu, hqu⟩
        refine ⟨iterInt hTilde.toFun hTilde.invFun k u, ?_, ?_⟩
        · dsimp only [sheet]
          rw [← iterInt_add hTilde.left_inv hTilde.right_inv]
          have hz : -k + k = 0 := by omega
          rw [hz, iterInt_zero]
          exact hUu
        · rw [← hqu]
          exact (zQuotProj_eq_iff hTilde.left_inv hTilde.right_inv _ _).mpr ⟨-k, by
            rw [← iterInt_add hTilde.left_inv hTilde.right_inv]
            have hz : -k + k = 0 := by omega
            rw [hz, iterInt_zero]⟩
  let piBar : ZQuot hTilde.toFun hTilde.invFun →
      ZQuot (iterNat h.toFun r) (iterNat h.invFun r) :=
    Quot.lift (fun x => zQuotProj (iterNat h.toFun r) (iterNat h.invFun r) (pi x)) (by
      intro x₁ x₂ hrel
      cases hrel with
      | step k =>
        rw [pi_iterInt_cov h.left_inv hTilde.right_inv r pi hcov k x₂]
        exact Quot.sound (ZOrbitRel.step k (pi x₂)))
  refine ⟨hpd_tilde, hcov_inf, piBar, fun _ => rfl, ?_⟩
  intro W hW
  exact hpi (fun y => W (zQuotProj (iterNat h.toFun r) (iterNat h.invFun r) y)) hW

/-! ## Private Helpers for Pillar 4: Constructive Pigeonhole & Base-p Encoding -/

private def findVal (N : Nat) (f : Nat → Fin (N + 1)) (lo : Nat) : Nat → Option Nat
  | 0 => none
  | len + 1 =>
    if (f lo).val = N then some lo
    else findVal N f (lo + 1) len

private lemma findVal_some {N : Nat} {f : Nat → Fin (N + 1)} :
    ∀ {lo len k : Nat}, findVal N f lo len = some k →
    lo ≤ k ∧ k < lo + len ∧ (f k).val = N := by
  intro lo len
  induction len generalizing lo with
  | zero => intro k h; cases h
  | succ len ih =>
    intro k h
    unfold findVal at h
    split at h
    · rename_i hhit
      cases h
      exact ⟨Nat.le_refl lo, by omega, hhit⟩
    · have ⟨h1, h2, h3⟩ := ih h
      exact ⟨by omega, by omega, h3⟩

private lemma findVal_none {N : Nat} {f : Nat → Fin (N + 1)} {lo len : Nat}
    (h : findVal N f lo len = none) :
    ∀ k : Nat, lo ≤ k → k < lo + len → (f k).val < N := by
  induction len generalizing lo with
  | zero =>
    intro k h1 h2
    omega
  | succ len ih =>
    unfold findVal at h
    split at h
    · cases h
    · rename_i hne
      intro k h1 h2
      if hkeq : k = lo then
        subst hkeq
        have hlt := (f k).isLt
        omega
      else
        exact ih h k (by omega) (by omega)

private lemma pigeonhole_fin_clean : ∀ (N : Nat) (f : Nat → Fin N),
    ∃ i j : Nat, i < j ∧ j ≤ N ∧ f i = f j := by
  intro N
  induction N with
  | zero =>
    intro f
    exact Fin.elim0 (f 0)
  | succ N ih =>
    intro f
    cases h1 : findVal N f 0 (N + 2) with
    | none =>
      have hlt : ∀ k : Nat, k ≤ N → (f k).val < N := fun k hk =>
        findVal_none h1 k (Nat.zero_le k) (by omega)
      let g : Nat → Fin N := fun k =>
        if hk : k ≤ N then ⟨(f k).val, hlt k hk⟩ else ⟨(f 0).val, hlt 0 (Nat.zero_le N)⟩
      obtain ⟨i, j, hij, hjle, heq⟩ := ih g
      refine ⟨i, j, hij, by omega, ?_⟩
      apply Fin.ext
      have hi : i ≤ N := by omega
      have hval := congrArg Fin.val heq
      dsimp only [g] at hval
      rw [dif_pos hi, dif_pos hjle] at hval
      exact hval
    | some k₁ =>
      have ⟨_, hk₁_lt, hk₁_val⟩ := findVal_some h1
      cases h0 : findVal N f 0 k₁ with
      | some k₀ =>
        have ⟨_, hk₀_lt, hk₀_val⟩ := findVal_some h0
        refine ⟨k₀, k₁, by omega, by omega, ?_⟩
        apply Fin.ext
        rw [hk₀_val, hk₁_val]
      | none =>
        cases h2 : findVal N f (k₁ + 1) (N + 1 - k₁) with
        | some k₂ =>
          have ⟨hk₂_lo, hk₂_lt, hk₂_val⟩ := findVal_some h2
          refine ⟨k₁, k₂, by omega, by omega, ?_⟩
          apply Fin.ext
          rw [hk₁_val, hk₂_val]
        | none =>
          have hlt_lo : ∀ m : Nat, m < k₁ → (f m).val < N := fun m hm =>
            findVal_none h0 m (Nat.zero_le m) (by omega)
          have hlt_hi : ∀ m : Nat, k₁ ≤ m → m ≤ N → (f (m + 1)).val < N := fun m hm1 hm2 =>
            findVal_none h2 (m + 1) (by omega) (by omega)
          let idx : Nat → Nat := fun m => if m < k₁ then m else m + 1
          have hlt_idx : ∀ m : Nat, m ≤ N → (f (idx m)).val < N := by
            intro m hm
            dsimp only [idx]
            if hmk : m < k₁ then
              rw [if_pos hmk]
              exact hlt_lo m hmk
            else
              rw [if_neg hmk]
              exact hlt_hi m (by omega) hm
          let g : Nat → Fin N := fun m =>
            if hm : m ≤ N then ⟨(f (idx m)).val, hlt_idx m hm⟩
            else ⟨(f (idx 0)).val, hlt_idx 0 (Nat.zero_le N)⟩
          obtain ⟨i, j, hij, hjle, heq⟩ := ih g
          refine ⟨idx i, idx j, ?_, ?_, ?_⟩
          · dsimp only [idx]
            split <;> split <;> omega
          · dsimp only [idx]
            split <;> omega
          · apply Fin.ext
            have hi : i ≤ N := by omega
            have hval := congrArg Fin.val heq
            dsimp only [g] at hval
            rw [dif_pos hi, dif_pos hjle] at hval
            exact hval

private def encodeVec (p : Nat) (hp : p ≥ 1) :
    ∀ d : Nat, (Fin d → Fin p) → Fin (powNat p d)
  | 0, _ => ⟨0, Nat.zero_lt_one⟩
  | d + 1, v =>
    let rest := encodeVec p hp d (fun i => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    let head := v ⟨0, Nat.zero_lt_succ d⟩
    ⟨head.val + p * rest.val, by
      unfold powNat
      have h1 : head.val + 1 ≤ p := head.isLt
      have h2 : rest.val + 1 ≤ powNat p d := rest.isLt
      have h3 : p * (rest.val + 1) ≤ p * powNat p d := Nat.mul_le_mul_left p h2
      rw [Nat.mul_add, Nat.mul_one] at h3
      omega⟩

private lemma encodeVec_inj (p : Nat) (hp : p ≥ 1) :
    ∀ (d : Nat) (u v : Fin d → Fin p), encodeVec p hp d u = encodeVec p hp d v → u = v := by
  intro d
  induction d with
  | zero =>
    intro u v _
    funext i
    exact Fin.elim0 i
  | succ d ih =>
    intro u v heq
    have hval := congrArg Fin.val heq
    dsimp only [encodeVec] at hval
    have h0lt : (u ⟨0, Nat.zero_lt_succ d⟩).val < p := (u ⟨0, Nat.zero_lt_succ d⟩).isLt
    have h0lt' : (v ⟨0, Nat.zero_lt_succ d⟩).val < p := (v ⟨0, Nat.zero_lt_succ d⟩).isLt
    have hhead : (u ⟨0, Nat.zero_lt_succ d⟩).val = (v ⟨0, Nat.zero_lt_succ d⟩).val := by
      have hm1 : ((u ⟨0, Nat.zero_lt_succ d⟩).val +
          p * (encodeVec p hp d (fun i => u ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)).val) % p =
          (u ⟨0, Nat.zero_lt_succ d⟩).val := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0lt]
      have hm2 : ((v ⟨0, Nat.zero_lt_succ d⟩).val +
          p * (encodeVec p hp d (fun i => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)).val) % p =
          (v ⟨0, Nat.zero_lt_succ d⟩).val := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0lt']
      rw [← hm1, hval, hm2]
    have hrest_val :
        (encodeVec p hp d (fun i => u ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)).val =
        (encodeVec p hp d (fun i => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)).val := by
      have hmul : p * (encodeVec p hp d (fun i => u ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)).val =
          p * (encodeVec p hp d (fun i => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)).val := by
        omega
      exact Nat.eq_of_mul_eq_mul_left hp hmul
    have htail : (fun i : Fin d => u ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) =
        (fun i : Fin d => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) :=
      ih _ _ (Fin.ext hrest_val)
    funext i
    cases i with
    | mk idx hidx =>
      cases idx with
      | zero => exact Fin.ext hhead
      | succ m =>
        exact congrFun htail ⟨m, Nat.lt_of_succ_lt_succ hidx⟩

private lemma prove_pillar4 : Pillar4FiniteOrderPeriod := by
  intro p d hp T Tinv hleft _hright alpha
  let f : Nat → Fin (powNat p d) := fun k => encodeVec p hp d (iterNat T k alpha)
  obtain ⟨i, j, hij, hjle, heq⟩ := pigeonhole_fin_clean (powNat p d) f
  have hiter : iterNat T i alpha = iterNat T j alpha :=
    encodeVec_inj p hp d _ _ heq
  have hj_split : j = i + (j - i) := by omega
  rw [hj_split, iterNat_add] at hiter
  have hcancel := congrArg (iterNat Tinv i) hiter
  rw [iterNat_left_inv hleft i alpha, iterNat_left_inv hleft i (iterNat T (j - i) alpha)] at hcancel
  refine ⟨j - i, by omega, by omega, hcancel.symm⟩

/-! ## Main Theorem Assembly -/

theorem OMA.solution : type_of% @OMA.S_mo_31748.main :=
  ⟨prove_pillar1, prove_pillar2, prove_pillar3, prove_pillar4⟩
