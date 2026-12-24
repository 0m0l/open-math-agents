import OMAStatements.S_mo_356334
import Mathlib

namespace OMA.MO356334

open OMA.S_mo_356334

open OMA.S_mo_356334

abbrev gg (G : Grp) : Group G.Carrier where
  mul := G.mul
  mul_assoc := G.mul_assoc
  one := G.one
  one_mul := G.one_mul
  mul_one := G.mul_one
  inv := G.inv
  inv_mul_cancel := G.inv_mul

abbrev ag (M : AbGrp) : AddCommGroup M.Carrier where
  add := M.add
  add_assoc := M.add_assoc
  zero := M.zero
  zero_add := M.zero_add
  add_zero := fun a => (M.add_comm a M.zero).trans (M.zero_add a)
  nsmul := abNsmul M
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  neg := M.neg
  zsmul := abZsmul M
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  neg_add_cancel := M.neg_add
  add_comm := M.add_comm

theorem g_ker (A B : Type) [Group A] [Group B] (f : A → B) (hf : ∀ a b, f (a * b) = f a * f b)
    (g g' : A) (h : f g = f g') : f (g⁻¹ * g') = 1 ∧ g * (g⁻¹ * g') = g' := by
  refine ⟨?_, mul_inv_cancel_left g g'⟩
  have h2 : f g⁻¹ = (f g)⁻¹ := (MonoidHom.mk' f hf).map_inv g
  rw [hf, h2, h]
  exact inv_mul_cancel _

theorem g_self_add (A : Type) [AddCommGroup A] (a : A) (h : a = a + a) : a = 0 := by
  have h2 : a + a = a + 0 := by
    rw [add_zero]
    exact h.symm
  exact add_left_cancel h2

theorem g_sah (A : Type) [AddCommGroup A] (cz cg gcz : A) (lam : ℤ)
    (h : cz + lam • cg = cg + gcz) : (lam - 1) • cg = gcz + -cz := by
  have h2 : lam • cg = cg + gcz - cz := by
    rw [← h]
    abel
  rw [sub_smul, one_smul, h2]
  abel

theorem g_hom_zero (A B : Type) [AddCommGroup A] [AddCommGroup B] (p : A → B)
    (hp : ∀ x y, p (x + y) = p x + p y) : p 0 = 0 :=
  (AddMonoidHom.mk' p hp).map_zero

theorem g_hom_sub (A B : Type) [AddCommGroup A] [AddCommGroup B] (p : A → B)
    (hp : ∀ x y, p (x + y) = p x + p y) (a b s m : A) (h : a + -b = s + -m) :
    p a + -p b = p s + -p m := by
  have hneg : ∀ x, p (-x) = -p x := fun x => (AddMonoidHom.mk' p hp).map_neg x
  have h1 := congrArg p h
  rw [hp, hp, hneg, hneg] at h1
  exact h1

theorem ga2 (A : Type) [AddCommGroup A] (a b : A) : -(a + -b) = b + -a := by abel

theorem ga3 (A : Type) [AddCommGroup A] (a b c : A) : (a + -b) + (b + -c) = a + -c := by abel

theorem ga4 (A : Type) [AddCommGroup A] (a a' b b' : A) :
    (a + -a') + (b + -b') = (a + b) + -(a' + b') := by abel

theorem ga5 (A : Type) [AddCommGroup A] (k : ℕ) (a a' : A) :
    k • (a + -a') = k • a + -(k • a') := by
  rw [smul_add, smul_neg]

theorem ga6 (A : Type) [AddCommGroup A] (a : A) : a + -0 = a := by
  rw [neg_zero, add_zero]

theorem ga7 (A : Type) [AddCommGroup A] (a : A) : a + 0 = a := add_zero a

theorem ga8 (A : Type) [AddCommGroup A] (a : A) : (0 : A) = a + -a := by abel

def gcob {Γ A : Type} [AddCommGroup A] (act : Γ → A → A) (c : Γ → A) : Prop :=
  ∃ m : A, ∀ g, c g = act g m + -m

theorem g_act_zero {Γ A : Type} [AddCommGroup A] (act : Γ → A → A)
    (hact : ∀ g x y, act g (x + y) = act g x + act g y) (g : Γ) : act g 0 = 0 := by
  have h := hact g 0 0
  rw [add_zero] at h
  exact g_self_add A _ h

theorem g_act_neg {Γ A : Type} [AddCommGroup A] (act : Γ → A → A)
    (hact : ∀ g x y, act g (x + y) = act g x + act g y) (g : Γ) (x : A) :
    act g (-x) = -act g x := by
  have h := hact g (-x) x
  rw [neg_add_cancel, g_act_zero act hact] at h
  exact eq_neg_of_add_eq_zero_left h.symm

theorem g_act_nsmul {Γ A : Type} [AddCommGroup A] (act : Γ → A → A)
    (hact : ∀ g x y, act g (x + y) = act g x + act g y) (g : Γ) (k : ℕ) (x : A) :
    act g (k • x) = k • act g x := by
  induction k with
  | zero =>
    rw [zero_nsmul, zero_nsmul]
    exact g_act_zero act hact g
  | succ k ih => rw [succ_nsmul, succ_nsmul, hact, ih]

theorem gcob_zero {Γ A : Type} [AddCommGroup A] (act : Γ → A → A)
    (hact : ∀ g x y, act g (x + y) = act g x + act g y) : gcob act (fun _ => (0 : A)) :=
  ⟨0, fun g => by rw [g_act_zero act hact, neg_zero, add_zero]⟩

theorem gcob_add {Γ A : Type} [AddCommGroup A] (act : Γ → A → A)
    (hact : ∀ g x y, act g (x + y) = act g x + act g y) (c c' : Γ → A)
    (h : gcob act c) (h' : gcob act c') : gcob act (fun g => c g + c' g) := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨m', hm'⟩ := h'
  refine ⟨m + m', fun g => ?_⟩
  show c g + c' g = act g (m + m') + -(m + m')
  rw [hm g, hm' g, hact]
  abel

theorem gcob_neg {Γ A : Type} [AddCommGroup A] (act : Γ → A → A)
    (hact : ∀ g x y, act g (x + y) = act g x + act g y) (c : Γ → A)
    (h : gcob act c) : gcob act (fun g => -c g) := by
  obtain ⟨m, hm⟩ := h
  refine ⟨-m, fun g => ?_⟩
  show -c g = act g (-m) + - -m
  rw [hm g, g_act_neg act hact]
  abel

theorem gcob_nsmul {Γ A : Type} [AddCommGroup A] (act : Γ → A → A)
    (hact : ∀ g x y, act g (x + y) = act g x + act g y) (k : ℕ) (c : Γ → A)
    (h : gcob act c) : gcob act (fun g => k • c g) := by
  obtain ⟨m, hm⟩ := h
  refine ⟨k • m, fun g => ?_⟩
  show k • c g = act g (k • m) + -(k • m)
  rw [hm g, g_act_nsmul act hact, smul_add, smul_neg]

theorem gcob_congr {Γ A : Type} [AddCommGroup A] (act : Γ → A → A) (c c' : Γ → A)
    (h : ∀ g, c g = c' g) (hc : gcob act c) : gcob act c' := by
  obtain ⟨m, hm⟩ := hc
  exact ⟨m, fun g => (h g).symm.trans (hm g)⟩

theorem act_zero {G : Grp} (M : GMod G) (g : G.Carrier) : M.act g M.ab.zero = M.ab.zero :=
  @g_act_zero G.Carrier M.ab.Carrier (ag M.ab) M.act M.act_add g

theorem cocycle_one {G : Grp} (M : GMod G) (c : G.Carrier → M.ab.Carrier) (hc : IsCocycle M c) :
    c G.one = M.ab.zero := by
  have h := hc G.one G.one
  rw [G.one_mul, M.act_one] at h
  exact @g_self_add M.ab.Carrier (ag M.ab) _ h

theorem cob_zero {G : Grp} (M : GMod G) : IsCoboundary M (fun _ => M.ab.zero) :=
  @gcob_zero G.Carrier M.ab.Carrier (ag M.ab) M.act M.act_add

theorem cob_add {G : Grp} (M : GMod G) (c c' : G.Carrier → M.ab.Carrier)
    (h : IsCoboundary M c) (h' : IsCoboundary M c') : IsCoboundary M (mapAdd M c c') :=
  @gcob_add G.Carrier M.ab.Carrier (ag M.ab) M.act M.act_add c c' h h'

theorem cob_neg {G : Grp} (M : GMod G) (c : G.Carrier → M.ab.Carrier)
    (h : IsCoboundary M c) : IsCoboundary M (mapNeg M c) :=
  @gcob_neg G.Carrier M.ab.Carrier (ag M.ab) M.act M.act_add c h

theorem cob_nsmul {G : Grp} (M : GMod G) (k : Nat) (c : G.Carrier → M.ab.Carrier)
    (h : IsCoboundary M c) : IsCoboundary M (mapNsmul M k c) :=
  @gcob_nsmul G.Carrier M.ab.Carrier (ag M.ab) M.act M.act_add k c h

theorem cob_congr {G : Grp} (M : GMod G) (c c' : G.Carrier → M.ab.Carrier)
    (h : ∀ g, c g = c' g) (hc : IsCoboundary M c) : IsCoboundary M c' :=
  @gcob_congr G.Carrier M.ab.Carrier (ag M.ab) M.act c c' h hc

theorem coh_refl {G : Grp} (M : GMod G) (a : G.Carrier → M.ab.Carrier) : CohomEq M a a :=
  cob_congr M (fun _ => M.ab.zero) (mapAdd M a (mapNeg M a))
    (fun g => @ga8 M.ab.Carrier (ag M.ab) (a g)) (cob_zero M)

theorem coh_symm {G : Grp} (M : GMod G) (a b : G.Carrier → M.ab.Carrier)
    (h : CohomEq M a b) : CohomEq M b a :=
  cob_congr M (mapNeg M (mapAdd M a (mapNeg M b))) (mapAdd M b (mapNeg M a))
    (fun g => @ga2 M.ab.Carrier (ag M.ab) (a g) (b g)) (cob_neg M _ h)

theorem coh_trans {G : Grp} (M : GMod G) (a b c : G.Carrier → M.ab.Carrier)
    (h1 : CohomEq M a b) (h2 : CohomEq M b c) : CohomEq M a c :=
  cob_congr M (mapAdd M (mapAdd M a (mapNeg M b)) (mapAdd M b (mapNeg M c)))
    (mapAdd M a (mapNeg M c))
    (fun g => @ga3 M.ab.Carrier (ag M.ab) (a g) (b g) (c g)) (cob_add M _ _ h1 h2)

theorem coh_add {G : Grp} (M : GMod G) (a a' b b' : G.Carrier → M.ab.Carrier)
    (h1 : CohomEq M a a') (h2 : CohomEq M b b') :
    CohomEq M (mapAdd M a b) (mapAdd M a' b') :=
  cob_congr M (mapAdd M (mapAdd M a (mapNeg M a')) (mapAdd M b (mapNeg M b')))
    (mapAdd M (mapAdd M a b) (mapNeg M (mapAdd M a' b')))
    (fun g => @ga4 M.ab.Carrier (ag M.ab) (a g) (a' g) (b g) (b' g)) (cob_add M _ _ h1 h2)

theorem coh_nsmul {G : Grp} (M : GMod G) (k : Nat) (a a' : G.Carrier → M.ab.Carrier)
    (h : CohomEq M a a') : CohomEq M (mapNsmul M k a) (mapNsmul M k a') :=
  cob_congr M (mapNsmul M k (mapAdd M a (mapNeg M a')))
    (mapAdd M (mapNsmul M k a) (mapNeg M (mapNsmul M k a')))
    (fun g => @ga5 M.ab.Carrier (ag M.ab) k (a g) (a' g)) (cob_nsmul M k _ h)

theorem coh_zero_of_cob {G : Grp} (M : GMod G) (c : G.Carrier → M.ab.Carrier)
    (h : IsCoboundary M c) : CohomEq M c (fun _ => M.ab.zero) :=
  cob_congr M c (mapAdd M c (mapNeg M (fun _ => M.ab.zero)))
    (fun g => (@ga6 M.ab.Carrier (ag M.ab) (c g)).symm) h

theorem cob_of_coh_zero {G : Grp} (M : GMod G) (c : G.Carrier → M.ab.Carrier)
    (h : CohomEq M c (fun _ => M.ab.zero)) : IsCoboundary M c :=
  cob_congr M (mapAdd M c (mapNeg M (fun _ => M.ab.zero))) c
    (fun g => @ga6 M.ab.Carrier (ag M.ab) (c g)) h

theorem part1a (G Q : Grp) (π : GrpQuot G Q) (MQ : GMod Q) (c₁ c₂ : Q.Carrier → MQ.ab.Carrier)
    (h : CohomEq (inflateMod π MQ) (inflateCocycle π MQ c₁) (inflateCocycle π MQ c₂)) :
    CohomEq MQ c₁ c₂ := by
  obtain ⟨m, hm⟩ := h
  refine ⟨m, fun q => ?_⟩
  obtain ⟨g, hg⟩ := π.surj q
  rw [← hg]
  exact hm g

theorem infres (G Q : Grp) (π : GrpQuot G Q) (MQ : GMod Q) (c : G.Carrier → MQ.ab.Carrier)
    (hc : IsCocycle (inflateMod π MQ) c) :
    VanishesOnKer π MQ c ↔ ∃ cQ, IsCocycle MQ cQ ∧ c = inflateCocycle π MQ cQ := by
  constructor
  · intro hv
    have hfac : ∀ g g', π.toFun g = π.toFun g' → c g = c g' := by
      intro g g' h
      obtain ⟨h1, h2⟩ := @g_ker G.Carrier Q.Carrier (gg G) (gg Q) π.toFun π.map_mul g g' h
      have h2' : G.mul g (G.mul (G.inv g) g') = g' := h2
      have h1' : π.toFun (G.mul (G.inv g) g') = Q.one := h1
      have h3 : c (G.mul g (G.mul (G.inv g) g')) =
          MQ.ab.add (c g) (MQ.act (π.toFun g) (c (G.mul (G.inv g) g'))) :=
        hc g (G.mul (G.inv g) g')
      rw [h2', hv _ h1', act_zero MQ] at h3
      rw [h3]
      exact ((MQ.ab.add_comm (c g) MQ.ab.zero).trans (MQ.ab.zero_add (c g))).symm
    choose s hs using π.surj
    refine ⟨fun q => c (s q), ?_, ?_⟩
    · intro q₁ q₂
      have e : c (s (Q.mul q₁ q₂)) = c (G.mul (s q₁) (s q₂)) :=
        hfac _ _ (by rw [hs, π.map_mul, hs, hs])
      have e2 : c (G.mul (s q₁) (s q₂)) =
          MQ.ab.add (c (s q₁)) (MQ.act (π.toFun (s q₁)) (c (s q₂))) := hc (s q₁) (s q₂)
      rw [hs q₁] at e2
      exact e.trans e2
    · funext g
      exact hfac g (s (π.toFun g)) (hs (π.toFun g)).symm
  · intro h
    obtain ⟨cQ, hcQ, hceq⟩ := h
    intro k hk
    rw [hceq]
    show cQ (π.toFun k) = MQ.ab.zero
    rw [hk]
    exact cocycle_one MQ cQ hcQ

theorem part2 (G : Grp) (M : GMod G) (z : G.Carrier) (lam : Int)
    (hz : ∀ g, G.mul z g = G.mul g z) (hact : ∀ x, M.act z x = abZsmul M.ab lam x)
    (c : G.Carrier → M.ab.Carrier) (hc : IsCocycle M c) :
    IsCoboundary M (mapZsmul M (lam - 1) c) := by
  refine ⟨c z, fun g => ?_⟩
  have h1 := hc z g
  have h2 := hc g z
  rw [hz g] at h1
  have h3 : M.ab.add (c z) (M.act z (c g)) = M.ab.add (c g) (M.act g (c z)) := h1.symm.trans h2
  rw [hact] at h3
  exact @g_sah M.ab.Carrier (ag M.ab) (c z) (c g) (M.act g (c z)) lam h3

abbrev TT (r : Nat) (ds : List Nat) : Type :=
  (Fin r → ℤ) × ((j : Fin ds.length) → ZMod (ds.get j))

def phi {r : Nat} {ds : List Nat} (x : FGAb r ds) : TT r ds :=
  (x.1, fun j => ((x.2 j).val : ZMod (ds.get j)))

theorem phi_inj {r : Nat} {ds : List Nat} (x y : FGAb r ds) (h : phi x = phi y) : x = y := by
  have h1 : x.1 = y.1 := congrArg (fun t : TT r ds => t.1) h
  have h2 : (fun j => ((x.2 j).val : ZMod (ds.get j))) =
      (fun j => ((y.2 j).val : ZMod (ds.get j))) := congrArg (fun t : TT r ds => t.2) h
  refine Prod.ext h1 (funext fun j => Fin.ext ?_)
  have h3 : ((x.2 j).val : ZMod (ds.get j)) = ((y.2 j).val : ZMod (ds.get j)) := congrFun h2 j
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (x.2 j).isLt,
    Nat.mod_eq_of_lt (y.2 j).isLt] at h3
  exact h3

theorem phi_add {r : Nat} {ds : List Nat} (hpos : ∀ j : Fin ds.length, 0 < ds.get j) (x y : FGAb r ds) : phi (fgAdd hpos x y) = phi x + phi y := by
  refine Prod.ext rfl (funext fun j => ?_)
  show ((((x.2 j).val + (y.2 j).val) % ds.get j : ℕ) : ZMod (ds.get j)) =
    ((x.2 j).val : ZMod (ds.get j)) + ((y.2 j).val : ZMod (ds.get j))
  rw [ZMod.natCast_mod, Nat.cast_add]

theorem phi_neg {r : Nat} {ds : List Nat} (hpos : ∀ j : Fin ds.length, 0 < ds.get j) (x : FGAb r ds) : phi (fgNeg hpos x) = -phi x := by
  refine Prod.ext rfl (funext fun j => ?_)
  show (((ds.get j - (x.2 j).val) % ds.get j : ℕ) : ZMod (ds.get j)) =
    -((x.2 j).val : ZMod (ds.get j))
  rw [ZMod.natCast_mod, Nat.cast_sub (le_of_lt (x.2 j).isLt), ZMod.natCast_self, zero_sub]

theorem phi_nsmul {r : Nat} {ds : List Nat} (hpos : ∀ j : Fin ds.length, 0 < ds.get j) (k : Nat) (x : FGAb r ds) : phi (fgNsmul hpos k x) = k • phi x := by
  refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
  · show (k : ℤ) * x.1 i = k • x.1 i
    rw [nsmul_eq_mul]
  · show (((k * (x.2 j).val) % ds.get j : ℕ) : ZMod (ds.get j)) =
      k • ((x.2 j).val : ZMod (ds.get j))
    rw [ZMod.natCast_mod, Nat.cast_mul, nsmul_eq_mul]

theorem phi_zero {r : Nat} {ds : List Nat} (hpos : ∀ j : Fin ds.length, 0 < ds.get j) : phi (fgZero hpos : FGAb r ds) = 0 := by
  refine Prod.ext rfl (funext fun j => ?_)
  show ((0 : ℕ) : ZMod (ds.get j)) = 0
  exact Nat.cast_zero

theorem phi_surj {r : Nat} {ds : List Nat} (hpos : ∀ j : Fin ds.length, 0 < ds.get j) (t : TT r ds) : ∃ w : FGAb r ds, phi w = t := by
  refine ⟨(t.1, fun j => ⟨@ZMod.val (ds.get j) (t.2 j),
    @ZMod.val_lt (ds.get j) ⟨(hpos j).ne'⟩ (t.2 j)⟩), Prod.ext rfl (funext fun j => ?_)⟩
  exact @ZMod.natCast_zmod_val (ds.get j) ⟨(hpos j).ne'⟩ (t.2 j)

theorem ms_iff {r : Nat} {ds : List Nat} (hpos : ∀ j : Fin ds.length, 0 < ds.get j) (L : Nat) (x : FGAb r ds) :
    fgMulSub hpos L x ↔ ∃ Y : TT r ds, phi x = L • Y := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := h
    exact ⟨phi y, by rw [hy, phi_nsmul]⟩
  · intro h
    obtain ⟨Y, hY⟩ := h
    obtain ⟨w, hw⟩ := phi_surj hpos Y
    exact ⟨w, phi_inj _ _ (by rw [phi_nsmul, hw, hY])⟩

theorem fg_nsmul_zero {r : Nat} {ds : List Nat} (hpos : ∀ j : Fin ds.length, 0 < ds.get j) (x : FGAb r ds) : fgNsmul hpos 0 x = fgZero hpos :=
  phi_inj _ _ (by rw [phi_nsmul, phi_zero, zero_nsmul])

theorem fg_nsmul_succ {r : Nat} {ds : List Nat} (hpos : ∀ j : Fin ds.length, 0 < ds.get j) (k : Nat) (x : FGAb r ds) :
    fgNsmul hpos (k + 1) x = fgAdd hpos (fgNsmul hpos k x) x :=
  phi_inj _ _ (by rw [phi_nsmul, phi_add, phi_nsmul, succ_nsmul])

theorem ms_one {r : Nat} {ds : List Nat} (hpos : ∀ j : Fin ds.length, 0 < ds.get j) (x : FGAb r ds) : fgMulSub hpos 1 x :=
  ⟨x, phi_inj _ _ (by rw [phi_nsmul, one_nsmul])⟩

theorem ms_self_sub {r : Nat} {ds : List Nat} (hpos : ∀ j : Fin ds.length, 0 < ds.get j) (L : Nat) (x : FGAb r ds) :
    fgMulSub hpos L (fgAdd hpos x (fgNeg hpos x)) :=
  (ms_iff hpos L _).mpr ⟨0, by rw [phi_add, phi_neg, add_neg_cancel, smul_zero]⟩

theorem ms_mono {r : Nat} {ds : List Nat} (hpos : ∀ j : Fin ds.length, 0 < ds.get j) (L L' : Nat) (x : FGAb r ds) (h : fgMulSub hpos (L * L') x) :
    fgMulSub hpos L x := by
  rw [ms_iff] at h ⊢
  obtain ⟨Y, hY⟩ := h
  exact ⟨L' • Y, by rw [hY, mul_smul]⟩

theorem ms_tri {r : Nat} {ds : List Nat} (hpos : ∀ j : Fin ds.length, 0 < ds.get j) (L : Nat) (a b c : FGAb r ds)
    (h1 : fgMulSub hpos L (fgAdd hpos c (fgNeg hpos b)))
    (h2 : fgMulSub hpos L (fgAdd hpos b (fgNeg hpos a))) :
    fgMulSub hpos L (fgAdd hpos c (fgNeg hpos a)) := by
  rw [ms_iff, phi_add, phi_neg] at h1 h2 ⊢
  obtain ⟨Y, hY⟩ := h1
  obtain ⟨Z, hZ⟩ := h2
  refine ⟨Y + Z, ?_⟩
  rw [smul_add, ← hY, ← hZ]
  abel

theorem ms_final {r : Nat} {ds : List Nat} (hpos : ∀ j : Fin ds.length, 0 < ds.get j) (L : Nat) (x y : FGAb r ds) (h1 : fgMulSub hpos L y)
    (h2 : fgMulSub hpos L (fgAdd hpos y (fgNeg hpos x))) :
    fgMulSub hpos L (fgAdd hpos x (fgNeg hpos (fgZero hpos))) := by
  rw [ms_iff] at h1
  rw [ms_iff, phi_add, phi_neg] at h2
  rw [ms_iff, phi_add, phi_neg, phi_zero]
  obtain ⟨Y, hY⟩ := h1
  obtain ⟨Z, hZ⟩ := h2
  refine ⟨Y - Z, ?_⟩
  rw [smul_sub, ← hY, ← hZ]
  abel

theorem ms_drop_zero {r : Nat} {ds : List Nat} (hpos : ∀ j : Fin ds.length, 0 < ds.get j) (L : Nat) (x : FGAb r ds)
    (h : fgMulSub hpos L (fgAdd hpos x (fgNeg hpos (fgZero hpos)))) : fgMulSub hpos L x := by
  rw [ms_iff, phi_add, phi_neg, phi_zero, neg_zero, add_zero] at h
  exact (ms_iff hpos L x).mpr h

theorem ms_coprime {r : Nat} {ds : List Nat} (hpos : ∀ j : Fin ds.length, 0 < ds.get j) (a b : Nat) (hab : Nat.Coprime a b) (x : FGAb r ds)
    (h1 : fgMulSub hpos a x) (h2 : fgMulSub hpos b x) : fgMulSub hpos (a * b) x := by
  rw [ms_iff] at h1 h2 ⊢
  obtain ⟨Y, hY⟩ := h1
  obtain ⟨Z, hZ⟩ := h2
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hab
  refine ⟨u • Z + v • Y, ?_⟩
  have e1 : phi x = (u * (a : ℤ)) • phi x + (v * (b : ℤ)) • phi x := by
    rw [← add_smul, huv, one_smul]
  have e2 : (u * (a : ℤ)) • phi x + (v * (b : ℤ)) • phi x =
      (u * (a : ℤ)) • (b • Z) + (v * (b : ℤ)) • (a • Y) := by
    rw [← hZ, ← hY]
  rw [e1, e2]
  module

theorem nsmul_mem {r : Nat} {ds : List Nat} (hpos : ∀ j : Fin ds.length, 0 < ds.get j) (C : FGSubgroup r hpos) (x : FGAb r ds) (hx : C.mem x) :
    ∀ k : Nat, C.mem (fgNsmul hpos k x)
  | 0 => by
    rw [fg_nsmul_zero]
    exact C.zero_mem
  | k + 1 => by
    rw [fg_nsmul_succ]
    exact C.add_mem (nsmul_mem hpos C x hx k) hx

theorem TS {r : Nat} {ds : List Nat} (hpos : ∀ j : Fin ds.length, 0 < ds.get j) (ell : Nat) (Ctors : FGSubgroup r hpos)
    (hsep : ∀ x, IsEllTors hpos ell x → Ctors.mem x → x = fgZero hpos)
    (a d k : Nat) (ha : a ∣ ell ^ k) (hd : Nat.gcd d ell = 1)
    (hC : ∀ z, fgMulSub hpos (a * d) z → Ctors.mem z) (x : FGAb r ds) (hx : Ctors.mem x)
    (e j : Nat) (h : fgMulSub hpos (ell ^ (e + k + j)) (fgNsmul hpos (ell ^ e) x)) :
    fgMulSub hpos (ell ^ j) x := by
  obtain ⟨y, hy⟩ := h
  obtain ⟨a', ha'⟩ := ha
  have hX : (ell ^ e) • phi x = (ell ^ (e + k + j)) • phi y := by
    have h0 := congrArg phi hy
    rw [phi_nsmul, phi_nsmul] at h0
    exact h0
  obtain ⟨t, ht⟩ : ∃ t : FGAb r ds,
      t = fgAdd hpos x (fgNeg hpos (fgNsmul hpos (ell ^ (k + j)) y)) := ⟨_, rfl⟩
  have pt : phi t = phi x - (ell ^ (k + j)) • phi y := by
    rw [ht, phi_add, phi_neg, phi_nsmul, sub_eq_add_neg]
  have h1 : (ell ^ e) • phi t = 0 := by
    rw [pt, smul_sub, hX, smul_smul, ← pow_add, add_assoc, sub_self]
  have hmem : Ctors.mem (fgNsmul hpos d t) := by
    have e1 : fgNsmul hpos d t = fgAdd hpos (fgNsmul hpos d x)
        (fgNeg hpos (fgNsmul hpos (a * d) (fgNsmul hpos (a' * ell ^ j) y))) := by
      apply phi_inj
      have e0 : d * ell ^ (k + j) = a * d * (a' * ell ^ j) := by
        rw [pow_add, ha']
        ring
      rw [phi_nsmul, pt, phi_add, phi_neg, phi_nsmul, phi_nsmul, phi_nsmul, smul_sub,
        smul_smul, smul_smul, sub_eq_add_neg, e0]
    rw [e1]
    exact Ctors.add_mem (nsmul_mem hpos Ctors x hx d) (Ctors.neg_mem (hC _ ⟨_, rfl⟩))
  have htors : IsEllTors hpos ell (fgNsmul hpos d t) :=
    ⟨e, phi_inj _ _ (by rw [phi_nsmul, phi_nsmul, phi_zero, smul_comm, h1, smul_zero])⟩
  have h2 : d • phi t = 0 := by
    have h0 := congrArg phi (hsep _ htors hmem)
    rw [phi_nsmul, phi_zero] at h0
    exact h0
  have hcop : IsCoprime (d : ℤ) ((ell ^ e : ℕ) : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr (Nat.Coprime.pow_right e hd)
  obtain ⟨u, v, huv⟩ := hcop
  have h3 : phi t = 0 := by
    have e3 : phi t = (u * (d : ℤ)) • phi t + (v * ((ell ^ e : ℕ) : ℤ)) • phi t := by
      rw [← add_smul, huv, one_smul]
    rw [e3, mul_smul, mul_smul, natCast_zsmul, natCast_zsmul, h2, h1, smul_zero, smul_zero,
      add_zero]
  rw [ms_iff]
  refine ⟨(ell ^ k) • phi y, ?_⟩
  rw [pt] at h3
  rw [sub_eq_zero.mp h3, smul_smul, pow_add, mul_comm]

theorem kummer_nsmul {r : Nat} {ds : List Nat} (hpos : ∀ j : Fin ds.length, 0 < ds.get j) {ell : Nat} {Gk Gl : Grp} {π : GrpQuot Gk Gl} (K : KummerSystem r hpos ell Gk Gl π) (N : Nat) (x : FGAb r ds) :
    ∀ k : Nat, CohomEq (inflateMod π (K.torsMod N)) (K.kummer N (fgNsmul hpos k x))
      (mapNsmul (inflateMod π (K.torsMod N)) k (K.kummer N x))
  | 0 => by
    rw [fg_nsmul_zero]
    exact K.kummer_zero N
  | k + 1 => by
    rw [fg_nsmul_succ]
    exact coh_trans _ _ _ _ (K.kummer_add N (fgNsmul hpos k x) x)
      (coh_add _ _ _ _ _ (kummer_nsmul hpos K N x k) (coh_refl (inflateMod π (K.torsMod N)) (K.kummer N x)))

theorem ker_of_cob {r : Nat} {ds : List Nat} (hpos : ∀ j : Fin ds.length, 0 < ds.get j) {ell : Nat} {Gk Gl : Grp} {π : GrpQuot Gk Gl} (K : KummerSystem r hpos ell Gk Gl π) (N L : Nat) (x : FGAb r ds)
    (h : IsCoboundary (inflateMod π (K.torsMod N)) (mapNsmul (inflateMod π (K.torsMod N)) L (K.kummer N x))) :
    fgMulSub hpos (ell ^ N) (fgNsmul hpos L x) :=
  (K.kummer_ker N (fgNsmul hpos L x)).mp
    (coh_trans _ _ _ _ (kummer_nsmul hpos K N x L) (coh_zero_of_cob _ _ h))

theorem cong_cocycle {r : Nat} {ds : List Nat} (hpos : ∀ j : Fin ds.length, 0 < ds.get j) {ell : Nat} {Gk Gl : Grp} {π : GrpQuot Gk Gl} (K : KummerSystem r hpos ell Gk Gl π) (N : Nat) (x : FGAb r ds) (h : InCongLevel K N x) :
    ∃ f : Gl.Carrier → (K.torsMod N).ab.Carrier, IsCocycle (K.torsMod N) f ∧
      CohomEq (inflateMod π (K.torsMod N)) (K.kummer N x) (inflateCocycle π (K.torsMod N) f) := by
  obtain ⟨c, hc, hv, hcoh⟩ := h
  obtain ⟨f, hf, hcf⟩ := (infres Gk Gl π (K.torsMod N) c hc).mp hv
  rw [hcf] at hcoh
  exact ⟨f, hf, hcoh⟩

theorem cong_kill {r : Nat} {ds : List Nat} (hpos : ∀ j : Fin ds.length, 0 < ds.get j) {ell : Nat} {Gk Gl : Grp} {π : GrpQuot Gk Gl} (K : KummerSystem r hpos ell Gk Gl π) (N L : Nat) (x : FGAb r ds)
    (f : Gl.Carrier → (K.torsMod N).ab.Carrier)
    (hcoh : CohomEq (inflateMod π (K.torsMod N)) (K.kummer N x) (inflateCocycle π (K.torsMod N) f))
    (hkill : IsCoboundary (K.torsMod N) (mapNsmul (K.torsMod N) L f)) :
    fgMulSub hpos (ell ^ N) (fgNsmul hpos L x) := by
  apply ker_of_cob hpos K N L x
  have h1 : IsCoboundary (inflateMod π (K.torsMod N))
      (mapNsmul (inflateMod π (K.torsMod N)) L (inflateCocycle π (K.torsMod N) f)) := by
    obtain ⟨μ, hμ⟩ := hkill
    exact ⟨μ, fun g => hμ (π.toFun g)⟩
  exact cob_of_coh_zero _ _
    (coh_trans _ _ _ _ (coh_nsmul _ L _ _ hcoh) (coh_zero_of_cob _ _ h1))

theorem part3 (r : Nat) (ds : List Nat) (hpos : ∀ j : Fin ds.length, 0 < ds.get j)
    (ell : Nat) (hell : 2 ≤ ell) (Gk Gl : Grp) (π : GrpQuot Gk Gl)
    (K : KummerSystem r hpos ell Gk Gl π)
    (h : ∀ seq, IsEllAdicElem hpos ell seq →
      ∃ e : Nat, ∀ N, IsCoboundary (inflateMod π (K.torsMod N))
        (mapNsmul (inflateMod π (K.torsMod N)) (ell ^ e) (K.kummer N (seq N)))) : r = 0 := by
  by_contra hr
  have hr' : 0 < r := Nat.pos_of_ne_zero hr
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : FGAb r ds, x₀.1 ⟨0, hr'⟩ = 1 :=
    ⟨(fun _ => 1, fun j => ⟨0, hpos j⟩), rfl⟩
  have hseq : IsEllAdicElem hpos ell (fun _ => x₀) := fun N => ms_self_sub hpos (ell ^ N) x₀
  obtain ⟨e, he⟩ := h (fun _ => x₀) hseq
  obtain ⟨y, hy⟩ := ker_of_cob hpos K (e + 1) (ell ^ e) x₀ (he (e + 1))
  have h2 : ((ell ^ e : ℕ) : ℤ) * x₀.1 ⟨0, hr'⟩ = ((ell ^ (e + 1) : ℕ) : ℤ) * y.1 ⟨0, hr'⟩ :=
    congrFun (congrArg Prod.fst hy) ⟨0, hr'⟩
  rw [hx₀, pow_succ] at h2
  push_cast at h2
  have hne : ((ell : ℤ) ^ e) ≠ 0 := pow_ne_zero _ (by omega)
  have h3 : (ell : ℤ) * y.1 ⟨0, hr'⟩ = 1 := by
    apply mul_left_cancel₀ hne
    linear_combination -h2
  have hd : (ell : ℤ) ∣ 1 := ⟨y.1 ⟨0, hr'⟩, h3.symm⟩
  have h4 := Int.le_of_dvd one_pos hd
  omega

theorem part4c (r : Nat) (ds : List Nat) (hpos : ∀ j : Fin ds.length, 0 < ds.get j)
    (ell : Nat) (Gk Gl : Grp) (π : GrpQuot Gk Gl) (K : KummerSystem r hpos ell Gk Gl π)
    (Ctors : FGSubgroup r hpos)
    (hsep : ∀ x, IsEllTors hpos ell x → Ctors.mem x → x = fgZero hpos)
    (c b d : Nat) (hd : Nat.gcd d ell = 1)
    (hC : ∀ x, fgMulSub hpos (ell ^ b * d) x → Ctors.mem x)
    (hkill : ∀ N f, IsCocycle (K.torsMod N) f →
      IsCoboundary (K.torsMod N) (mapNsmul (K.torsMod N) (ell ^ c) f))
    (m : Nat) (x : FGAb r ds) (hin : InCongLevel K (m + b + c) x) (hx : Ctors.mem x) :
    fgMulSub hpos (ell ^ m) x := by
  obtain ⟨f, hf, hcoh⟩ := cong_cocycle hpos K _ x hin
  have h1 := cong_kill hpos K (m + b + c) (ell ^ c) x f hcoh (hkill _ f hf)
  have e : m + b + c = c + b + m := by omega
  rw [e] at h1
  exact TS hpos ell Ctors hsep (ell ^ b) d b (dvd_refl _) hd hC x hx c m h1

theorem isPrime_of_prime (p : Nat) (hp : Nat.Prime p) : IsPrime p := by
  refine ⟨hp.two_le, fun a b hab => ?_⟩
  rcases hp.eq_one_or_self_of_dvd a ⟨b, hab⟩ with h | h
  · exact Or.inl h
  · right
    rw [h] at hab
    have h2 : p * 1 = p * b := by
      rw [mul_one]
      exact hab
    exact (Nat.eq_of_mul_eq_mul_left hp.pos h2).symm

theorem cong_all {r : Nat} {ds : List Nat} (hpos : ∀ j : Fin ds.length, 0 < ds.get j) (Cong : FGSubgroup r hpos → Prop)
    (hint : ∀ C₁ C₂, Cong C₁ → Cong C₂ →
      ∃ C₃, Cong C₃ ∧ ∀ x, C₃.mem x → C₁.mem x ∧ C₂.mem x)
    (hpp : ∀ (ell e : Nat), IsPrime ell →
      ∃ C, Cong C ∧ ∀ x, C.mem x → fgMulSub hpos (ell ^ e) x) :
    ∀ m : Nat, 1 ≤ m → ∃ C, Cong C ∧ ∀ x, C.mem x → fgMulSub hpos m x := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    by_cases h1 : m = 1
    · obtain ⟨C, hC, _⟩ := hpp 2 0 (isPrime_of_prime 2 Nat.prime_two)
      refine ⟨C, hC, fun x _ => ?_⟩
      rw [h1]
      exact ms_one hpos x
    · have hp := Nat.minFac_prime h1
      obtain ⟨e, m', hnd, hmm⟩ :=
        Nat.exists_eq_pow_mul_and_not_dvd (by omega : m ≠ 0) m.minFac hp.ne_one
      have hm'pos : 0 < m' := by
        rcases Nat.eq_zero_or_pos m' with h0 | h0
        · rw [h0, Nat.mul_zero] at hmm
          omega
        · exact h0
      have he : e ≠ 0 := by
        intro he0
        rw [he0, pow_zero, one_mul] at hmm
        apply hnd
        rw [← hmm]
        exact Nat.minFac_dvd m
      have hlt : m' < m := by
        have h2 : 2 ≤ m.minFac ^ e := hp.two_le.trans (Nat.le_self_pow he _)
        have h3 : 2 * m' ≤ m.minFac ^ e * m' := Nat.mul_le_mul_right m' h2
        omega
      obtain ⟨C', hC', hC'sub⟩ := ih m' hlt hm'pos
      obtain ⟨Cp, hCp, hCpsub⟩ := hpp m.minFac e (isPrime_of_prime _ hp)
      obtain ⟨C₃, hC₃, hsub⟩ := hint Cp C' hCp hC'
      refine ⟨C₃, hC₃, fun x hx => ?_⟩
      have hcop : Nat.Coprime (m.minFac ^ e) m' :=
        Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnd)
      have h4 := ms_coprime hpos _ _ hcop x (hCpsub x (hsub x hx).1) (hC'sub x (hsub x hx).2)
      rw [← hmm] at h4
      exact h4

theorem part5 (r : Nat) (ds : List Nat) (hpos : ∀ j : Fin ds.length, 0 < ds.get j)
    (Cong : FGSubgroup r hpos → Prop)
    (hfin : ∀ C, Cong C → IsFiniteIndex hpos C)
    (hint : ∀ C₁ C₂, Cong C₁ → Cong C₂ →
      ∃ C₃, Cong C₃ ∧ ∀ x, C₃.mem x → C₁.mem x ∧ C₂.mem x)
    (hpp : ∀ (ell e : Nat), IsPrime ell →
      ∃ C, Cong C ∧ ∀ x, C.mem x → fgMulSub hpos (ell ^ e) x)
    (U : FGSubgroup r hpos) :
    IsFiniteIndex hpos U ↔ ∃ C, Cong C ∧ ∀ x, C.mem x → U.mem x := by
  constructor
  · intro h
    obtain ⟨m, hm, hU⟩ := h
    obtain ⟨C, hC, hsub⟩ := cong_all hpos Cong hint hpp m hm
    exact ⟨C, hC, fun x hx => hU x (hsub x hx)⟩
  · intro h
    obtain ⟨C, hC, hsub⟩ := h
    obtain ⟨m, hm, hCm⟩ := hfin C hC
    exact ⟨m, hm, fun x hx => hsub x (hCm x hx)⟩

theorem coh_of_eq {G : Grp} (M : GMod G) (a b : G.Carrier → M.ab.Carrier)
    (h : ∀ g, a g = b g) : CohomEq M a b := by
  have e : a = b := funext h
  rw [e]
  exact coh_refl M b

theorem proj_coh {r : Nat} {ds : List Nat} (hpos : ∀ j : Fin ds.length, 0 < ds.get j) {ell : Nat} {Gk Gl : Grp} {π : GrpQuot Gk Gl} (K : KummerSystem r hpos ell Gk Gl π) (N : Nat)
    (a b : Gk.Carrier → (K.torsMod (N + 1)).ab.Carrier)
    (h : CohomEq (inflateMod π (K.torsMod (N + 1))) a b) :
    CohomEq (inflateMod π (K.torsMod N)) (fun g => (K.proj N).toFun (a g)) (fun g => (K.proj N).toFun (b g)) := by
  obtain ⟨μ, hμ⟩ := h
  refine ⟨(K.proj N).toFun μ, fun g => ?_⟩
  have h2 : (K.torsMod (N + 1)).ab.add (a g) ((K.torsMod (N + 1)).ab.neg (b g)) =
      (K.torsMod (N + 1)).ab.add ((K.torsMod (N + 1)).act (π.toFun g) μ)
        ((K.torsMod (N + 1)).ab.neg μ) := hμ g
  have h3 := @g_hom_sub _ _ (ag (K.torsMod (N + 1)).ab) (ag (K.torsMod N).ab) (K.proj N).toFun
    (K.proj N).map_add (a g) (b g) ((K.torsMod (N + 1)).act (π.toFun g) μ) μ h2
  have h4 : (K.proj N).toFun ((K.torsMod (N + 1)).act (π.toFun g) μ) =
      (K.torsMod N).act (π.toFun g) ((K.proj N).toFun μ) := (K.proj N).map_act (π.toFun g) μ
  exact h3.trans (congrArg
    (fun t => (K.torsMod N).ab.add t ((K.torsMod N).ab.neg ((K.proj N).toFun μ))) h4)

theorem kummer_shift {r : Nat} {ds : List Nat} (hpos : ∀ j : Fin ds.length, 0 < ds.get j) {ell : Nat} {Gk Gl : Grp} {π : GrpQuot Gk Gl} (K : KummerSystem r hpos ell Gk Gl π) (N : Nat) (y x : FGAb r ds)
    (h : fgMulSub hpos (ell ^ N) (fgAdd hpos y (fgNeg hpos x))) :
    CohomEq (inflateMod π (K.torsMod N)) (K.kummer N y) (K.kummer N x) := by
  have e : fgAdd hpos x (fgAdd hpos y (fgNeg hpos x)) = y :=
    phi_inj _ _ (by rw [phi_add, phi_add, phi_neg]; abel)
  have h0 := (K.kummer_ker N _).mpr h
  have h1 := K.kummer_add N x (fgAdd hpos y (fgNeg hpos x))
  rw [e] at h1
  have h2 := coh_add _ _ _ _ _ (coh_refl (inflateMod π (K.torsMod N)) (K.kummer N x)) h0
  have h3 : CohomEq (inflateMod π (K.torsMod N))
      (mapAdd (inflateMod π (K.torsMod N)) (K.kummer N x) (fun _ => (K.torsMod N).ab.zero)) (K.kummer N x) :=
    coh_of_eq (inflateMod π (K.torsMod N)) _ _
      (fun g => @ga7 (K.torsMod N).ab.Carrier (ag (K.torsMod N).ab) (K.kummer N x g))
  exact coh_trans _ _ _ _ h1 (coh_trans _ _ _ _ h2 h3)

theorem cong_nested {r : Nat} {ds : List Nat} (hpos : ∀ j : Fin ds.length, 0 < ds.get j) {ell : Nat} {Gk Gl : Grp} {π : GrpQuot Gk Gl} (K : KummerSystem r hpos ell Gk Gl π) (N : Nat) (x : FGAb r ds)
    (h : InCongLevel K (N + 1) x) : InCongLevel K N x := by
  obtain ⟨c, hc, hv, hcoh⟩ := h
  refine ⟨fun g => (K.proj N).toFun (c g), ?_, ?_, ?_⟩
  · intro g k
    have h2 : (K.proj N).toFun (c (Gk.mul g k)) =
        (K.proj N).toFun ((K.torsMod (N + 1)).ab.add (c g)
          ((K.torsMod (N + 1)).act (π.toFun g) (c k))) :=
      congrArg (K.proj N).toFun (hc g k)
    rw [(K.proj N).map_add, (K.proj N).map_act] at h2
    exact h2
  · intro k hk
    show (K.proj N).toFun (c k) = (K.torsMod N).ab.zero
    rw [hv k hk]
    exact @g_hom_zero _ _ (ag (K.torsMod (N + 1)).ab) (ag (K.torsMod N).ab) (K.proj N).toFun
      (K.proj N).map_add
  · exact coh_trans _ _ _ _ (coh_symm _ _ _ (K.kummer_compat N x)) (proj_coh hpos K N _ _ hcoh)

theorem cong_anti {r : Nat} {ds : List Nat} (hpos : ∀ j : Fin ds.length, 0 < ds.get j) {ell : Nat} {Gk Gl : Grp} {π : GrpQuot Gk Gl} (K : KummerSystem r hpos ell Gk Gl π) (x : FGAb r ds) (N : Nat) :
    ∀ N', N ≤ N' → InCongLevel K N' x → InCongLevel K N x := by
  intro N' hN'
  induction N', hN' using Nat.le_induction with
  | base => exact fun h => h
  | succ n _ ih => exact fun h => ih (cong_nested hpos K n x h)

theorem smooth_decomp (ell : Nat) :
    ∀ m : Nat, 1 ≤ m → ∃ a d k : Nat, m = a * d ∧ a ∣ ell ^ k ∧ Nat.gcd d ell = 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    by_cases h1 : Nat.gcd m ell = 1
    · exact ⟨1, m, 0, (Nat.one_mul m).symm, dvd_refl _, h1⟩
    · obtain ⟨m₁, hm₁⟩ := Nat.gcd_dvd_left m ell
      have hgpos : 0 < Nat.gcd m ell := Nat.gcd_pos_of_pos_left ell hm
      have hg2 : 2 ≤ Nat.gcd m ell := by omega
      have hm₁pos : 0 < m₁ := by
        rcases Nat.eq_zero_or_pos m₁ with h0 | h0
        · rw [h0, Nat.mul_zero] at hm₁
          omega
        · exact h0
      have hlt : m₁ < m := by
        have h3 : 2 * m₁ ≤ Nat.gcd m ell * m₁ := Nat.mul_le_mul_right m₁ hg2
        omega
      obtain ⟨a, d, k, had, hak, hd⟩ := ih m₁ hlt hm₁pos
      refine ⟨Nat.gcd m ell * a, d, k + 1, ?_, ?_, hd⟩
      · rw [Nat.mul_assoc, ← had]
        exact hm₁
      · rw [pow_succ, Nat.mul_comm (ell ^ k) ell]
        exact Nat.mul_dvd_mul (Nat.gcd_dvd_right m ell) hak

theorem ms_tele {r : Nat} {ds : List Nat} (hpos : ∀ j : Fin ds.length, 0 < ds.get j) (ell : Nat) (seq : Nat → FGAb r ds)
    (hseq : IsEllAdicElem hpos ell seq) (N : Nat) :
    ∀ j : Nat, fgMulSub hpos (ell ^ N) (fgAdd hpos (seq (N + j)) (fgNeg hpos (seq N)))
  | 0 => ms_self_sub hpos (ell ^ N) (seq N)
  | j + 1 => by
    have h1 := hseq (N + j)
    rw [pow_add] at h1
    exact ms_tri hpos (ell ^ N) (seq N) (seq (N + j)) (seq (N + (j + 1)))
      (ms_mono hpos _ _ _ h1) (ms_tele hpos ell seq hseq N j)

theorem part4a (r : Nat) (ds : List Nat) (hpos : ∀ j : Fin ds.length, 0 < ds.get j)
    (ell : Nat) (Gk Gl : Grp) (π : GrpQuot Gk Gl) (K : KummerSystem r hpos ell Gk Gl π)
    (Ctors : FGSubgroup r hpos) (hfi : IsFiniteIndex hpos Ctors)
    (hsep : ∀ x, IsEllTors hpos ell x → Ctors.mem x → x = fgZero hpos)
    (hH : H1MonodromyTorsion K) (seq : Nat → FGAb r ds) (hseq : IsEllAdicElem hpos ell seq)
    (hall : ∀ N, InCongLevel K N (seq N) ∧ Ctors.mem (seq N)) :
    EllAdicEq hpos ell seq (fun _ => fgZero hpos) := by
  choose f hf hcoh using fun N => cong_cocycle hpos K N (seq N) (hall N).1
  have hcompat : ∀ N,
      CohomEq (K.torsMod N) (fun q => (K.proj N).toFun (f (N + 1) q)) (f N) := by
    intro N
    apply part1a Gk Gl π (K.torsMod N)
    have s1 := proj_coh hpos K N _ _ (coh_symm _ _ _ (hcoh (N + 1)))
    have s2 := K.kummer_compat N (seq (N + 1))
    have s3 := kummer_shift hpos K N (seq (N + 1)) (seq N) (hseq N)
    exact coh_trans _ _ _ _ s1 (coh_trans _ _ _ _ s2 (coh_trans _ _ _ _ s3 (hcoh N)))
  obtain ⟨e, he⟩ := hH f hf hcompat
  have hkey : ∀ N, fgMulSub hpos (ell ^ N) (fgNsmul hpos (ell ^ e) (seq N)) :=
    fun N => cong_kill hpos K N (ell ^ e) (seq N) (f N) (hcoh N) (he N)
  obtain ⟨m₀, hm₀, hCm⟩ := hfi
  obtain ⟨a, d, k, had, hak, hd⟩ := smooth_decomp ell m₀ hm₀
  rw [had] at hCm
  intro N
  have h1 : fgMulSub hpos (ell ^ N) (seq (e + k + N)) :=
    TS hpos ell Ctors hsep a d k hak hd hCm (seq (e + k + N)) (hall (e + k + N)).2 e N
      (hkey (e + k + N))
  have h2 := ms_tele hpos ell seq hseq N (e + k)
  have e1 : N + (e + k) = e + k + N := by omega
  rw [e1] at h2
  exact ms_final hpos _ _ _ h1 h2

def rho {r : Nat} {ds : List Nat} (L : Nat) (hL : 0 < L) (x : FGAb r ds) :
    (Fin r → Fin L) × ((j : Fin ds.length) → Fin (ds.get j)) :=
  (fun i => ⟨(x.1 i % (L : ℤ)).toNat, by
    have h1 := Int.emod_nonneg (x.1 i) (b := (L : ℤ)) (by omega)
    have h2 := Int.emod_lt_of_pos (x.1 i) (b := (L : ℤ)) (by omega)
    omega⟩, x.2)

theorem rho_eq {r : Nat} {ds : List Nat} (hpos : ∀ j : Fin ds.length, 0 < ds.get j) (L : Nat) (hL : 0 < L) (x a : FGAb r ds)
    (h : rho L hL x = rho L hL a) : fgMulSub hpos L (fgAdd hpos x (fgNeg hpos a)) := by
  have h1 : (rho L hL x).1 = (rho L hL a).1 :=
    congrArg (fun t : (Fin r → Fin L) × ((j : Fin ds.length) → Fin (ds.get j)) => t.1) h
  have h2 : x.2 = a.2 :=
    congrArg (fun t : (Fin r → Fin L) × ((j : Fin ds.length) → Fin (ds.get j)) => t.2) h
  have hdiv : ∀ i, ∃ q : ℤ, x.1 i - a.1 i = (L : ℤ) * q := by
    intro i
    have h3 : (x.1 i % (L : ℤ)).toNat = (a.1 i % (L : ℤ)).toNat :=
      congrArg Fin.val (congrFun h1 i)
    have n1 := Int.emod_nonneg (x.1 i) (b := (L : ℤ)) (by omega)
    have n2 := Int.emod_nonneg (a.1 i) (b := (L : ℤ)) (by omega)
    have h4 : x.1 i % (L : ℤ) = a.1 i % (L : ℤ) := by omega
    exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h4)
  choose q hq using hdiv
  rw [ms_iff, phi_add, phi_neg]
  refine ⟨(q, 0), Prod.ext (funext fun i => ?_) (funext fun j => ?_)⟩
  · show x.1 i + -a.1 i = L • q i
    rw [nsmul_eq_mul]
    linarith [hq i]
  · show ((x.2 j).val : ZMod (ds.get j)) + -((a.2 j).val : ZMod (ds.get j)) =
      L • (0 : ZMod (ds.get j))
    rw [h2, add_neg_cancel, smul_zero]

theorem pigeon {X T : Type} [Finite T] (Bad : Nat → X → Prop)
    (anti : ∀ N N' x, N ≤ N' → Bad N' x → Bad N x) (ρ : X → T) (N₀ : Nat)
    (h : ∀ N, N₀ ≤ N → ∃ x, Bad N x) :
    ∃ t : T, ∀ N, N₀ ≤ N → ∃ x, Bad N x ∧ ρ x = t := by
  by_contra hcon
  have h1 : ∀ t : T, ∃ N, N₀ ≤ N ∧ ∀ x, Bad N x → ρ x ≠ t := by
    intro t
    by_contra h2
    apply hcon
    refine ⟨t, fun N hN => ?_⟩
    by_contra h3
    exact h2 ⟨N, hN, fun x hx hρ => h3 ⟨x, hx, hρ⟩⟩
  choose Nt hNt1 hNt2 using h1
  obtain ⟨M, hM⟩ := Finite.exists_le Nt
  obtain ⟨x, hx⟩ := h (max M N₀) (le_max_right _ _)
  exact hNt2 (ρ x) x (anti _ _ x ((hM (ρ x)).trans (le_max_left _ _)) hx) rfl

theorem dep_choice {X : Type} (Q : Nat → X → Prop) (R : Nat → X → X → Prop)
    (init : ∃ a, Q 0 a) (step : ∀ k a, Q k a → ∃ a', Q (k + 1) a' ∧ R k a a') :
    ∃ s : Nat → X, ∀ k, Q k (s k) ∧ R k (s k) (s (k + 1)) := by
  obtain ⟨a₀, h₀⟩ := init
  choose F hF using fun (k : Nat) (p : {a // Q k a}) => step k p.1 p.2
  obtain ⟨s', hs'⟩ : ∃ s' : (k : Nat) → {a // Q k a},
      ∀ k, s' (k + 1) = ⟨F k (s' k), (hF k (s' k)).1⟩ :=
    ⟨fun k => Nat.rec (motive := fun k => {a // Q k a}) ⟨a₀, h₀⟩
      (fun k p => ⟨F k p, (hF k p).1⟩) k, fun _ => rfl⟩
  refine ⟨fun k => (s' k).1, fun k => ⟨(s' k).2, ?_⟩⟩
  show R k (s' k).1 (s' (k + 1)).1
  rw [hs' k]
  exact (hF k (s' k)).2

theorem part4b (r : Nat) (ds : List Nat) (hpos : ∀ j : Fin ds.length, 0 < ds.get j)
    (ell : Nat) (hell : 2 ≤ ell) (Gk Gl : Grp) (π : GrpQuot Gk Gl)
    (K : KummerSystem r hpos ell Gk Gl π)
    (Ctors : FGSubgroup r hpos) (hfi : IsFiniteIndex hpos Ctors)
    (hsep : ∀ x, IsEllTors hpos ell x → Ctors.mem x → x = fgZero hpos)
    (hH : H1MonodromyTorsion K) (m : Nat) :
    ∃ N : Nat, m ≤ N ∧
      ∀ x, InCongLevel K N x → Ctors.mem x → fgMulSub hpos (ell ^ m) x := by
  by_contra hcon
  have hLpos : ∀ n : Nat, 0 < ell ^ n := fun n => pow_pos (by omega) n
  obtain ⟨Bad, hBad⟩ : ∃ Bad : Nat → FGAb r ds → Prop, ∀ N x, Bad N x ↔
      (InCongLevel K N x ∧ Ctors.mem x ∧ ¬ fgMulSub hpos (ell ^ m) x) :=
    ⟨_, fun _ _ => Iff.rfl⟩
  have hex : ∀ N, m ≤ N → ∃ x, Bad N x := by
    intro N hN
    by_contra h1
    apply hcon
    refine ⟨N, hN, fun x hx1 hx2 => ?_⟩
    by_contra h2
    exact h1 ⟨x, (hBad N x).mpr ⟨hx1, hx2, h2⟩⟩
  have hanti : ∀ N N' x, N ≤ N' → Bad N' x → Bad N x := by
    intro N N' x hNN' h
    obtain ⟨h1, h2, h3⟩ := (hBad N' x).mp h
    exact (hBad N x).mpr ⟨cong_anti hpos K x N N' hNN' h1, h2, h3⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Nat → FGAb r ds → Prop, ∀ k a, Q k a ↔
      (Bad (m + k) a ∧ ∀ N', m + k ≤ N' →
        ∃ x, Bad N' x ∧ rho (ell ^ (m + k)) (hLpos _) x = rho (ell ^ (m + k)) (hLpos _) a) :=
    ⟨_, fun _ _ => Iff.rfl⟩
  have init : ∃ a, Q 0 a := by
    obtain ⟨t, ht⟩ := pigeon Bad hanti (rho (ell ^ (m + 0)) (hLpos _)) (m + 0)
      (fun N hN => hex N hN)
    obtain ⟨a, ha1, ha2⟩ := ht (m + 0) (le_refl _)
    refine ⟨a, (hQ 0 a).mpr ⟨ha1, fun N' hN' => ?_⟩⟩
    obtain ⟨x, hx1, hx2⟩ := ht N' hN'
    exact ⟨x, hx1, hx2.trans ha2.symm⟩
  have step : ∀ k a, Q k a → ∃ a', Q (k + 1) a' ∧
      fgMulSub hpos (ell ^ (m + k)) (fgAdd hpos a' (fgNeg hpos a)) := by
    intro k a hQa
    obtain ⟨_, ha2⟩ := (hQ k a).mp hQa
    obtain ⟨t, ht⟩ := pigeon
      (fun N' x => Bad N' x ∧
        rho (ell ^ (m + k)) (hLpos _) x = rho (ell ^ (m + k)) (hLpos _) a)
      (fun N N' x hNN' h => ⟨hanti N N' x hNN' h.1, h.2⟩)
      (rho (ell ^ (m + (k + 1))) (hLpos _)) (m + (k + 1))
      (fun N hN => ha2 N (by omega))
    obtain ⟨a', ⟨ha'1, ha'2⟩, ha'3⟩ := ht (m + (k + 1)) (le_refl _)
    refine ⟨a', (hQ (k + 1) a').mpr ⟨ha'1, fun N' hN' => ?_⟩,
      rho_eq hpos _ (hLpos _) a' a ha'2⟩
    obtain ⟨x, ⟨hx1, _⟩, hx3⟩ := ht N' hN'
    exact ⟨x, hx1, hx3.trans ha'3.symm⟩
  obtain ⟨s, hs⟩ := dep_choice Q
    (fun k a a' => fgMulSub hpos (ell ^ (m + k)) (fgAdd hpos a' (fgNeg hpos a))) init step
  have hbad : ∀ k, Bad (m + k) (s k) := fun k => ((hQ k (s k)).mp (hs k).1).1
  have hall : ∀ N, InCongLevel K N (s (N - m)) ∧ Ctors.mem (s (N - m)) := by
    intro N
    obtain ⟨h1, h2, _⟩ := (hBad _ _).mp (hbad (N - m))
    exact ⟨cong_anti hpos K _ N (m + (N - m)) (by omega) h1, h2⟩
  have hseq : IsEllAdicElem hpos ell (fun N => s (N - m)) := by
    intro N
    show fgMulSub hpos (ell ^ N) (fgAdd hpos (s (N + 1 - m)) (fgNeg hpos (s (N - m))))
    by_cases hN : m ≤ N
    · have e1 : N + 1 - m = (N - m) + 1 := by omega
      have h' : fgMulSub hpos (ell ^ (m + (N - m)))
          (fgAdd hpos (s ((N - m) + 1)) (fgNeg hpos (s (N - m)))) := (hs (N - m)).2
      rw [Nat.add_sub_of_le hN] at h'
      rw [e1]
      exact h'
    · have e1 : N + 1 - m = 0 := by omega
      have e2 : N - m = 0 := by omega
      rw [e1, e2]
      exact ms_self_sub hpos _ _
  have hfin : fgMulSub hpos (ell ^ m)
      (fgAdd hpos (s (m - m)) (fgNeg hpos (fgZero hpos))) :=
    part4a r ds hpos ell Gk Gl π K Ctors hfi hsep hH (fun N => s (N - m)) hseq hall m
  rw [Nat.sub_self] at hfin
  exact ((hBad _ _).mp (hbad 0)).2.2 (ms_drop_zero hpos _ _ hfin)

theorem main' : 
    (∀ (G Q : Grp) (π : GrpQuot G Q) (MQ : GMod Q),
      (∀ c₁ c₂, IsCocycle MQ c₁ → IsCocycle MQ c₂ →
        CohomEq (inflateMod π MQ) (inflateCocycle π MQ c₁) (inflateCocycle π MQ c₂) →
        CohomEq MQ c₁ c₂) ∧
      (∀ c, IsCocycle (inflateMod π MQ) c →
        (VanishesOnKer π MQ c ↔
          ∃ cQ, IsCocycle MQ cQ ∧ c = inflateCocycle π MQ cQ))) ∧
    (∀ (G : Grp) (M : GMod G) (z : G.Carrier) (lam : Int),
      (∀ g, G.mul z g = G.mul g z) →
      (∀ x, M.act z x = abZsmul M.ab lam x) →
      ∀ c, IsCocycle M c →
        IsCoboundary M (mapZsmul M (lam - 1) c)) ∧
    (∀ (r : Nat) (ds : List Nat) (hpos : ∀ j : Fin ds.length, 0 < ds.get j)
      (ell : Nat), 2 ≤ ell →
      ∀ (Gk Gl : Grp) (π : GrpQuot Gk Gl) (K : KummerSystem r hpos ell Gk Gl π),
      (∀ seq, IsEllAdicElem hpos ell seq →
        ∃ e : Nat, ∀ N, IsCoboundary (inflateMod π (K.torsMod N))
          (mapNsmul (inflateMod π (K.torsMod N)) (ell ^ e) (K.kummer N (seq N)))) →
      r = 0) ∧
    (∀ (r : Nat) (ds : List Nat) (hpos : ∀ j : Fin ds.length, 0 < ds.get j)
      (ell : Nat), 2 ≤ ell →
      ∀ (Gk Gl : Grp) (π : GrpQuot Gk Gl) (K : KummerSystem r hpos ell Gk Gl π)
      (Ctors : FGSubgroup r hpos),
      IsFiniteIndex hpos Ctors →
      (∀ x, IsEllTors hpos ell x → Ctors.mem x → x = fgZero hpos) →
      (H1MonodromyTorsion K →
        (∀ seq, IsEllAdicElem hpos ell seq →
          (∀ N, InCongLevel K N (seq N) ∧ Ctors.mem (seq N)) →
          EllAdicEq hpos ell seq (fun _ => fgZero hpos)) ∧
        (∀ m : Nat, ∃ N : Nat, m ≤ N ∧
          ∀ x, InCongLevel K N x → Ctors.mem x → fgMulSub hpos (ell ^ m) x)) ∧
      (∀ (c b d : Nat), Nat.gcd d ell = 1 →
        (∀ x, fgMulSub hpos (ell ^ b * d) x → Ctors.mem x) →
        (∀ N f, IsCocycle (K.torsMod N) f →
          IsCoboundary (K.torsMod N) (mapNsmul (K.torsMod N) (ell ^ c) f)) →
        ∀ m x, InCongLevel K (m + b + c) x → Ctors.mem x → fgMulSub hpos (ell ^ m) x)) ∧
    (∀ (r : Nat) (ds : List Nat) (hpos : ∀ j : Fin ds.length, 0 < ds.get j)
      (Cong : FGSubgroup r hpos → Prop),
      (∀ C, Cong C → IsFiniteIndex hpos C) →
      (∀ C₁ C₂, Cong C₁ → Cong C₂ →
        ∃ C₃, Cong C₃ ∧ ∀ x, C₃.mem x → C₁.mem x ∧ C₂.mem x) →
      (∀ (ell e : Nat), IsPrime ell → ∃ C, Cong C ∧ ∀ x, C.mem x → fgMulSub hpos (ell ^ e) x) →
      ∀ U : FGSubgroup r hpos,
        IsFiniteIndex hpos U ↔ ∃ C, Cong C ∧ ∀ x, C.mem x → U.mem x)
    := by
  refine ⟨fun G Q π MQ => ⟨fun c₁ c₂ _ _ h => part1a G Q π MQ c₁ c₂ h,
    fun c hc => infres G Q π MQ c hc⟩, part2, part3, ?_, part5⟩
  intro r ds hpos ell hell Gk Gl π K Ctors hfi hsep
  exact ⟨fun hH => ⟨fun seq hseq hall =>
        part4a r ds hpos ell Gk Gl π K Ctors hfi hsep hH seq hseq hall,
      fun m => part4b r ds hpos ell hell Gk Gl π K Ctors hfi hsep hH m⟩,
    fun c b d hd hC hkill m x hin hx =>
      part4c r ds hpos ell Gk Gl π K Ctors hsep c b d hd hC hkill m x hin hx⟩

end OMA.MO356334

theorem OMA.solution : type_of% @OMA.S_mo_356334.main := by
  exact OMA.MO356334.main'
