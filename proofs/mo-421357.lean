import OMAStatements.S_mo_421357
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_421357

namespace Q421357

@[simp] theorem g_assoc (G : Grp) (a b c : G.G) : G.mul (G.mul a b) c = G.mul a (G.mul b c) := G.mul_assoc a b c
@[simp] theorem g_one_mul (G : Grp) (a : G.G) : G.mul G.one a = a := G.one_mul a
@[simp] theorem g_mul_one (G : Grp) (a : G.G) : G.mul a G.one = a := G.mul_one a
@[simp] theorem g_inv_mul (G : Grp) (a : G.G) : G.mul (G.inv a) a = G.one := G.inv_mul_cancel a
@[simp] theorem g_mul_inv (G : Grp) (a : G.G) : G.mul a (G.inv a) = G.one := G.mul_inv_cancel a
@[simp] theorem g_inv_mul_left (G : Grp) (a b : G.G) : G.mul (G.inv a) (G.mul a b) = b := by
  rw [← G.mul_assoc, G.inv_mul_cancel, G.one_mul]
@[simp] theorem g_mul_inv_left (G : Grp) (a b : G.G) : G.mul a (G.mul (G.inv a) b) = b := by
  rw [← G.mul_assoc, G.mul_inv_cancel, G.one_mul]
theorem g_inv_unique (G : Grp) (a b : G.G) (h : G.mul a b = G.one) : b = G.inv a := by
  have := congrArg (G.mul (G.inv a)) h
  rwa [g_inv_mul_left, G.mul_one] at this
@[simp] theorem g_inv_inv (G : Grp) (a : G.G) : G.inv (G.inv a) = a :=
  (g_inv_unique G (G.inv a) a (G.inv_mul_cancel a)).symm
@[simp] theorem g_inv_mul_rev (G : Grp) (a b : G.G) : G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) :=
  (g_inv_unique G _ _ (by simp)).symm
@[simp] theorem g_inv_one (G : Grp) : G.inv G.one = G.one :=
  (g_inv_unique G G.one G.one (G.one_mul _)).symm
theorem g_cancel_left (G : Grp) (a b c : G.G) : G.mul a b = G.mul a c ↔ b = c :=
  ⟨fun h => by simpa using congrArg (G.mul (G.inv a)) h, fun h => h ▸ rfl⟩
theorem g_cancel_right (G : Grp) (a b c : G.G) : G.mul b a = G.mul c a ↔ b = c :=
  ⟨fun h => by simpa using congrArg (fun x => G.mul x (G.inv a)) h, fun h => h ▸ rfl⟩

@[simp] theorem a_one {G : Grp} (M : GGroup G) (m : M.M.G) : M.act G.one m = m := M.act_one m
@[simp] theorem a_mul {G : Grp} (M : GGroup G) (g h : G.G) (m : M.M.G) :
    M.act (G.mul g h) m = M.act g (M.act h m) := M.act_mul g h m
@[simp] theorem a_op {G : Grp} (M : GGroup G) (g : G.G) (x y : M.M.G) :
    M.act g (M.M.mul x y) = M.M.mul (M.act g x) (M.act g y) := M.act_op g x y
@[simp] theorem a_id {G : Grp} (M : GGroup G) (g : G.G) : M.act g M.M.one = M.M.one := M.act_id g
@[simp] theorem a_inv {G : Grp} (M : GGroup G) (g : G.G) (x : M.M.G) :
    M.act g (M.M.inv x) = M.M.inv (M.act g x) := M.act_inv g x

@[simp] theorem h_mul {G : Grp} {A B : GGroup G} (f : GGroupHom A B) (x y : A.M.G) :
    f.toFun (A.M.mul x y) = B.M.mul (f.toFun x) (f.toFun y) := f.map_mul x y
@[simp] theorem h_one {G : Grp} {A B : GGroup G} (f : GGroupHom A B) :
    f.toFun A.M.one = B.M.one := f.map_one
@[simp] theorem h_inv {G : Grp} {A B : GGroup G} (f : GGroupHom A B) (x : A.M.G) :
    f.toFun (A.M.inv x) = B.M.inv (f.toFun x) := f.map_inv x
@[simp] theorem h_act {G : Grp} {A B : GGroup G} (f : GGroupHom A B) (g : G.G) (x : A.M.G) :
    f.toFun (A.act g x) = B.act g (f.toFun x) := f.map_act g x

theorem z1_one {G : Grp} {M : GGroup G} (a : Z1 M) : a.1 G.one = M.M.one := by
  have h := a.2 G.one G.one
  rw [G.one_mul, a_one] at h
  have h2 := (g_cancel_left M.M (a.1 G.one) M.M.one (a.1 G.one)).1 (by rw [M.M.mul_one]; exact h)
  exact h2.symm

theorem z1_ext {G : Grp} {M : GGroup G} (a b : Z1 M) (h : ∀ g, a.1 g = b.1 g) : a = b :=
  Subtype.ext (funext h)

theorem cohom1_equiv {G : Grp} (M : GGroup G) : Equivalence (Cohom1 M) where
  refl a := ⟨M.M.one, fun g => by simp⟩
  symm := by
    rintro a b ⟨m, hm⟩
    refine ⟨M.M.inv m, fun g => ?_⟩
    simp [hm]
  trans := by
    rintro a b c ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨M.M.mul m n, fun g => ?_⟩
    simp [hm, hn]

theorem q1_eq {G : Grp} (M : GGroup G) (a b : Z1 M) :
    Quot.mk (Cohom1 M) a = Quot.mk (Cohom1 M) b ↔ Cohom1 M a b :=
  ⟨fun h => (Equivalence.eqvGen_iff (cohom1_equiv M)).1 (Quot.eqvGen_exact h), Quot.sound⟩

/-! Pillar 4 -/

def boolGrp : Grp where
  G := Bool
  mul := xor
  one := false
  inv := id
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  inv_mul_cancel := by decide
  mul_inv_cancel := by decide

def s3Grp : Grp where
  G := Equiv.Perm (Fin 3)
  mul := (· * ·)
  one := 1
  inv := (·⁻¹)
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_one := mul_one
  inv_mul_cancel := inv_mul_cancel
  mul_inv_cancel := mul_inv_cancel

def s3G : GGroup boolGrp where
  M := s3Grp
  act := fun _ m => m
  act_one := fun _ => rfl
  act_mul := fun _ _ _ => rfl
  act_op := fun _ _ _ => rfl
  act_id := fun _ => rfl
  act_inv := fun _ _ => rfl

def cocA (p : Equiv.Perm (Fin 3)) (hp : p * p = 1) : Z1 s3G :=
  ⟨fun (g : Bool) => (if g = true then p else (1 : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 3)), by
    intro g h
    cases g <;> cases h <;> simp [s3G, s3Grp, boolGrp, hp]⟩

theorem s3_fact : ¬ ((1 : Equiv.Perm (Fin 3)) * 1 =
    (Equiv.swap 0 1 * Equiv.swap 0 2) * (Equiv.swap 0 1 * Equiv.swap 0 2)) := by
  intro h
  have h2 := congrArg (fun p : Equiv.Perm (Fin 3) => p 0) h
  simp at h2
  revert h2
  decide

theorem pillar4 : ∃ (G : Grp) (M : GGroup G) (a b : Z1 M),
      ¬ ∀ g h : G.G,
        M.M.mul (a.1 (G.mul g h)) (b.1 (G.mul g h)) =
          M.M.mul (M.M.mul (a.1 g) (b.1 g)) (M.act g (M.M.mul (a.1 h) (b.1 h))) := by
  refine ⟨boolGrp, s3G, cocA (Equiv.swap 0 1) (Equiv.swap_mul_self 0 1),
    cocA (Equiv.swap 0 2) (Equiv.swap_mul_self 0 2), fun H => ?_⟩
  have := H true true
  change (1 : Equiv.Perm (Fin 3)) * 1 = (Equiv.swap 0 1 * Equiv.swap 0 2) * (Equiv.swap 0 1 * Equiv.swap 0 2) at this
  exact s3_fact this

/-! Pillar 1 -/

def twist {G : Grp} (M : GGroup G) (a : Z1 M) : GGroup G where
  M := M.M
  act := fun g m => M.M.mul (a.1 g) (M.M.mul (M.act g m) (M.M.inv (a.1 g)))
  act_one := fun m => by simp [z1_one a]
  act_mul := fun g h m => by simp [a.2 g h]
  act_op := fun g x y => by simp
  act_id := fun g => by simp
  act_inv := fun g x => by simp

def twFwd {G : Grp} (M : GGroup G) (a : Z1 M) (b : Z1 (twist M a)) : Z1 M :=
  ⟨fun g => M.M.mul (b.1 g) (a.1 g), fun g h => by
    have hb := b.2 g h
    simp only [twist] at hb ⊢
    simp [hb, a.2 g h]⟩

def twBwd {G : Grp} (M : GGroup G) (a : Z1 M) (c : Z1 M) : Z1 (twist M a) :=
  ⟨fun g => M.M.mul (c.1 g) (M.M.inv (a.1 g)), fun g h => by
    simp only [twist]
    simp [c.2 g h, a.2 g h]⟩

theorem pillar1 : ∀ (G : Grp) (M : GGroup G) (a : Z1 M),
      ∃ (Ma : GGroup G) (hM : Ma.M = M.M),
        (∀ g (m : M.M.G),
          (congrArg Grp.G hM) ▸ Ma.act g ((congrArg Grp.G hM.symm) ▸ m) =
            M.M.mul (a.1 g) (M.M.mul (M.act g m) (M.M.inv (a.1 g)))) ∧
        ∃ τ : Bijection (H1 Ma) (H1 M),
          τ.toFun (baseH1 Ma) = Quot.mk (Cohom1 M) a := by
  intro G M a
  refine ⟨twist M a, rfl, fun g m => rfl, ?_⟩
  refine ⟨⟨Quot.lift (fun b => Quot.mk _ (twFwd M a b)) ?_,
    Quot.lift (fun c => Quot.mk _ (twBwd M a c)) ?_, ?_, ?_⟩, ?_⟩
  · rintro b b' ⟨m, hm⟩
    apply Quot.sound
    refine ⟨m, fun g => ?_⟩
    simp only [twFwd, hm]
    simp only [twist]
    simp
  · rintro c c' ⟨m, hm⟩
    apply Quot.sound
    refine ⟨m, fun g => ?_⟩
    simp only [twBwd, hm]
    simp only [twist]
    simp
  · intro x
    induction x using Quot.ind with
    | mk b =>
      show Quot.mk _ (twBwd M a (twFwd M a b)) = Quot.mk _ b
      congr 1
      exact z1_ext _ _ (fun g => by simp only [twBwd, twFwd, twist]; simp)
  · intro x
    induction x using Quot.ind with
    | mk b =>
      show Quot.mk _ (twFwd M a (twBwd M a b)) = Quot.mk _ b
      congr 1
      exact z1_ext _ _ (fun g => by simp only [twBwd, twFwd, twist]; simp)
  · show Quot.mk _ (twFwd M a (trivZ1 _)) = Quot.mk _ a
    congr 1
    exact z1_ext _ _ (fun g => by simp [twFwd, trivZ1, twist])

/-! Pillar 2 -/

section P2
variable {G : Grp} {A B C : GGroup G}

@[simp] theorem pi_iota (S : ShortExactGGroup A B C) (a : A.M.G) :
    S.π.toFun (S.ι.toFun a) = C.M.one := (S.exact _).2 ⟨a, rfl⟩

theorem iota_eq (S : ShortExactGGroup A B C) (x y : A.M.G) :
    x = y ↔ S.ι.toFun x = S.ι.toFun y := ⟨fun h => h ▸ rfl, S.ι_inj x y⟩

open Classical in
noncomputable def pre (S : ShortExactGGroup A B C) (x : B.M.G) : A.M.G :=
  if h : ∃ a, S.ι.toFun a = x then Classical.choose h else A.M.one

theorem pre_spec (S : ShortExactGGroup A B C) (x : B.M.G) (hx : S.π.toFun x = C.M.one) :
    S.ι.toFun (pre S x) = x := by
  have h : ∃ a, S.ι.toFun a = x := (S.exact x).1 hx
  unfold pre
  rw [dif_pos h]
  exact Classical.choose_spec h

def conjZ1 (M : GGroup G) (z : Z1 M) (m : M.M.G) : Z1 M :=
  ⟨fun g => M.M.mul (M.M.inv m) (M.M.mul (z.1 g) (M.act g m)), fun g h => by
    simp [z.2 g h]⟩

theorem cohom_conj (M : GGroup G) (z : Z1 M) (m : M.M.G) : Cohom1 M z (conjZ1 M z m) :=
  ⟨m, fun _ => rfl⟩

noncomputable def pullZ1 (S : ShortExactGGroup A B C) (w : Z1 B)
    (hw : ∀ g, S.π.toFun (w.1 g) = C.M.one) : Z1 A :=
  ⟨fun g => pre S (w.1 g), fun g h => by
    rw [iota_eq S, h_mul, h_act, pre_spec S _ (hw _), pre_spec S _ (hw _),
      pre_spec S _ (hw _), w.2 g h]⟩

theorem iota_pull (S : ShortExactGGroup A B C) (w : Z1 B)
    (hw : ∀ g, S.π.toFun (w.1 g) = C.M.one) (g : G.G) :
    S.ι.toFun ((pullZ1 S w hw).1 g) = w.1 g := pre_spec S _ (hw g)

theorem map_pull (S : ShortExactGGroup A B C) (w : Z1 B)
    (hw : ∀ g, S.π.toFun (w.1 g) = C.M.one) : mapZ1 S.ι (pullZ1 S w hw) = w :=
  z1_ext _ _ (fun g => iota_pull S w hw g)

noncomputable def zb (S : ShortExactGGroup A B C) (b : B.M.G)
    (hb : ∀ g, C.act g (S.π.toFun b) = S.π.toFun b) : Z1 A :=
  pullZ1 S (conjZ1 B (trivZ1 B) b) (fun g => by simp [conjZ1, trivZ1, hb g])

@[simp] theorem iota_zb (S : ShortExactGGroup A B C) (b : B.M.G)
    (hb : ∀ g, C.act g (S.π.toFun b) = S.π.toFun b) (g : G.G) :
    S.ι.toFun ((zb S b hb).1 g) = B.M.mul (B.M.inv b) (B.act g b) := by
  unfold zb
  rw [iota_pull]
  simp [conjZ1, trivZ1]

noncomputable def lift (S : ShortExactGGroup A B C) (c : C.M.G) : B.M.G :=
  Classical.choose (S.π_surj c)

theorem lift_spec (S : ShortExactGGroup A B C) (c : C.M.G) : S.π.toFun (lift S c) = c :=
  Classical.choose_spec (S.π_surj c)

theorem lift_fix (S : ShortExactGGroup A B C) (c : H0 C) (g : G.G) :
    C.act g (S.π.toFun (lift S c.1)) = S.π.toFun (lift S c.1) := by
  rw [lift_spec]; exact c.2 g

noncomputable def delta0 (S : ShortExactGGroup A B C) (c : H0 C) : H1 A :=
  Quot.mk _ (zb S (lift S c.1) (lift_fix S c))

theorem p2a (S : ShortExactGGroup A B C) (b : H0 B) :
    S.π.toFun b.1 = C.M.one ↔ ∃ a : H0 A, S.ι.toFun a.1 = b.1 := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := (S.exact _).1 h
    refine ⟨⟨a, fun g => ?_⟩, ha⟩
    rw [iota_eq S]
    simp [ha, b.2 g]
  · rintro ⟨a, ha⟩
    rw [← ha]; exact pi_iota S a.1

theorem p2b (S : ShortExactGGroup A B C) (c1 c2 : H0 C) :
    delta0 S c1 = delta0 S c2 ↔ ∃ b : H0 B, c2.1 = C.M.mul (S.π.toFun b.1) c1.1 := by
  unfold delta0
  refine (q1_eq A _ _).trans ?_
  have hb1 := lift_spec S c1.1
  have hb2 := lift_spec S c2.1
  generalize lift_fix S c1 = f1
  generalize lift_fix S c2 = f2
  generalize lift S c1.1 = b1 at f1 hb1
  generalize lift S c2.1 = b2 at f2 hb2
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨⟨B.M.mul b2 (B.M.mul (S.ι.toFun (A.M.inv m)) (B.M.inv b1)), fun g => ?_⟩, ?_⟩
    · have h1 := congrArg S.ι.toFun (hm g)
      simp only [iota_zb, h_mul, h_inv, h_act] at h1
      have e : B.act g b2 = B.M.mul b2 (B.M.mul (B.M.inv (S.ι.toFun m))
          (B.M.mul (B.M.inv b1) (B.M.mul (B.act g b1) (B.act g (S.ι.toFun m))))) := by
        have := congrArg (B.M.mul b2) h1
        simpa using this
      simp [e]
    · simp [hb1, hb2]
  · rintro ⟨⟨b0, hb0⟩, hc⟩
    obtain ⟨m, hm⟩ := (S.exact (B.M.mul (B.M.inv b1) (B.M.mul (B.M.inv b0) b2))).1
      (by simp [hb1, hb2, hc])
    refine ⟨m, fun g => ?_⟩
    rw [iota_eq S]
    simp [hm, hb0 g]

theorem p2c (S : ShortExactGGroup A B C) (c : H0 C) :
    delta0 S c = baseH1 A ↔ ∃ b : H0 B, S.π.toFun b.1 = c.1 := by
  unfold delta0 baseH1
  refine (q1_eq A _ _).trans ?_
  have hb1 := lift_spec S c.1
  generalize lift_fix S c = f1
  generalize lift S c.1 = b1 at f1 hb1
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨⟨B.M.mul b1 (S.ι.toFun m), fun g => ?_⟩, ?_⟩
    · have h1 := congrArg S.ι.toFun (hm g)
      simp only [iota_zb, h_mul, h_inv, h_act, trivZ1, h_one] at h1
      have := congrArg (B.M.mul (B.M.mul b1 (S.ι.toFun m))) h1
      simp at this
      simp only [a_op]; exact this.symm
    · simp [hb1]
  · rintro ⟨⟨b0, hb0⟩, hc⟩
    obtain ⟨m, hm⟩ := (S.exact (B.M.mul (B.M.inv b1) b0)).1 (by simp [hb1, hc])
    refine ⟨m, fun g => ?_⟩
    rw [iota_eq S]
    simp [hm, hb0 g, trivZ1]

theorem p2d (S : ShortExactGGroup A B C) (x : H1 A) :
    mapH1 S.ι x = baseH1 B ↔ ∃ c : H0 C, delta0 S c = x := by
  induction x using Quot.ind with
  | mk a =>
  constructor
  · intro h
    have h' : Cohom1 B (mapZ1 S.ι a) (trivZ1 B) := (q1_eq B _ _).1 h
    obtain ⟨m, hm⟩ := h'
    have e : ∀ g, S.ι.toFun (a.1 g) = B.M.mul m (B.M.inv (B.act g m)) := by
      intro g
      have := congrArg (B.M.mul m) (hm g)
      simp [mapZ1, trivZ1] at this
      rw [← g_cancel_right B.M (B.act g m)]
      simpa using this.symm
    have e2 : ∀ g, B.act g m = B.M.mul (B.M.inv (S.ι.toFun (a.1 g))) m := by
      intro g; rw [e g]; simp
    refine ⟨⟨S.π.toFun (B.M.inv m), fun g => ?_⟩, ?_⟩
    · have : C.act g (S.π.toFun m) = S.π.toFun m := by rw [← h_act, e2 g]; simp
      simp [this]
    · unfold delta0
      apply Quot.sound
      have hb1 := lift_spec S (S.π.toFun (B.M.inv m))
      generalize lift_fix S ⟨S.π.toFun (B.M.inv m), _⟩ = f1
      generalize lift S (S.π.toFun (B.M.inv m)) = b1 at f1 hb1
      obtain ⟨k, hk⟩ := (S.exact (B.M.mul (B.M.inv b1) (B.M.inv m))).1 (by simp [hb1])
      refine ⟨k, fun g => ?_⟩
      rw [iota_eq S]
      simp [hk, e g]
  · rintro ⟨c, hc⟩
    rw [← hc]
    unfold delta0
    show Quot.mk _ (mapZ1 S.ι _) = Quot.mk _ _
    apply Quot.sound
    refine ⟨B.M.inv (lift S c.1), fun g => ?_⟩
    simp [mapZ1, trivZ1]

theorem p2e (S : ShortExactGGroup A B C) (y : H1 B) :
    mapH1 S.π y = baseH1 C ↔ ∃ x : H1 A, mapH1 S.ι x = y := by
  induction y using Quot.ind with
  | mk w =>
  constructor
  · intro h
    have h' : Cohom1 C (mapZ1 S.π w) (trivZ1 C) := (q1_eq C _ _).1 h
    obtain ⟨m, hm⟩ := h'
    have hb := lift_spec S m
    generalize lift S m = b at hb
    have hw : ∀ g, S.π.toFun ((conjZ1 B w b).1 g) = C.M.one := by
      intro g
      have := hm g
      simp only [mapZ1, trivZ1] at this
      simp [conjZ1, hb, this]
    refine ⟨Quot.mk _ (pullZ1 S _ hw), ?_⟩
    show Quot.mk _ (mapZ1 S.ι (pullZ1 S _ hw)) = Quot.mk _ w
    rw [map_pull]
    exact (Quot.sound (cohom_conj B w b)).symm
  · rintro ⟨x, hx⟩
    rw [← hx]
    induction x using Quot.ind with
    | mk a =>
    show Quot.mk _ (mapZ1 S.π (mapZ1 S.ι a)) = Quot.mk _ (trivZ1 C)
    congr 1
    exact z1_ext _ _ (fun g => by simp [mapZ1, trivZ1])

end P2

/-! Pillar 3 -/

noncomputable def acg (M : Grp) (hc : ∀ x y : M.G, M.mul x y = M.mul y x) : AddCommGroup M.G where
  add := M.mul
  zero := M.one
  neg := M.inv
  add_assoc := M.mul_assoc
  zero_add := M.one_mul
  add_zero := M.mul_one
  neg_add_cancel := M.inv_mul_cancel
  add_comm := hc
  nsmul := fun n x => Nat.rec (motive := fun _ => M.G) M.one (fun _ acc => M.mul acc x) n
  zsmul := fun z x => Int.rec (motive := fun _ => M.G)
    (fun n => Nat.rec (motive := fun _ => M.G) M.one (fun _ acc => M.mul acc x) n)
    (fun n => M.inv (Nat.rec (motive := fun _ => M.G) M.one (fun _ acc => M.mul acc x) (n + 1))) z
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl

theorem ab_symm (M : Grp) (hc : ∀ x y : M.G, M.mul x y = M.mul y x) (a b c f : M.G) :
    f = M.mul (M.mul (M.inv a) (M.mul (M.inv b) c)) (M.mul (M.mul a (M.mul b (M.inv c))) f) := by
  let _ := acg M hc
  show f = (-a + (-b + c)) + ((a + (b + -c)) + f)
  abel

theorem ab_trans (M : Grp) (hc : ∀ x y : M.G, M.mul x y = M.mul y x) (a b c a' b' c' f : M.G) :
    M.mul (M.mul a' (M.mul b' (M.inv c'))) (M.mul (M.mul a (M.mul b (M.inv c))) f) =
      M.mul (M.mul (M.mul a a') (M.mul (M.mul b b') (M.mul (M.inv c') (M.inv c)))) f := by
  let _ := acg M hc
  show (a' + (b' + -c')) + ((a + (b + -c)) + f) = ((a + a') + ((b + b') + (-c' + -c))) + f
  abel

theorem comm_solve (M : Grp) (hc : ∀ x y : M.G, M.mul x y = M.mul y x) (a b x f : M.G)
    (h : M.one = M.mul (M.mul a (M.mul b (M.inv x))) f) : x = M.mul f (M.mul a b) := by
  let _ := acg M hc
  change (0 : M.G) = (a + (b + -x)) + f at h
  change x = f + (a + b)
  calc x = x + 0 := (add_zero x).symm
    _ = x + ((a + (b + -x)) + f) := by rw [← h]
    _ = f + (a + b) := by abel

theorem cohom2_equiv {G : Grp} (A : GGroup G) (hc : ∀ x y : A.M.G, A.M.mul x y = A.M.mul y x) :
    Equivalence (Cohom2 A) where
  refl f := ⟨fun _ => A.M.one, fun g h => by simp⟩
  symm := by
    rintro f1 f2 ⟨u, hu⟩
    refine ⟨fun g => A.M.inv (u g), fun g h => ?_⟩
    beta_reduce
    rw [hu g h, a_inv, g_inv_inv]
    exact ab_symm A.M hc _ _ _ _
  trans := by
    rintro f1 f2 f3 ⟨u, hu⟩ ⟨v, hv⟩
    refine ⟨fun g => A.M.mul (u g) (v g), fun g h => ?_⟩
    beta_reduce
    rw [hv g h, hu g h, a_op, g_inv_mul_rev]
    exact ab_trans A.M hc _ _ _ _ _ _ _

theorem q2_eq {G : Grp} (A : GGroup G) (hc : ∀ x y : A.M.G, A.M.mul x y = A.M.mul y x)
    (a b : Z2 A) : Quot.mk (Cohom2 A) a = Quot.mk (Cohom2 A) b ↔ Cohom2 A a b :=
  ⟨fun h => (Equivalence.eqvGen_iff (cohom2_equiv A hc)).1 (Quot.eqvGen_exact h), Quot.sound⟩

section P3
variable {G : Grp} {A B C : GGroup G}

noncomputable def outZ (q : H1 C) : Z1 C := Quot.out q

def mk2 (f : Z2 A) : H2 A := Quot.mk _ f

theorem outZ_eq (q : H1 C) : Quot.mk (Cohom1 C) (outZ q) = q := Quot.out_eq q

theorem cen_left (S : ShortExactGGroup A B C) (hcen : IsCentralExt S) (a : A.M.G) (y z : B.M.G) :
    B.M.mul (S.ι.toFun a) (B.M.mul y z) = B.M.mul y (B.M.mul (S.ι.toFun a) z) := by
  rw [← g_assoc, hcen, g_assoc]

theorem A_comm (S : ShortExactGGroup A B C) (hcen : IsCentralExt S) (x y : A.M.G) :
    A.M.mul x y = A.M.mul y x := by
  rw [iota_eq S, h_mul, h_mul]
  exact hcen x _

noncomputable def Fz (S : ShortExactGGroup A B C) (z : Z1 C) (g h : G.G) : B.M.G :=
  B.M.mul (lift S (z.1 g)) (B.M.mul (B.act g (lift S (z.1 h))) (B.M.inv (lift S (z.1 (G.mul g h)))))

theorem Fz_def (S : ShortExactGGroup A B C) (z : Z1 C) (g h : G.G) : Fz S z g h =
    B.M.mul (lift S (z.1 g)) (B.M.mul (B.act g (lift S (z.1 h))) (B.M.inv (lift S (z.1 (G.mul g h))))) :=
  rfl

theorem pi_Fz (S : ShortExactGGroup A B C) (z : Z1 C) (g h : G.G) :
    S.π.toFun (Fz S z g h) = C.M.one := by
  simp [Fz, lift_spec, z.2 g h]

noncomputable def fz (S : ShortExactGGroup A B C) (hcen : IsCentralExt S) (z : Z1 C) : Z2 A :=
  ⟨fun g h => pre S (Fz S z g h), fun g h k => by
    rw [A_comm S hcen (pre S (Fz S z (G.mul g h) k)), iota_eq S, h_mul, h_mul,
      pre_spec S (Fz S z g (G.mul h k)) (pi_Fz S z _ _), pre_spec S (Fz S z g h) (pi_Fz S z _ _),
      pre_spec S (Fz S z (G.mul g h) k) (pi_Fz S z _ _), Fz_def S z g (G.mul h k),
      cen_left S hcen, h_act, pre_spec S (Fz S z h k) (pi_Fz S z _ _)]
    simp [Fz_def]⟩

theorem iota_fz (S : ShortExactGGroup A B C) (hcen : IsCentralExt S) (z : Z1 C) (g h : G.G) :
    S.ι.toFun ((fz S hcen z).1 g h) = Fz S z g h := pre_spec S _ (pi_Fz S z g h)

theorem pillar3 (S : ShortExactGGroup A B C) (hcen : IsCentralExt S) :
    ∃ δ1 : H1 C → H2 A, ∀ z : H1 C, δ1 z = baseH2 A ↔ ∃ y : H1 B, mapH1 S.π y = z := by
  classical
  refine ⟨fun q => if ∃ y, mapH1 S.π y = q then baseH2 A else mk2 (fz S hcen (outZ q)),
    fun q => ?_⟩
  beta_reduce
  by_cases hq : ∃ y, mapH1 S.π y = q
  · rw [if_pos hq]
    exact ⟨fun _ => hq, fun _ => rfl⟩
  · rw [if_neg hq]
    refine ⟨fun h => ?_, fun h => absurd h hq⟩
    exfalso
    apply hq
    have hc := A_comm S hcen
    obtain ⟨u, hu⟩ := (q2_eq A hc _ _).1 h
    have hx : ∀ g h, u (G.mul g h) =
        A.M.mul ((fz S hcen (outZ q)).1 g h) (A.M.mul (u g) (A.act g (u h))) :=
      fun g h => comm_solve A.M hc _ _ _ _ (hu g h)
    let y : Z1 B := ⟨fun g => B.M.mul (lift S ((outZ q).1 g)) (S.ι.toFun (u g)), fun g h => by
      show B.M.mul (lift S ((outZ q).1 (G.mul g h))) (S.ι.toFun (u (G.mul g h))) =
        B.M.mul (B.M.mul (lift S ((outZ q).1 g)) (S.ι.toFun (u g)))
          (B.act g (B.M.mul (lift S ((outZ q).1 h)) (S.ι.toFun (u h))))
      rw [hx g h, h_mul, ← g_assoc, ← hcen _ (lift S ((outZ q).1 (G.mul g h))), g_assoc, iota_fz,
        Fz_def]
      simp only [g_assoc, a_op]
      rw [cen_left S hcen (u g)]
      simp⟩
    refine ⟨Quot.mk _ y, ?_⟩
    show Quot.mk _ (mapZ1 S.π y) = q
    have : mapZ1 S.π y = (outZ q) := z1_ext _ _ (fun g => by simp [mapZ1, y, lift_spec])
    rw [this]
    exact outZ_eq q

end P3

end Q421357

theorem OMA.solution : type_of% @OMA.S_mo_421357.main :=
  ⟨Q421357.pillar1,
   fun _ _ _ _ S => ⟨Q421357.delta0 S, Q421357.p2a S, Q421357.p2b S, Q421357.p2c S,
     Q421357.p2d S, Q421357.p2e S⟩,
   fun _ _ _ _ S hcen => Q421357.pillar3 S hcen,
   Q421357.pillar4⟩
