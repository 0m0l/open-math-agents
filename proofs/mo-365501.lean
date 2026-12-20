import OMAStatements.S_mo_365501
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

open OMA.S_mo_365501

namespace OMA.P_mo_365501

section GG
variable {G A : Type} [Group G] [Group A]

theorem gact_one (ga : GGroup G A) (g : G) : ga.act g 1 = 1 :=
  (MonoidHom.mk' (ga.act g) (ga.act_mul g)).map_one

theorem gact_inv (ga : GGroup G A) (g : G) (a : A) : ga.act g a⁻¹ = (ga.act g a)⁻¹ :=
  (MonoidHom.mk' (ga.act g) (ga.act_mul g)).map_inv a

end GG

section P1
variable {E G : Type} [Group E] [Group G] {p : E →* G}

def secToZ1 (s₀ s : SectionObj p) : NonAbelianZ1 (sectionGGroup s₀) :=
  ⟨fun g => ⟨s.1 g * (s₀.1 g)⁻¹, by rw [map_mul, map_inv, s.2, s₀.2, mul_inv_cancel]⟩,
   fun g h => by
    apply Subtype.ext
    show s.1 (g * h) * (s₀.1 (g * h))⁻¹ =
      s.1 g * (s₀.1 g)⁻¹ * (s₀.1 g * (s.1 h * (s₀.1 h)⁻¹) * (s₀.1 g)⁻¹)
    rw [map_mul, map_mul]; group⟩

theorem z1_one (s₀ : SectionObj p) (c : NonAbelianZ1 (sectionGGroup s₀)) : c.1 1 = 1 := by
  have h := c.2 1 1
  rw [one_mul, (sectionGGroup s₀).one_act] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

def z1ToSec (s₀ : SectionObj p) (c : NonAbelianZ1 (sectionGGroup s₀)) : SectionObj p :=
  ⟨{ toFun := fun g => (c.1 g).1 * s₀.1 g
     map_one' := by
       show (c.1 1).1 * s₀.1 1 = 1
       rw [z1_one s₀ c, map_one]; exact mul_one _
     map_mul' := fun g h => by
       show (c.1 (g * h)).1 * s₀.1 (g * h) = (c.1 g).1 * s₀.1 g * ((c.1 h).1 * s₀.1 h)
       rw [c.2 g h]
       show (c.1 g).1 * (s₀.1 g * (c.1 h).1 * (s₀.1 g)⁻¹) * s₀.1 (g * h) = _
       rw [map_mul]; group },
   fun g => by
     show p ((c.1 g).1 * s₀.1 g) = g
     rw [map_mul, (c.1 g).2, s₀.2, one_mul]⟩

theorem rel_iff (s₀ s₁ s₂ : SectionObj p) :
    Nonempty (SectionHom s₁ s₂) ↔
      NonAbelianH1Rel (sectionGGroup s₀) (secToZ1 s₀ s₁) (secToZ1 s₀ s₂) := by
  constructor
  · rintro ⟨⟨a, ha⟩⟩
    refine ⟨a, fun g => Subtype.ext ?_⟩
    show s₂.1 g * (s₀.1 g)⁻¹ = a.1 * (s₁.1 g * (s₀.1 g)⁻¹) * (s₀.1 g * a.1 * (s₀.1 g)⁻¹)⁻¹
    rw [← ha g]; group
  · rintro ⟨a, ha⟩
    refine ⟨⟨a, fun g => ?_⟩⟩
    have h := congrArg Subtype.val (ha g)
    change s₂.1 g * (s₀.1 g)⁻¹ =
      a.1 * (s₁.1 g * (s₀.1 g)⁻¹) * (s₀.1 g * a.1 * (s₀.1 g)⁻¹)⁻¹ at h
    calc a.1 * s₁.1 g * a.1⁻¹
        = a.1 * (s₁.1 g * (s₀.1 g)⁻¹) * (s₀.1 g * a.1 * (s₀.1 g)⁻¹)⁻¹ * s₀.1 g := by group
      _ = s₂.1 g := by rw [← h]; group

def secEquiv (s₀ : SectionObj p) : SectionObj p ≃ NonAbelianZ1 (sectionGGroup s₀) where
  toFun := secToZ1 s₀
  invFun := z1ToSec s₀
  left_inv s := by
    apply Subtype.ext; apply MonoidHom.ext; intro g
    show s.1 g * (s₀.1 g)⁻¹ * s₀.1 g = s.1 g
    group
  right_inv c := by
    apply Subtype.ext; funext g; apply Subtype.ext
    show (c.1 g).1 * s₀.1 g * (s₀.1 g)⁻¹ = (c.1 g).1
    group

def pi0Equiv (s₀ : SectionObj p) : SectionPi0 p ≃ NonAbelianH1 (sectionGGroup s₀) :=
  Quotient.congr (secEquiv s₀) (fun a b => rel_iff s₀ a b)

theorem pi0Equiv_base (s₀ : SectionObj p) :
    pi0Equiv s₀ (Quotient.mk (sectionPi0Setoid p) s₀) = nonAbelianH1Base (sectionGGroup s₀) := by
  unfold nonAbelianH1Base
  show Quotient.mk _ (secToZ1 s₀ s₀) = _
  apply congrArg (Quotient.mk _)
  apply Subtype.ext; funext g; apply Subtype.ext
  show s₀.1 g * (s₀.1 g)⁻¹ = 1
  exact mul_inv_cancel _

def autEquiv (s₀ : SectionObj p) : SectionAut s₀ ≃* NonAbelianH0 (sectionGGroup s₀) where
  toFun x := ⟨x.1, fun g => Subtype.ext (by
    show s₀.1 g * x.1.1 * (s₀.1 g)⁻¹ = x.1.1
    have hx : x.1.1 * s₀.1 g * x.1.1⁻¹ = s₀.1 g := x.2 g
    calc s₀.1 g * x.1.1 * (s₀.1 g)⁻¹
        = (x.1.1 * s₀.1 g * x.1.1⁻¹) * x.1.1 * (s₀.1 g)⁻¹ := by rw [hx]
      _ = x.1.1 := by group)⟩
  invFun y := ⟨y.1, fun g => by
    have hy : s₀.1 g * y.1.1 * (s₀.1 g)⁻¹ = y.1.1 := congrArg Subtype.val (y.2 g)
    calc y.1.1 * s₀.1 g * y.1.1⁻¹
        = (s₀.1 g * y.1.1 * (s₀.1 g)⁻¹) * s₀.1 g * y.1.1⁻¹ := by rw [hy]
      _ = s₀.1 g := by group⟩
  left_inv x := rfl
  right_inv y := rfl
  map_mul' x y := rfl

end P1

section P2
variable {G A : Type} [Group G] [AddCommGroup A]

theorem altSum_eq : ∀ {m : ℕ} (u : Fin m → A),
    altSum u = ∑ j : Fin m, ((-1 : ℤ) ^ (j : ℕ)) • u j
  | 0, u => by simp [altSum]
  | m + 1, u => by
      rw [altSum, altSum_eq (fun i => u i.succ), Fin.sum_univ_succ]
      simp [pow_succ, Finset.sum_neg_distrib, sub_eq_add_neg]

def rho (M : GModule G A) : Representation ℤ G A where
  toFun g := (AddMonoidHom.mk' (M.smul g) (M.smul_add g)).toIntLinearMap
  map_one' := by ext a; exact M.one_smul a
  map_mul' g h := by ext a; exact M.mul_smul g h a

theorem merge_eq {n : ℕ} (k : Fin n) (j : Fin (n + 1)) (h : k.val = j.val)
    (g : Fin (n + 1) → G) : mergeTuple k g = Fin.contractNth j (· * ·) g := by
  funext i
  unfold mergeTuple Fin.contractNth
  rw [← h]
  split_ifs with h1 h2
  · rfl
  · congr 1 <;> apply congrArg g <;> apply Fin.ext <;> simp [h2]
  · rfl

theorem cob_eq (M : GModule G A) (n : ℕ) (f : Cochain G A n) :
    coboundary M f = (inhomogeneousCochains.d (Rep.of (rho M)) n).hom f := by
  funext g
  rw [inhomogeneousCochains.d_hom_apply]
  show altSum (faceTerm M f g) = _
  rw [altSum_eq, Fin.sum_univ_succ]
  congr 1
  · simp only [Fin.val_zero, pow_zero, one_smul]
    rfl
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.val_succ]
    congr 1
    unfold faceTerm
    rw [dif_neg (by simp)]
    split_ifs with hjn
    · congr 1
      apply merge_eq
      simp
    · congr 1
      funext i
      rw [Fin.contractNth_apply_of_lt]
      · rfl
      · have := i.isLt
        simp only [Fin.val_succ] at hjn
        omega

theorem dd (M : GModule G A) (n : ℕ) (f : Cochain G A n) :
    coboundary M (coboundary M f) = 0 := by
  rw [cob_eq, cob_eq]
  have h := groupCohomology.inhomogeneousCochains.d_comp_d n (Rep.of (rho M))
  have h2 := congrArg (fun φ => ModuleCat.Hom.hom φ f) h
  simpa using h2

theorem shiftEquiv (M : GModule G A) (n k : ℕ) :
    Nonempty (SpectrumPi M (n + 1) (k + 1) ≃+ SpectrumPi M n k) := by
  cases k with
  | zero => exact ⟨AddEquiv.refl _⟩
  | succ k => exact ⟨AddEquiv.refl _⟩

theorem base0 (M : GModule G A) : Nonempty (SpectrumPi M 0 0 ≃+ GroupCohomology M 0) := by
  refine ⟨{ toEquiv := Quotient.congr (Equiv.refl _) (fun a b => ?_),
            map_add' := fun x y => Quotient.inductionOn₂ x y fun a b => rfl }⟩
  show (∃ z : SpecChain G A 0 1, specCycleVal a - specCycleVal b = specBoundaryHom M 0 0 z) ↔ a = b
  constructor
  · rintro ⟨z, hz⟩
    exact Subtype.ext (sub_eq_zero.mp hz)
  · intro h
    exact ⟨PUnit.unit, by rw [h, sub_self]; rfl⟩

theorem baseS (M : GModule G A) (m : ℕ) :
    Nonempty (SpectrumPi M (m + 1) 0 ≃+ GroupCohomology M (m + 1)) :=
  ⟨{ toEquiv := Quotient.congr (Equiv.refl _) (fun a b => Iff.rfl),
     map_add' := fun x y => Quotient.inductionOn₂ x y fun a b => rfl }⟩

theorem cohomEquiv (M : GModule G A) (i j : ℕ) :
    Nonempty (SpectrumPi M (i + j) j ≃+ GroupCohomology M i) := by
  induction j with
  | zero =>
    cases i with
    | zero => exact base0 M
    | succ m => exact baseS M m
  | succ j ih =>
    obtain ⟨e⟩ := ih
    obtain ⟨e'⟩ := shiftEquiv M (i + j) j
    exact ⟨e'.trans e⟩

end P2

section P3
variable {G M N : Type} [Group G] [Group M] [Group N] (cm : GCrossedModule G M N)

theorem nAct_one (n : N) : cm.nAct n 1 = 1 :=
  (MonoidHom.mk' (cm.nAct n) (cm.nAct_mul n)).map_one

theorem nAct_inv (n : N) (m : M) : cm.nAct n m⁻¹ = (cm.nAct n m)⁻¹ :=
  (MonoidHom.mk' (cm.nAct n) (cm.nAct_mul n)).map_inv m

theorem cent {z : M} (hz : cm.bdry z = 1) (m : M) : z * m = m * z := by
  have hp := cm.peiffer z m
  rw [hz, cm.one_nAct] at hp
  calc z * m = z * m * z⁻¹ * z := by group
    _ = m * z := by rw [← hp]

def h0inst : CommGroup (CrossedH0 cm) where
  mul x y := ⟨x.1 * y.1, by rw [map_mul, x.2.1, y.2.1, mul_one],
    fun g => by rw [cm.actM.act_mul, x.2.2 g, y.2.2 g]⟩
  one := ⟨1, map_one _, fun g => gact_one _ g⟩
  inv x := ⟨x.1⁻¹, by rw [map_inv, x.2.1, inv_one], fun g => by rw [gact_inv, x.2.2 g]⟩
  mul_assoc x y z := Subtype.ext (mul_assoc x.1 y.1 z.1)
  one_mul x := Subtype.ext (one_mul x.1)
  mul_one x := Subtype.ext (mul_one x.1)
  inv_mul_cancel x := Subtype.ext (inv_mul_cancel x.1)
  mul_comm x y := Subtype.ext (cent cm x.2.1 y.1)

theorem rel1_iff (x y : Crossed1Cocycle cm) :
    Crossed1Rel cm x y ↔ ∃ m : M, x.1.1 = cm.bdry m * y.1.1 ∧
      ∀ g, x.1.2 g = m * y.1.2 g * (cm.actM.act g m)⁻¹ := by
  unfold Crossed1Rel
  simp only [← cm.bdry_equiv, cm.peiffer, mul_assoc, inv_mul_cancel_left]

theorem eqv1 : Equivalence (Crossed1Rel cm) where
  refl x := (rel1_iff cm x x).2 ⟨1, by rw [map_one, one_mul],
    fun g => by rw [gact_one, inv_one, one_mul, mul_one]⟩
  symm {x y} h := by
    obtain ⟨m, h1, h2⟩ := (rel1_iff cm x y).1 h
    exact (rel1_iff cm y x).2 ⟨m⁻¹, by rw [h1, map_inv, inv_mul_cancel_left],
      fun g => by rw [h2 g, gact_inv, inv_inv]; group⟩
  trans {x y z} h h' := by
    obtain ⟨m, h1, h2⟩ := (rel1_iff cm x y).1 h
    obtain ⟨m', h1', h2'⟩ := (rel1_iff cm y z).1 h'
    exact (rel1_iff cm x z).2 ⟨m * m', by rw [h1, h1', map_mul, mul_assoc],
      fun g => by rw [h2 g, h2' g, cm.actM.act_mul]; group⟩

theorem conj_lem (x : Crossed1Cocycle cm) (g : G) (w : M) :
    x.1.2 g * cm.nAct (cm.actN.act g x.1.1) w = cm.nAct x.1.1 w * x.1.2 g := by
  have hp := cm.peiffer (x.1.2 g) (cm.nAct (cm.actN.act g x.1.1) w)
  rw [x.2.1 g, ← cm.mul_nAct, inv_mul_cancel_right] at hp
  rw [hp]; group

theorem mul_compat (x x' y y' : Crossed1Cocycle cm) (hx : Crossed1Rel cm x x')
    (hy : Crossed1Rel cm y y') : Crossed1Rel cm (crossed1Mul x y) (crossed1Mul x' y') := by
  obtain ⟨m, h1, h2⟩ := (rel1_iff cm _ _).1 hx
  obtain ⟨m', h1', h2'⟩ := (rel1_iff cm _ _).1 hy
  refine (rel1_iff cm _ _).2 ⟨m * cm.nAct x'.1.1 m', ?_, fun g => ?_⟩
  · show x.1.1 * y.1.1 = cm.bdry (m * cm.nAct x'.1.1 m') * (x'.1.1 * y'.1.1)
    rw [h1, h1', map_mul, cm.equivar]; group
  · show x.1.2 g * cm.nAct (cm.actN.act g x.1.1) (y.1.2 g) =
      m * cm.nAct x'.1.1 m' * (x'.1.2 g * cm.nAct (cm.actN.act g x'.1.1) (y'.1.2 g)) *
        (cm.actM.act g (m * cm.nAct x'.1.1 m'))⁻¹
    rw [h2 g, h2' g, h1, cm.actN.act_mul, ← cm.bdry_equiv, cm.mul_nAct, cm.peiffer,
      cm.nAct_mul, cm.nAct_mul, nAct_inv, cm.actM.act_mul, cm.nAct_equiv]
    have hc := conj_lem cm x' g m'
    calc _ = m * (x'.1.2 g * cm.nAct (cm.actN.act g x'.1.1) m') *
          cm.nAct (cm.actN.act g x'.1.1) (y'.1.2 g) *
          (cm.nAct (cm.actN.act g x'.1.1) (cm.actM.act g m'))⁻¹ * (cm.actM.act g m)⁻¹ := by
            group
      _ = _ := by rw [hc]; group

def xinv (x : Crossed1Cocycle cm) : Crossed1Cocycle cm :=
  ⟨(x.1.1⁻¹, fun g => cm.nAct (cm.actN.act g x.1.1)⁻¹ (x.1.2 g)⁻¹), fun g => by
    show cm.bdry (cm.nAct (cm.actN.act g x.1.1)⁻¹ (x.1.2 g)⁻¹) =
      x.1.1⁻¹ * (cm.actN.act g x.1.1⁻¹)⁻¹
    rw [cm.equivar, map_inv, x.2.1 g, gact_inv]; group,
   fun g h => by
    show cm.nAct (cm.actN.act (g * h) x.1.1)⁻¹ (x.1.2 (g * h))⁻¹ =
      cm.nAct (cm.actN.act g x.1.1)⁻¹ (x.1.2 g)⁻¹ *
        cm.actM.act g (cm.nAct (cm.actN.act h x.1.1)⁻¹ (x.1.2 h)⁻¹)
    have hb : cm.bdry (cm.actM.act g (x.1.2 h)) =
        cm.actN.act g x.1.1 * (cm.actN.act (g * h) x.1.1)⁻¹ := by
      rw [cm.bdry_equiv, x.2.1 h, cm.actN.act_mul, gact_inv, cm.actN.mul_act]
    have key : cm.nAct (cm.actN.act (g * h) x.1.1)⁻¹ (cm.actM.act g (x.1.2 h))⁻¹ *
          cm.nAct (cm.actN.act (g * h) x.1.1)⁻¹ (x.1.2 g)⁻¹ =
        cm.nAct (cm.actN.act g x.1.1)⁻¹ (x.1.2 g)⁻¹ *
          cm.nAct (cm.actN.act (g * h) x.1.1)⁻¹ (cm.actM.act g (x.1.2 h))⁻¹ := by
      have hp := cm.peiffer (cm.nAct (cm.actN.act (g * h) x.1.1)⁻¹ (cm.actM.act g (x.1.2 h))⁻¹)
        (cm.nAct (cm.actN.act (g * h) x.1.1)⁻¹ (x.1.2 g)⁻¹)
      rw [cm.equivar, map_inv, hb, ← cm.mul_nAct] at hp
      have e : (cm.actN.act (g * h) x.1.1)⁻¹ *
          (cm.actN.act g x.1.1 * (cm.actN.act (g * h) x.1.1)⁻¹)⁻¹ *
          ((cm.actN.act (g * h) x.1.1)⁻¹)⁻¹ * (cm.actN.act (g * h) x.1.1)⁻¹ =
          (cm.actN.act g x.1.1)⁻¹ := by group
      rw [e] at hp
      rw [hp]; group
    rw [x.2.2 g h, mul_inv_rev, cm.nAct_mul, cm.nAct_equiv, gact_inv cm.actN, gact_inv cm.actM,
      ← cm.actN.mul_act]
    exact key⟩

def one1 : Crossed1Cocycle cm :=
  ⟨(1, fun _ => 1), fun g => by simp [gact_one], fun g h => by simp [gact_one]⟩

theorem inv_mul1 (x : Crossed1Cocycle cm) : crossed1Mul (xinv cm x) x = one1 cm := by
  apply Subtype.ext; apply Prod.ext
  · show x.1.1⁻¹ * x.1.1 = 1; exact inv_mul_cancel _
  · funext g
    show cm.nAct (cm.actN.act g x.1.1)⁻¹ (x.1.2 g)⁻¹ * cm.nAct (cm.actN.act g x.1.1⁻¹) (x.1.2 g) = 1
    rw [gact_inv, ← cm.nAct_mul, inv_mul_cancel, nAct_one]

theorem assoc1 (x y z : Crossed1Cocycle cm) :
    crossed1Mul (crossed1Mul x y) z = crossed1Mul x (crossed1Mul y z) := by
  apply Subtype.ext; apply Prod.ext
  · show x.1.1 * y.1.1 * z.1.1 = x.1.1 * (y.1.1 * z.1.1); exact mul_assoc _ _ _
  · funext g
    show x.1.2 g * cm.nAct (cm.actN.act g x.1.1) (y.1.2 g) *
        cm.nAct (cm.actN.act g (x.1.1 * y.1.1)) (z.1.2 g) =
      x.1.2 g * cm.nAct (cm.actN.act g x.1.1) (y.1.2 g * cm.nAct (cm.actN.act g y.1.1) (z.1.2 g))
    rw [cm.actN.act_mul, cm.mul_nAct, cm.nAct_mul, mul_assoc]

theorem one_mul1 (x : Crossed1Cocycle cm) : crossed1Mul (one1 cm) x = x := by
  apply Subtype.ext; apply Prod.ext
  · show 1 * x.1.1 = x.1.1; exact one_mul _
  · funext g
    show 1 * cm.nAct (cm.actN.act g 1) (x.1.2 g) = x.1.2 g
    rw [gact_one, cm.one_nAct, one_mul]

theorem mul_one1 (x : Crossed1Cocycle cm) : crossed1Mul x (one1 cm) = x := by
  apply Subtype.ext; apply Prod.ext
  · show x.1.1 * 1 = x.1.1; exact mul_one _
  · funext g
    show x.1.2 g * cm.nAct (cm.actN.act g x.1.1) 1 = x.1.2 g
    rw [nAct_one, mul_one]

abbrev S1 : Setoid (Crossed1Cocycle cm) := Setoid.mk (Crossed1Rel cm) (eqv1 cm)

def mulQ : Quotient (S1 cm) → Quotient (S1 cm) → Quotient (S1 cm) :=
  Quotient.map₂ crossed1Mul (fun _ _ hx _ _ hy => mul_compat cm _ _ _ _ hx hy)

def oneQ : Quotient (S1 cm) := Quotient.mk _ (one1 cm)

theorem exists_invQ (q : Quotient (S1 cm)) : ∃ r, mulQ cm r q = oneQ cm :=
  Quotient.inductionOn q fun x =>
    ⟨Quotient.mk _ (xinv cm x), congrArg (Quotient.mk _) (inv_mul1 cm x)⟩

noncomputable def groupQ : Group (Quotient (S1 cm)) where
  mul := mulQ cm
  one := oneQ cm
  inv q := Classical.choose (exists_invQ cm q)
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun x y z =>
    congrArg (Quotient.mk _) (assoc1 cm x y z)
  one_mul a := Quotient.inductionOn a fun x => congrArg (Quotient.mk _) (one_mul1 cm x)
  mul_one a := Quotient.inductionOn a fun x => congrArg (Quotient.mk _) (mul_one1 cm x)
  inv_mul_cancel q := Classical.choose_spec (exists_invQ cm q)

def toH0 (hM : Subsingleton M) : Quotient (S1 cm) → NonAbelianH0 cm.actN :=
  Quotient.lift (fun x => ⟨x.1.1, fun g => by
      have h := x.2.1 g
      rw [show x.1.2 g = 1 from Subsingleton.elim _ _, map_one] at h
      exact (mul_inv_eq_one.mp h.symm).symm⟩)
    (fun a b h => by
      obtain ⟨m, h1, _⟩ := (rel1_iff cm a b).1 h
      apply Subtype.ext
      show a.1.1 = b.1.1
      rw [h1, show m = 1 from Subsingleton.elim _ _, map_one, one_mul])

theorem subM (hM : Subsingleton M) :
    Nonempty (@MulEquiv (Quotient (S1 cm)) (NonAbelianH0 cm.actN) (groupQ cm).toMul
      inferInstance) := by
  letI := groupQ cm
  exact ⟨{
    toFun := toH0 cm hM
    invFun := fun n => Quotient.mk _ ⟨(n.1, fun _ => 1), fun g => by
        show cm.bdry 1 = n.1 * (cm.actN.act g n.1)⁻¹
        rw [map_one, n.2 g, mul_inv_cancel], fun g h => by
        show (1 : M) = 1 * cm.actM.act g 1
        rw [gact_one, mul_one]⟩
    left_inv := fun q => Quotient.inductionOn q fun x =>
        congrArg (Quotient.mk _) (Subtype.ext (Prod.ext rfl (funext fun g => Subsingleton.elim _ _)))
    right_inv := fun n => rfl
    map_mul' := fun q r => Quotient.inductionOn₂ q r fun x y => rfl }⟩

def e1 (hN : Subsingleton N) : Crossed1Cocycle cm ≃ NonAbelianZ1 cm.actM where
  toFun x := ⟨x.1.2, x.2.2⟩
  invFun c := ⟨(1, c.1), fun g => Subsingleton.elim _ _, c.2⟩
  left_inv x := Subtype.ext (Prod.ext (Subsingleton.elim _ _) rfl)
  right_inv c := rfl

theorem subN (hN : Subsingleton N) :
    Nonempty (Quotient (S1 cm) ≃ NonAbelianH1 cm.actM) :=
  ⟨Quotient.congr (e1 cm hN) (fun a b => by
    show Crossed1Rel cm a b ↔ NonAbelianH1Rel cm.actM (e1 cm hN a) (e1 cm hN b)
    rw [rel1_iff]
    constructor
    · rintro ⟨m, _, h⟩
      refine ⟨m⁻¹, fun g => ?_⟩
      show b.1.2 g = m⁻¹ * a.1.2 g * (cm.actM.act g m⁻¹)⁻¹
      rw [h g, gact_inv, inv_inv]; group
    · rintro ⟨m, h⟩
      refine ⟨m⁻¹, Subsingleton.elim _ _, fun g => ?_⟩
      have h' : b.1.2 g = m * a.1.2 g * (cm.actM.act g m)⁻¹ := h g
      rw [h', gact_inv, inv_inv]; group)⟩

theorem eqv2 : Equivalence (Crossed2Rel cm) where
  refl x := ⟨fun _ => 1, fun g => by simp, fun g h => by simp [gact_one, nAct_one]⟩
  symm {x y} hxy := by
    obtain ⟨u, h1, h2⟩ := hxy
    refine ⟨fun g => (u g)⁻¹, fun g => ?_, fun g h => ?_⟩
    · dsimp only
      rw [h1 g, map_inv, inv_mul_cancel_left]
    · dsimp only
      rw [h2 g h, h1 g, cm.mul_nAct, cm.peiffer, gact_inv, nAct_inv]; group
  trans {x y z} hxy hyz := by
    obtain ⟨u, h1, h2⟩ := hxy
    obtain ⟨v, h1', h2'⟩ := hyz
    refine ⟨fun g => v g * u g, fun g => ?_, fun g h => ?_⟩
    · dsimp only
      rw [h1' g, h1 g, map_mul, mul_assoc]
    · dsimp only
      rw [h2' g h, h2 g h, h1 g, cm.mul_nAct, cm.peiffer, cm.actM.act_mul, cm.nAct_mul,
        mul_inv_rev]; group

theorem nonempty2 : Nonempty (Crossed2Cocycle cm) := by
  refine ⟨⟨(fun _ => 1, fun _ _ => 1), ?_⟩⟩
  unfold IsCrossed2Cocycle
  exact ⟨fun g h => by simp [gact_one], fun g h k => by simp [gact_one, nAct_one]⟩

theorem kext {x y : KerBdryAdd cm} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

variable (f : G → N) (c : G → G → M)

def phi (g : G) (m : M) : M := cm.nAct (f g) (cm.actM.act g m)

def Ob (g h k : G) : M := phi cm f g (c h k) * c g (h * k) * (c (g * h) k)⁻¹ * (c g h)⁻¹

theorem Ob_mem (hlift : ∀ g h : G, cm.bdry (c g h) * f (g * h) = f g * cm.actN.act g (f h)) (g h k : G) : cm.bdry (Ob cm f c g h k) = 1 :=
  (obstruction3 cm f c hlift ![g, h, k]).mem

theorem phi_mul (g : G) (a b : M) : phi cm f g (a * b) = phi cm f g a * phi cm f g b := by
  unfold phi; rw [cm.actM.act_mul, cm.nAct_mul]

theorem phi_inv (g : G) (a : M) : phi cm f g a⁻¹ = (phi cm f g a)⁻¹ := by
  unfold phi; rw [gact_inv, nAct_inv]

theorem phi_phi (hlift : ∀ g h : G, cm.bdry (c g h) * f (g * h) = f g * cm.actN.act g (f h)) (g h : G) (m : M) :
    phi cm f g (phi cm f h m) = c g h * phi cm f (g * h) m * (c g h)⁻¹ := by
  unfold phi
  rw [cm.nAct_equiv, ← cm.mul_nAct, ← cm.actM.mul_act, ← hlift g h, cm.mul_nAct, cm.peiffer]

theorem F1 (g h k : G) :
    phi cm f g (c h k) * c g (h * k) = Ob cm f c g h k * (c g h * c (g * h) k) := by
  unfold Ob; group

theorem Ct (hlift : ∀ g h : G, cm.bdry (c g h) * f (g * h) = f g * cm.actN.act g (f h)) (g h k : G) (m r : M) : m * (Ob cm f c g h k * r) = Ob cm f c g h k * (m * r) := by
  rw [← mul_assoc, ← cent cm (Ob_mem cm f c hlift g h k) m, mul_assoc]

theorem core (hlift : ∀ g h : G, cm.bdry (c g h) * f (g * h) = f g * cm.actN.act g (f h)) (g h k l : G) :
    phi cm f g (Ob cm f c h k l) * Ob cm f c g (h * k) l * Ob cm f c g h k =
      Ob cm f c g h (k * l) * Ob cm f c (g * h) k l := by
  have p1 : phi cm f g (phi cm f h (c k l)) * phi cm f g (c h (k * l)) * c g (h * (k * l)) =
      phi cm f g (Ob cm f c h k l) * Ob cm f c g (h * k) l * Ob cm f c g h k *
        (c g h * c (g * h) k * c (g * h * k) l) := by
    calc _ = phi cm f g (phi cm f h (c k l) * c h (k * l)) * c g (h * (k * l)) := by
            rw [phi_mul]
      _ = phi cm f g (Ob cm f c h k l) * phi cm f g (c h k) *
            (phi cm f g (c (h * k) l) * c g (h * k * l)) := by
            rw [F1 cm f c h k l, phi_mul, phi_mul, mul_assoc h k l]; simp only [mul_assoc]
      _ = phi cm f g (Ob cm f c h k l) * phi cm f g (c h k) *
            (Ob cm f c g (h * k) l * (c g (h * k) * c (g * (h * k)) l)) := by
            rw [F1 cm f c g (h * k) l]
      _ = phi cm f g (Ob cm f c h k l) * Ob cm f c g (h * k) l *
            (phi cm f g (c h k) * c g (h * k)) * c (g * (h * k)) l := by
            simp only [mul_assoc]; rw [Ct cm f c hlift g (h * k) l (phi cm f g (c h k))]
      _ = phi cm f g (Ob cm f c h k l) * Ob cm f c g (h * k) l *
            (Ob cm f c g h k * (c g h * c (g * h) k)) * c (g * (h * k)) l := by
            rw [F1 cm f c g h k]
      _ = _ := by rw [mul_assoc g h k]; simp only [mul_assoc]
  have p2 : phi cm f g (phi cm f h (c k l)) * phi cm f g (c h (k * l)) * c g (h * (k * l)) =
      Ob cm f c g h (k * l) * Ob cm f c (g * h) k l * (c g h * c (g * h) k * c (g * h * k) l) := by
    calc _ = c g h * phi cm f (g * h) (c k l) * (c g h)⁻¹ *
            (phi cm f g (c h (k * l)) * c g (h * (k * l))) := by
            rw [phi_phi cm f c hlift g h (c k l)]; simp only [mul_assoc]
      _ = c g h * phi cm f (g * h) (c k l) * (c g h)⁻¹ *
            (Ob cm f c g h (k * l) * (c g h * c (g * h) (k * l))) := by
            rw [F1 cm f c g h (k * l)]
      _ = Ob cm f c g h (k * l) * (c g h * (phi cm f (g * h) (c k l) * c (g * h) (k * l))) := by
            simp only [mul_assoc]
            rw [Ct cm f c hlift g h (k * l) (c g h)⁻¹, inv_mul_cancel_left,
              Ct cm f c hlift g h (k * l) (phi cm f (g * h) (c k l)),
              Ct cm f c hlift g h (k * l) (c g h)]
      _ = Ob cm f c g h (k * l) *
            (c g h * (Ob cm f c (g * h) k l * (c (g * h) k * c (g * h * k) l))) := by
            rw [F1 cm f c (g * h) k l]
      _ = _ := by rw [Ct cm f c hlift (g * h) k l (c g h)]; simp only [mul_assoc]
  exact mul_right_cancel (p1.symm.trans p2)

theorem dO (hlift : ∀ g h : G, cm.bdry (c g h) * f (g * h) = f g * cm.actN.act g (f h)) : coboundary (twistedKerGModule cm f c hlift) (obstruction3 cm f c hlift) = 0 := by
  funext t
  have key : (twistedKerGModule cm f c hlift).smul (t 0)
        (obstruction3 cm f c hlift (fun i => t i.succ)) +
        obstruction3 cm f c hlift (mergeTuple 1 t) +
        obstruction3 cm f c hlift (fun i => t (Fin.castSucc i)) =
      obstruction3 cm f c hlift (mergeTuple 2 t) + obstruction3 cm f c hlift (mergeTuple 0 t) :=
    kext cm (core cm f c hlift (t 0) (t 1) (t 2) (t 3))
  have hab : ∀ a b c d e : KerBdryAdd cm, a + c + e = d + b →
      a - (b - (c - (d - (e - 0)))) = 0 := by
    intro a b c d e h
    have : a = d + b - c - e := by rw [← h]; abel
    rw [this]; abel
  exact hab _ _ _ _ _ key

theorem keyIff (hlift : ∀ g h : G, cm.bdry (c g h) * f (g * h) = f g * cm.actN.act g (f h)) (β : G → G → M) (hβ : ∀ x y, cm.bdry (β x y) = 1) (g h k : G) :
    phi cm f g (β h k * c h k) * (β g (h * k) * c g (h * k)) =
        β g h * c g h * (β (g * h) k * c (g * h) k) ↔
      Ob cm f c g h k * phi cm f g (β h k) * β g (h * k) = β g h * β (g * h) k := by
  have e1 : phi cm f g (β h k * c h k) * (β g (h * k) * c g (h * k)) =
      (Ob cm f c g h k * phi cm f g (β h k) * β g (h * k)) * (c g h * c (g * h) k) := by
    rw [phi_mul, mul_assoc (phi cm f g (β h k)) (phi cm f g (c h k)),
      ← mul_assoc (phi cm f g (c h k)), ← cent cm (hβ g (h * k)) (phi cm f g (c h k)),
      mul_assoc (β g (h * k)), F1 cm f c g h k, Ct cm f c hlift g h k (β g (h * k)),
      Ct cm f c hlift g h k (phi cm f g (β h k))]
    simp only [mul_assoc]
  have e2 : β g h * c g h * (β (g * h) k * c (g * h) k) =
      (β g h * β (g * h) k) * (c g h * c (g * h) k) := by
    rw [mul_assoc (β g h) (c g h), ← mul_assoc (c g h) (β (g * h) k),
      ← cent cm (hβ (g * h) k) (c g h)]
    simp only [mul_assoc]
  rw [e1, e2]
  exact mul_left_inj _

theorem liftIff (hlift : ∀ g h : G, cm.bdry (c g h) * f (g * h) = f g * cm.actN.act g (f h)) : (∃ c' : G → G → M, IsCrossed2Cocycle cm f c') ↔
    ∃ a : Cochain G (KerBdryAdd cm) 2,
      obstruction3 cm f c hlift = coboundary (twistedKerGModule cm f c hlift) a := by
  constructor
  · rintro ⟨c', hc1, hc2⟩
    obtain ⟨β, hβc, hβ⟩ : ∃ β : G → G → M, (∀ x y, c' x y = β x y * c x y) ∧
        ∀ x y, cm.bdry (β x y) = 1 :=
      ⟨fun x y => c' x y * (c x y)⁻¹, fun x y => (inv_mul_cancel_right _ _).symm,
        fun x y => by
          show cm.bdry (c' x y * (c x y)⁻¹) = 1
          have h1 := hc1 x y
          rw [← hlift x y] at h1
          have h2 := mul_right_cancel h1
          rw [map_mul, map_inv, h2, mul_inv_cancel]⟩
    let b : Cochain G (KerBdryAdd cm) 2 := fun t => ⟨β (t 0) (t 1), hβ _ _⟩
    refine ⟨-b, ?_⟩
    funext t
    have hneg : coboundary (twistedKerGModule cm f c hlift) (-b) =
        -(coboundary (twistedKerGModule cm f c hlift) b) :=
      (coboundaryHom (twistedKerGModule cm f c hlift) 2).map_neg b
    rw [hneg, Pi.neg_apply]
    apply eq_neg_of_add_eq_zero_left
    have hk := (keyIff cm f c hlift β hβ (t 0) (t 1) (t 2)).mp (by
      have := hc2 (t 0) (t 1) (t 2)
      simp only [hβc] at this
      exact this)
    have key : obstruction3 cm f c hlift t +
        (twistedKerGModule cm f c hlift).smul (t 0) (b (fun i => t i.succ)) +
        b (mergeTuple 1 t) = b (fun i => t (Fin.castSucc i)) + b (mergeTuple 0 t) :=
      kext cm hk
    have hab : ∀ o P S Q R : KerBdryAdd cm, o + P + Q = R + S →
        o + (P - (S - (Q - (R - 0)))) = 0 := by
      intro o P S Q R h
      have : o = R + S - P - Q := by rw [← h]; abel
      rw [this]; abel
    exact hab _ _ _ _ _ key
  · rintro ⟨a, ha⟩
    let β : G → G → M := fun x y => (a ![x, y]).val⁻¹
    have hβ : ∀ x y, cm.bdry (β x y) = 1 := fun x y => by
      show cm.bdry ((a ![x, y]).val⁻¹) = 1
      rw [map_inv, (a ![x, y]).mem, inv_one]
    refine ⟨fun x y => β x y * c x y, ?_⟩
    unfold IsCrossed2Cocycle
    refine ⟨fun g h => ?_, fun g h k => ?_⟩
    · show cm.bdry (β g h * c g h) * f (g * h) = f g * cm.actN.act g (f h)
      rw [map_mul, hβ, one_mul, hlift]
    · show phi cm f g (β h k * c h k) * (β g (h * k) * c g (h * k)) =
        β g h * c g h * (β (g * h) k * c (g * h) k)
      refine (keyIff cm f c hlift β hβ g h k).mpr ?_
      have ht1 : (fun i => (![g, h, k] : Fin 3 → G) i.succ) = ![h, k] := by
        funext i; fin_cases i <;> rfl
      have ht2 : mergeTuple 0 (![g, h, k] : Fin 3 → G) = ![g * h, k] := by
        funext i; fin_cases i <;> rfl
      have ht3 : mergeTuple 1 (![g, h, k] : Fin 3 → G) = ![g, h * k] := by
        funext i; fin_cases i <;> rfl
      have ht4 : (fun i => (![g, h, k] : Fin 3 → G) (Fin.castSucc i)) = ![g, h] := by
        funext i; fin_cases i <;> rfl
      have hd : obstruction3 cm f c hlift ![g, h, k] =
          (twistedKerGModule cm f c hlift).smul g (a ![h, k]) -
            (a ![g * h, k] - (a ![g, h * k] - (a ![g, h] - 0))) := by
        rw [congrFun ha ![g, h, k]]
        show (twistedKerGModule cm f c hlift).smul ((![g, h, k] : Fin 3 → G) 0)
            (a (fun i => (![g, h, k] : Fin 3 → G) i.succ)) -
          (a (mergeTuple 0 ![g, h, k]) - (a (mergeTuple 1 ![g, h, k]) -
            (a (fun i => (![g, h, k] : Fin 3 → G) (Fin.castSucc i)) - 0))) = _
        rw [ht1, ht2, ht3, ht4]; rfl
      have hab : ∀ o P S Q R : KerBdryAdd cm, o = P - (S - (Q - (R - 0))) →
          o + -P + -Q = -R + -S := by
        intro o P S Q R h; rw [h]; abel
      have key := congrArg KerBdryAdd.val (hab _ _ _ _ _ hd)
      show Ob cm f c g h k * phi cm f g ((a ![h, k]).val⁻¹) * (a ![g, h * k]).val⁻¹ =
        (a ![g, h]).val⁻¹ * (a ![g * h, k]).val⁻¹
      rw [phi_inv]
      exact key

end P3

end OMA.P_mo_365501

theorem OMA.solution : type_of% @OMA.S_mo_365501.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro E G _ _ p s₀
    exact ⟨⟨OMA.P_mo_365501.autEquiv s₀⟩, OMA.P_mo_365501.pi0Equiv s₀,
      OMA.P_mo_365501.pi0Equiv_base s₀⟩
  · intro G A _ _ M
    refine ⟨fun n f => OMA.P_mo_365501.dd M n f, fun n k => OMA.P_mo_365501.shiftEquiv M n k,
      fun n i hi => ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [Nat.add_sub_cancel_left]
    exact OMA.P_mo_365501.cohomEquiv M i j
  · intro G M N _ _ _ cm
    refine ⟨⟨OMA.P_mo_365501.h0inst cm, fun x y => rfl⟩,
      ⟨OMA.P_mo_365501.eqv1 cm, OMA.P_mo_365501.groupQ cm, fun x y => rfl,
        OMA.P_mo_365501.subM cm, OMA.P_mo_365501.subN cm⟩,
      ⟨OMA.P_mo_365501.eqv2 cm, OMA.P_mo_365501.nonempty2 cm⟩, ?_⟩
    intro f c hlift T
    exact ⟨OMA.P_mo_365501.dO cm f c hlift, OMA.P_mo_365501.liftIff cm f c hlift⟩
