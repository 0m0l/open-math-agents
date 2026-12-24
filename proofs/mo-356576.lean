import OMAStatements.S_mo_356576
import Mathlib

-- Credit: @pankajarm

open OMA.S_mo_356576

namespace OMA.X211k

variable {C : Site}

def IsSieve {U : C.Obj} (R : ∀ V, C.Hom V U → Prop) : Prop :=
  ∀ V W (f : C.Hom V U) (g : C.Hom W V), R V f → R W (C.comp f g)

theorem cov_all {U : C.Obj} {R : ∀ V, C.Hom V U → Prop} (h : ∀ V f, R V f) : C.Cov U R := by
  have : R = fun _ _ => True := by
    funext V f
    exact propext ⟨fun _ => trivial, fun _ => h V f⟩
  rw [this]
  exact C.cov_max U

theorem cov_end {U V : C.Obj} {T : ∀ W, C.Hom W U → Prop} (hT : IsSieve T) (F : C.Hom V U)
    (h : T V F) : C.Cov V (fun W g => T W (C.comp F g)) :=
  cov_all (fun W g => hT V W F g h)

theorem cov_step {U V : C.Obj} {T : ∀ W, C.Hom W U → Prop} (F : C.Hom V U)
    (S : ∀ W, C.Hom W V → Prop) (hS : C.Cov V S)
    (h : ∀ W (g : C.Hom W V), S W g → C.Cov W (fun Z k => T Z (C.comp (C.comp F g) k))) :
    C.Cov V (fun W g => T W (C.comp F g)) := by
  apply C.cov_trans S _ hS
  intro W g hg
  have := h W g hg
  simp only [C.comp_assoc] at this
  exact this

theorem cov_start {U : C.Obj} {T : ∀ W, C.Hom W U → Prop}
    (h : C.Cov U (fun W g => T W (C.comp (C.id U) g))) : C.Cov U T := by
  simp only [C.id_comp] at h
  exact h

theorem sieve_surj {P Q : PSh C} (α : PShHom P Q) {U : C.Obj} (y : Q.val U) :
    IsSieve (fun V (h : C.Hom V U) => ∃ x, α.app V x = Q.res h y) := by
  rintro V W f g ⟨x, hx⟩
  exact ⟨P.res g x, by rw [α.nat, hx, Q.res_comp]⟩

theorem sieve_eq (P : PSh C) {U : C.Obj} (x₁ x₂ : P.val U) :
    IsSieve (fun V (h : C.Hom V U) => P.res h x₁ = P.res h x₂) := by
  intro V W f g hx
  rw [P.res_comp, P.res_comp, hx]

theorem sieve_fsurj {P Q : PSh C} {G : GrpBundle C P} {H : GrpBundle C Q} {φ : PShHom P Q}
    (α : GrpBundleHom G H φ) {U : C.Obj} (x : P.val U) (b : H.toPSh.val U) :
    IsSieve (fun V (h : C.Hom V U) => ∃ a, G.base.app V a = P.res h x ∧
      α.toPShHom.app V a = H.toPSh.res h b) := by
  rintro V W f g ⟨a, ha1, ha2⟩
  exact ⟨G.toPSh.res g a, by rw [G.base.nat, ha1, P.res_comp],
    by rw [α.toPShHom.nat, ha2, H.toPSh.res_comp]⟩

theorem sec_loc {X Y : HomotopyData C} (f : HomotopyHom X Y) (hf : SecWeakEquiv f) :
    LocWeakEquiv f := by
  obtain ⟨⟨hs, hi⟩, hk⟩ := hf
  refine ⟨⟨fun U y => cov_all (fun V g => hs V _), fun U x₁ x₂ h => ?_⟩, fun k => ⟨?_, ?_⟩⟩
  · have := hi U x₁ x₂ h
    subst this
    exact cov_all (fun _ _ => rfl)
  · intro U x b hb
    apply cov_all
    intro V g
    apply (hk k).1
    rw [(Y.pi k).base.nat, hb, f.f0.nat]
  · intro U a₁ a₂ hb ha
    have := (hk k).2 U a₁ a₂ hb ha
    subst this
    exact cov_all (fun _ _ => rfl)


theorem comp_loc {X Y Z : HomotopyData C} (g : HomotopyHom Y Z) (f : HomotopyHom X Y)
    (hg : LocWeakEquiv g) (hf : LocWeakEquiv f) : LocWeakEquiv (HomotopyHom.comp g f) := by
  obtain ⟨⟨gs, gi⟩, gk⟩ := hg
  obtain ⟨⟨fs, fi⟩, fk⟩ := hf
  refine ⟨⟨fun U y => ?_, fun U x₁ x₂ h => ?_⟩, fun k => ⟨fun U x b hb => ?_, fun U a₁ a₂ hb ha => ?_⟩⟩
  · refine C.cov_trans _ _ (gs U y) ?_
    rintro V h ⟨x', hx'⟩
    refine C.cov_trans _ _ (fs V x') ?_
    rintro W k ⟨x, hx⟩
    apply cov_all
    intro Q l
    rw [← C.comp_assoc]
    refine sieve_surj (HomotopyHom.comp g f).f0 y W Q (C.comp h k) l ⟨x, ?_⟩
    show g.f0.app W (f.f0.app W x) = _
    rw [hx, g.f0.nat, hx', ← Z.pi0.res_comp]
  · refine C.cov_trans _ _ (gi U _ _ h) ?_
    intro V h hh
    rw [← f.f0.nat, ← f.f0.nat] at hh
    refine C.cov_trans _ _ (fi V _ _ hh) ?_
    intro W k hk
    apply cov_all
    intro Q l
    rw [← C.comp_assoc]
    refine sieve_eq X.pi0 x₁ x₂ W Q (C.comp h k) l ?_
    beta_reduce
    rw [X.pi0.res_comp, X.pi0.res_comp]
    exact hk
  · refine C.cov_trans _ _ ((gk k).1 U (f.f0.app U x) b hb) ?_
    rintro V h ⟨a', ha'1, ha'2⟩
    rw [← f.f0.nat] at ha'1
    refine C.cov_trans _ _ ((fk k).1 V _ a' ha'1) ?_
    rintro W l ⟨a, ha1, ha2⟩
    apply cov_all
    intro Q m
    rw [← C.comp_assoc]
    refine sieve_fsurj ((HomotopyHom.comp g f).fn k) x b W Q (C.comp h l) m ⟨a, ?_, ?_⟩
    · rw [ha1, ← X.pi0.res_comp]
    · show (g.fn k).toPShHom.app W ((f.fn k).toPShHom.app W a) = _
      rw [ha2, (g.fn k).toPShHom.nat, ha'2, ← (Z.pi k).toPSh.res_comp]
  · have hb' : (Y.pi k).base.app U ((f.fn k).toPShHom.app U a₁) =
        (Y.pi k).base.app U ((f.fn k).toPShHom.app U a₂) := by
      rw [(f.fn k).comm_base, (f.fn k).comm_base, hb]
    refine C.cov_trans _ _ ((gk k).2 U _ _ hb' ha) ?_
    intro V h hh
    rw [← (f.fn k).toPShHom.nat, ← (f.fn k).toPShHom.nat] at hh
    have hb2 : (X.pi k).base.app V ((X.pi k).toPSh.res h a₁) =
        (X.pi k).base.app V ((X.pi k).toPSh.res h a₂) := by
      rw [(X.pi k).base.nat, (X.pi k).base.nat, hb]
    refine C.cov_trans _ _ ((fk k).2 V _ _ hb2 hh) ?_
    intro W l hl
    apply cov_all
    intro Q m
    rw [← C.comp_assoc]
    refine sieve_eq (X.pi k).toPSh a₁ a₂ W Q (C.comp h l) m ?_
    beta_reduce
    rw [(X.pi k).toPSh.res_comp, (X.pi k).toPSh.res_comp]
    exact hl

end OMA.X211k

namespace OMA.X211k

def termPSh (C : Site) : PSh C where
  val _ := Unit
  res _ x := x
  res_id _ _ := rfl
  res_comp _ _ _ := rfl

def trivBundle {C : Site} (P : PSh C) : GrpBundle C P where
  toPSh := P
  base := PShHom.id P
  one _ x := x
  mul _ a _ := a
  inv _ a := a
  base_one _ _ := rfl
  base_mul _ _ _ _ := rfl
  base_inv _ _ := rfl
  mul_assoc _ _ _ _ _ _ := rfl
  one_mul _ _ := rfl
  mul_one _ _ := rfl
  mul_left_inv _ _ := rfl
  mul_right_inv _ _ := rfl
  res_one _ _ := rfl
  res_mul _ _ _ _ := rfl
  res_inv _ _ := rfl

def trivHD {C : Site} (P : PSh C) (pt : ∀ U, P.val U)
    (hpt : ∀ {U V} (f : C.Hom V U), P.res f (pt U) = pt V) : HomotopyData C where
  pi0 := P
  pt0 := pt
  res_pt0 := hpt
  pi _ := trivBundle P

def trivBHom {C : Site} {P Q : PSh C} (φ : PShHom P Q) :
    GrpBundleHom (trivBundle P) (trivBundle Q) φ where
  toPShHom := φ
  comm_base _ _ := rfl
  map_one _ _ := rfl
  map_mul _ _ _ _ := rfl
  map_inv _ _ := rfl

def trivHom {C : Site} {P Q : PSh C} {pt : ∀ U, P.val U}
    {hpt : ∀ {U V} (f : C.Hom V U), P.res f (pt U) = pt V}
    {qt : ∀ U, Q.val U} {hqt : ∀ {U V} (f : C.Hom V U), Q.res f (qt U) = qt V}
    (φ : PShHom P Q) (hφ : ∀ U, φ.app U (pt U) = qt U) :
    HomotopyHom (trivHD P pt hpt) (trivHD Q qt hqt) where
  f0 := φ
  map_pt0 := hφ
  fn _ := trivBHom φ

def toTerm {C : Site} (P : PSh C) : PShHom P (termPSh C) where
  app _ _ := ()
  nat _ _ := rfl

abbrev termHD (C : Site) : HomotopyData C :=
  trivHD (termPSh C) (fun _ => ()) (fun _ => rfl)

def trivI {C : Site} (P : PSh C) (pt : ∀ U, P.val U)
    (hpt : ∀ {U V} (f : C.Hom V U), P.res f (pt U) = pt V) :
    HomotopyHom (trivHD P pt hpt) (trivHD P pt hpt) :=
  trivHom (hpt := hpt) (hqt := hpt) (PShHom.id P) (fun _ => rfl)

def trivP {C : Site} (P : PSh C) (pt : ∀ U, P.val U)
    (hpt : ∀ {U V} (f : C.Hom V U), P.res f (pt U) = pt V) :
    HomotopyHom (trivHD P pt hpt) (termHD C) :=
  trivHom (hpt := hpt) (hqt := fun _ => rfl) (toTerm P) (fun _ => rfl)

def trivIdT (C : Site) : HomotopyHom (termHD C) (termHD C) :=
  trivHom (hpt := fun _ => rfl) (hqt := fun _ => rfl) (PShHom.id (termPSh C)) (fun _ => rfl)

def trivSeq {C : Site} (P : PSh C) (pt : ∀ U, P.val U)
    (hpt : ∀ {U V} (f : C.Hom V U), P.res f (pt U) = pt V) :
    KanFibSeq (trivHD P pt hpt) (trivHD P pt hpt) (termHD C) where
  i := trivI P pt hpt
  p := trivP P pt hpt
  p_comp_i_f0 _ _ := rfl
  conn _ _ x _ _ := x
  conn_base _ _ _ _ _ := rfl
  conn_nat := by intros; rfl
  conn_one := by intros; rfl
  conn_mul := by intros; rfl
  conn_inv := by intros; rfl
  exact_F := by
    intro k U a
    exact ⟨fun _ => ⟨(), rfl, rfl⟩, fun _ => rfl⟩
  exact_E := by
    intro k U x e he
    exact ⟨fun _ => ⟨x, rfl, he.symm⟩, fun _ => rfl⟩
  exact_B := by
    intro k U x b hb
    constructor
    · intro _
      exact ⟨x, rfl, Subsingleton.elim (α := Unit) _ _⟩
    · intro _
      rfl
  act _ _ _ x := x
  act_nat := by intros; rfl
  im_eq_ker := by
    intro U e
    exact ⟨fun _ => ⟨e, rfl⟩, fun _ => rfl⟩
  same_im_iff_orbit := by
    intro U x₁ x₂
    exact ⟨fun h => ⟨(), rfl, h⟩, fun ⟨_, _, h⟩ => h⟩
  stab_eq_im := by
    intro U x γ hγ
    constructor
    · intro _
      have hu : ∀ u : Unit, u = γ := fun u => Subsingleton.elim u γ
      exact ⟨x, rfl, hu _⟩
    · intro _
      rfl

def trivSeqMap {C : Site} (P : PSh C) (pt : ∀ U, P.val U)
    (hpt : ∀ {U V} (f : C.Hom V U), P.res f (pt U) = pt V) :
    KanFibSeqMap (trivSeq P pt hpt) (trivSeq (termPSh C) (fun _ => ()) (fun _ => rfl)) where
  f := trivP P pt hpt
  g := trivP P pt hpt
  h := trivIdT C
  comm_i_f0 := by intros; rfl
  comm_p_f0 := by intros; rfl
  comm_i_fn := by intros; rfl
  comm_p_fn := by intros; rfl
  comm_conn := by intros; rfl
  comm_act := by intros; rfl

def bigPSh : PSh pairSite where
  val U := {b : Bool // b = true → U.val = 2}
  res {U V} _ x := ⟨if V.val = 2 then x.val else false, by
    intro h
    split_ifs at h with h'
    · exact h'⟩
  res_id U x := by
    apply Subtype.ext
    show (if U.val = 2 then x.val else false) = x.val
    split_ifs with h
    · rfl
    · cases hx : x.val
      · rfl
      · exact absurd (x.2 hx) h
  res_comp {U V W} f g x := by
    apply Subtype.ext
    show (if W.val = 2 then x.val else false) =
      (if W.val = 2 then (if V.val = 2 then x.val else false) else false)
    split_ifs with h1 h2
    · rfl
    · exfalso
      rcases g.down with h | h
      · subst h; exact h2 h1
      · subst h; exact h2 rfl
    · rfl

theorem loc_triv {C : Site} {P Q : PSh C} {pt : ∀ U, P.val U}
    {hpt : ∀ {U V} (f : C.Hom V U), P.res f (pt U) = pt V}
    {qt : ∀ U, Q.val U} {hqt : ∀ {U V} (f : C.Hom V U), Q.res f (qt U) = qt V}
    (φ : PShHom P Q) (hφ : ∀ U, φ.app U (pt U) = qt U) (hb : LocBij φ) :
    LocWeakEquiv (trivHom (hpt := hpt) (hqt := hqt) φ hφ) := by
  refine ⟨hb, fun k => ⟨fun U x b hb' => ?_, fun U a₁ a₂ h _ => ?_⟩⟩
  · apply cov_all
    intro V f
    refine ⟨P.res f x, rfl, ?_⟩
    exact (φ.nat f x).trans (congrArg (Q.res f) hb'.symm)
  · have : a₁ = a₂ := h
    subst this
    exact cov_all (fun _ _ => rfl)

theorem part4 :
    ∃ (F₁ E₁ B₁ F₂ E₂ B₂ : HomotopyData pairSite)
       (S₁ : KanFibSeq F₁ E₁ B₁) (S₂ : KanFibSeq F₂ E₂ B₂)
       (M : KanFibSeqMap S₁ S₂),
       LocWeakEquiv M.g ∧ LocWeakEquiv M.h ∧ LocWeakEquiv M.f ∧ ¬SecWeakEquiv M.g := by
  have hpt : ∀ {U V} (f : pairSite.Hom V U), bigPSh.res f ⟨false, by simp⟩ = ⟨false, by simp⟩ := by
    intro U V f
    apply Subtype.ext
    show (if V.val = 2 then false else false) = false
    split_ifs <;> rfl
  let M := trivSeqMap bigPSh (fun _ => ⟨false, by simp⟩) hpt
  have hbij : LocBij (toTerm bigPSh) := by
    refine ⟨fun U y => cov_all (fun V f => ⟨⟨false, by simp⟩, rfl⟩), fun U x₁ x₂ _ => ?_⟩
    by_cases hU : U = ⟨2, by omega⟩
    · subst hU
      simp only [pairSite, ↓reduceDIte]
      constructor <;> apply Subtype.ext <;> rfl
    · simp only [pairSite]
      split_ifs with h
      · exact absurd h hU
      have hU' : U.val ≠ 2 := fun h => hU (Fin.ext h)
      apply Subtype.ext
      show (if U.val = 2 then x₁.val else false) = (if U.val = 2 then x₂.val else false)
      rw [if_neg hU', if_neg hU']
  refine ⟨_, _, _, _, _, _, _, _, M, loc_triv _ _ hbij, ?_, loc_triv _ _ hbij, ?_⟩
  · exact sec_loc _ ⟨⟨fun U y => ⟨y, rfl⟩, fun U x₁ x₂ h => h⟩,
      fun k => ⟨fun U x b hb => ⟨x, rfl, hb.symm⟩, fun U a₁ a₂ h _ => h⟩⟩
  · rintro ⟨⟨_, hi⟩, _⟩
    have := hi ⟨2, by omega⟩ ⟨true, fun _ => rfl⟩ ⟨false, by simp⟩ rfl
    exact absurd (congrArg Subtype.val this) (by decide)

end OMA.X211k

namespace OMA.X211k

variable {C : Site}

theorem gb_cancel {P : PSh C} (G : GrpBundle C P) {U : C.Obj} (a b : G.toPSh.val U)
    (h : G.base.app U a = G.base.app U b) : G.mul U (G.mul U a (G.inv U b)) b = a := by
  rw [G.mul_assoc U a (G.inv U b) b (by rw [G.base_inv, h]) (by rw [G.base_inv]),
    G.mul_left_inv, ← h, G.mul_one]

theorem gb_one_mul {P : PSh C} (G : GrpBundle C P) {U : C.Obj} (a : G.toPSh.val U) (x : P.val U)
    (h : G.base.app U a = x) : G.mul U (G.one U x) a = a := by
  rw [← h, G.one_mul]

theorem gb_mul_inv {P Q : PSh C} {G : GrpBundle C P} {H : GrpBundle C Q} {φ : PShHom P Q}
    (α : GrpBundleHom G H φ) {U : C.Obj} (a b : G.toPSh.val U)
    (h : G.base.app U a = G.base.app U b) :
    α.toPShHom.app U (G.mul U a (G.inv U b)) =
      H.mul U (α.toPShHom.app U a) (H.inv U (α.toPShHom.app U b)) := by
  rw [α.map_mul U a _ (by rw [G.base_inv, h]), α.map_inv]

theorem res_eq_of_div {P : PSh C} (G : GrpBundle C P) {U V : C.Obj} (f : C.Hom V U)
    (a a' : G.toPSh.val U) (h : G.base.app U a = G.base.app U a')
    (hd : G.toPSh.res f (G.mul U a (G.inv U a')) = G.one V (P.res f (G.base.app U a))) :
    G.toPSh.res f a = G.toPSh.res f a' := by
  have e1 : G.toPSh.res f a = G.mul V (G.toPSh.res f (G.mul U a (G.inv U a'))) (G.toPSh.res f a') := by
    rw [← G.res_mul f _ _ (by rw [G.base_mul U _ _ (by rw [G.base_inv, h]), h]), gb_cancel G a a' h]
  rw [e1, hd, gb_one_mul G _ _ (by rw [G.base.nat, h])]

/-- Local five lemma, surjectivity half. -/
theorem five_surj {P Q : PSh C} {φ : PShHom P Q}
      {A₂ A₃ A₄ A₅ : GrpBundle C P} {B₂ B₃ B₄ B₅ : GrpBundle C Q}
      (f₂ : GrpBundleHom A₂ A₃ (PShHom.id P))
      (f₃ : GrpBundleHom A₃ A₄ (PShHom.id P)) (f₄ : GrpBundleHom A₄ A₅ (PShHom.id P))
      (g₂ : GrpBundleHom B₂ B₃ (PShHom.id Q))
      (g₃ : GrpBundleHom B₃ B₄ (PShHom.id Q)) (g₄ : GrpBundleHom B₄ B₅ (PShHom.id Q))
      (α₂ : GrpBundleHom A₂ B₂ φ)
      (α₃ : GrpBundleHom A₃ B₃ φ) (α₄ : GrpBundleHom A₄ B₄ φ)
      (α₅ : GrpBundleHom A₅ B₅ φ)
      (eA4 : ExactAt f₃ f₄) (eB3 : ExactAt g₂ g₃) (eB4 : ExactAt g₃ g₄)
      (c2 : ∀ U a, α₃.toPShHom.app U (f₂.toPShHom.app U a) = g₂.toPShHom.app U (α₂.toPShHom.app U a))
      (c3 : ∀ U a, α₄.toPShHom.app U (f₃.toPShHom.app U a) = g₃.toPShHom.app U (α₃.toPShHom.app U a))
      (c4 : ∀ U a, α₅.toPShHom.app U (f₄.toPShHom.app U a) = g₄.toPShHom.app U (α₄.toPShHom.app U a))
      (h2 : FibLocSurj α₂) (h4 : FibLocSurj α₄) (h5 : FibLocInj α₅) :
      FibLocSurj α₃ := by
  intro U x b3 hb3
  have hb4 : B₄.base.app U (g₃.toPShHom.app U b3) = φ.app U x := by
    rw [g₃.comm_base]; exact hb3
  refine C.cov_trans _ _ (h4 U x _ hb4) ?_
  rintro V f ⟨a4, ha4b, ha4⟩
  -- step 2
  have hg4 : g₄.toPShHom.app U (g₃.toPShHom.app U b3) =
      B₅.one U (B₄.base.app U (g₃.toPShHom.app U b3)) :=
    (eB4 U _).mpr ⟨b3, by rw [g₃.comm_base]; rfl, rfl⟩
  have e5 : α₅.toPShHom.app V (f₄.toPShHom.app V a4) =
      α₅.toPShHom.app V (A₅.one V (P.res f x)) := by
    rw [c4, ha4, g₄.toPShHom.nat, hg4, hb4, B₅.res_one, α₅.map_one, φ.nat]
  have hb5 : A₅.base.app V (f₄.toPShHom.app V a4) = A₅.base.app V (A₅.one V (P.res f x)) := by
    rw [f₄.comm_base, A₅.base_one]; exact ha4b
  refine C.cov_trans _ _ (h5 V _ _ hb5 e5) ?_
  intro W g hg
  rw [A₅.res_one, ← f₄.toPShHom.nat] at hg
  have hbase4 : A₄.base.app W (A₄.toPSh.res g a4) = P.res g (P.res f x) := by
    rw [A₄.base.nat, ha4b]
  obtain ⟨a3, ha3b, ha3⟩ := (eA4 W (A₄.toPSh.res g a4)).mp (by rw [hg, hbase4])
  -- step 3
  set y := B₃.toPSh.res g (B₃.toPSh.res f b3) with hy
  have hyb : B₃.base.app W y = φ.app W (P.res g (P.res f x)) := by
    rw [hy, B₃.base.nat, B₃.base.nat, hb3, φ.nat, φ.nat]
  have hzb : B₃.base.app W (α₃.toPShHom.app W a3) = φ.app W (P.res g (P.res f x)) := by
    rw [α₃.comm_base, ha3b, hbase4]
  have hyz : B₃.base.app W y = B₃.base.app W (α₃.toPShHom.app W a3) := by rw [hyb, hzb]
  set c := B₃.mul W y (B₃.inv W (α₃.toPShHom.app W a3)) with hc
  have hcb : B₃.base.app W c = φ.app W (P.res g (P.res f x)) := by
    rw [hc, B₃.base_mul _ _ _ (by rw [B₃.base_inv, hyz]), hyb]
  have hg3z : g₃.toPShHom.app W (α₃.toPShHom.app W a3) = g₃.toPShHom.app W y := by
    rw [← c3, ha3, α₄.toPShHom.nat, ha4, hy, g₃.toPShHom.nat, g₃.toPShHom.nat]
  have hg3c : g₃.toPShHom.app W c = B₄.one W (B₃.base.app W c) := by
    rw [hc, gb_mul_inv g₃ _ _ hyz, hg3z, B₄.mul_right_inv, g₃.comm_base,
      B₃.base_mul _ _ _ (by rw [B₃.base_inv, hyz])]
    rfl
  obtain ⟨b2, hb2b, hb2⟩ := (eB3 W c).mp hg3c
  -- step 4
  have hb2b' : B₂.base.app W b2 = φ.app W (P.res g (P.res f x)) := by
    rw [hb2b, hcb]
  refine C.cov_trans _ _ (h2 W _ b2 hb2b') ?_
  rintro Z h ⟨a2, ha2b, ha2⟩
  apply cov_all
  intro Q' l
  rw [← C.comp_assoc, ← C.comp_assoc]
  have hbr : A₃.base.app Z (A₃.toPSh.res h a3) = P.res h (P.res g (P.res f x)) := by
    rw [A₃.base.nat, ha3b, hbase4]
  have hbf : A₃.base.app Z (f₂.toPShHom.app Z a2) = P.res h (P.res g (P.res f x)) := by
    rw [f₂.comm_base]; exact ha2b
  refine sieve_fsurj α₃ x b3 Z Q' (C.comp (C.comp f g) h) l
    ⟨A₃.mul Z (f₂.toPShHom.app Z a2) (A₃.toPSh.res h a3), ?_, ?_⟩
  · rw [A₃.base_mul _ _ _ (by rw [hbf, hbr]), hbf, P.res_comp, P.res_comp]
  · rw [α₃.map_mul _ _ _ (by rw [hbf, hbr]), c2, ha2, g₂.toPShHom.nat, hb2, α₃.toPShHom.nat,
      ← B₃.res_mul _ _ _ (by rw [hcb, hzb]), hc, gb_cancel B₃ _ _ hyz, hy,
      B₃.toPSh.res_comp, B₃.toPSh.res_comp]

end OMA.X211k

namespace OMA.X211k

variable {C : Site}

theorem five_inj {P Q : PSh C} {φ : PShHom P Q}
      {A₁ A₂ A₃ A₄ : GrpBundle C P} {B₁ B₂ B₃ B₄ : GrpBundle C Q}
      (f₁ : GrpBundleHom A₁ A₂ (PShHom.id P)) (f₂ : GrpBundleHom A₂ A₃ (PShHom.id P))
      (f₃ : GrpBundleHom A₃ A₄ (PShHom.id P))
      (g₁ : GrpBundleHom B₁ B₂ (PShHom.id Q)) (g₂ : GrpBundleHom B₂ B₃ (PShHom.id Q))
      (g₃ : GrpBundleHom B₃ B₄ (PShHom.id Q))
      (α₁ : GrpBundleHom A₁ B₁ φ) (α₂ : GrpBundleHom A₂ B₂ φ)
      (α₃ : GrpBundleHom A₃ B₃ φ) (α₄ : GrpBundleHom A₄ B₄ φ)
      (eA2 : ExactAt f₁ f₂) (eA3 : ExactAt f₂ f₃) (eB2 : ExactAt g₁ g₂)
      (c1 : ∀ U a, α₂.toPShHom.app U (f₁.toPShHom.app U a) = g₁.toPShHom.app U (α₁.toPShHom.app U a))
      (c2 : ∀ U a, α₃.toPShHom.app U (f₂.toPShHom.app U a) = g₂.toPShHom.app U (α₂.toPShHom.app U a))
      (c3 : ∀ U a, α₄.toPShHom.app U (f₃.toPShHom.app U a) = g₃.toPShHom.app U (α₃.toPShHom.app U a))
      (h1 : FibLocSurj α₁) (h2 : FibLocInj α₂) (h4 : FibLocInj α₄) :
      FibLocInj α₃ := by
  intro U a a' hb ha
  obtain ⟨x, hxa⟩ : ∃ x, A₃.base.app U a = x := ⟨_, rfl⟩
  have hxa' : A₃.base.app U a' = x := hb ▸ hxa
  obtain ⟨d, hd⟩ : ∃ d, d = A₃.mul U a (A₃.inv U a') := ⟨_, rfl⟩
  have hdb : A₃.base.app U d = x := by
    rw [hd, A₃.base_mul _ _ _ (by rw [A₃.base_inv, hb]), hxa]
  have hαd : α₃.toPShHom.app U d = B₃.one U (φ.app U x) := by
    rw [hd, gb_mul_inv α₃ _ _ hb, ha, B₃.mul_right_inv, α₃.comm_base, hxa']
  have e4 : α₄.toPShHom.app U (f₃.toPShHom.app U d) = α₄.toPShHom.app U (A₄.one U x) := by
    rw [c3, hαd, g₃.map_one, α₄.map_one]
    rfl
  have hb4 : A₄.base.app U (f₃.toPShHom.app U d) = A₄.base.app U (A₄.one U x) := by
    rw [f₃.comm_base, A₄.base_one]; exact hdb
  -- target as res of d
  suffices key : C.Cov U (fun V f => A₃.toPSh.res f d = A₃.one V (P.res f x)) by
    refine C.cov_trans _ _ key ?_
    intro V f hf
    apply cov_all
    intro W g
    rw [A₃.toPSh.res_comp, A₃.toPSh.res_comp]
    congr 1
    refine res_eq_of_div A₃ f a a' hb ?_
    rw [← hd, hf, hxa]
  refine C.cov_trans _ _ (h4 U _ _ hb4 e4) ?_
  intro V f hf
  rw [A₄.res_one, ← f₃.toPShHom.nat] at hf
  have hrdb : A₃.base.app V (A₃.toPSh.res f d) = P.res f x := by rw [A₃.base.nat, hdb]
  obtain ⟨a2, ha2b, ha2⟩ := (eA3 V (A₃.toPSh.res f d)).mp (by rw [hf, hrdb])
  have hα2 : g₂.toPShHom.app V (α₂.toPShHom.app V a2) =
      B₃.one V (B₂.base.app V (α₂.toPShHom.app V a2)) := by
    rw [← c2, ha2, α₃.toPShHom.nat, hαd, B₃.res_one, α₂.comm_base, ha2b, hrdb, φ.nat]
  obtain ⟨b1, hb1b, hb1⟩ := (eB2 V _).mp hα2
  have hb1b' : B₁.base.app V b1 = φ.app V (A₂.base.app V a2) := by
    rw [hb1b, α₂.comm_base]
  refine C.cov_trans _ _ (h1 V _ b1 hb1b') ?_
  rintro W g ⟨a1, ha1b, ha1⟩
  have e2 : α₂.toPShHom.app W (f₁.toPShHom.app W a1) =
      α₂.toPShHom.app W (A₂.toPSh.res g a2) := by
    rw [c1, ha1, g₁.toPShHom.nat, hb1, α₂.toPShHom.nat]
  have hb2 : A₂.base.app W (f₁.toPShHom.app W a1) = A₂.base.app W (A₂.toPSh.res g a2) := by
    rw [f₁.comm_base, A₂.base.nat]; exact ha1b
  refine C.cov_trans _ _ (h2 W _ _ hb2 e2) ?_
  intro Z h hh
  apply cov_all
  intro Q' l
  rw [← C.comp_assoc, ← C.comp_assoc]
  have hz : A₃.toPSh.res h (A₃.toPSh.res g (A₃.toPSh.res f d)) =
      A₃.one Z (P.res h (P.res g (P.res f x))) := by
    have := (eA2 Z (A₂.toPSh.res h (f₁.toPShHom.app W a1))).mpr
      ⟨A₁.toPSh.res h a1, by rw [A₂.base.nat, f₁.comm_base, A₁.base.nat]; rfl, f₁.toPShHom.nat h a1⟩
    rw [hh, f₂.toPShHom.nat, f₂.toPShHom.nat, ha2, A₂.base.nat, A₂.base.nat, ha2b, hrdb] at this
    exact this
  beta_reduce
  rw [A₃.toPSh.res_comp, A₃.toPSh.res_comp, A₃.toPSh.res_comp, hz, A₃.res_one, P.res_comp,
    P.res_comp, P.res_comp]

end OMA.X211k

namespace OMA.X211k

variable {C : Site}

theorem conn_congr {F E B : HomotopyData C} (S : KanFibSeq F E B) {k : Nat} {U : C.Obj}
    {x x' : F.pi0.val U} {b b' : (B.pi (k + 1)).toPSh.val U}
    (hb : (B.pi (k + 1)).base.app U b = B.pt0 U) (hb' : (B.pi (k + 1)).base.app U b' = B.pt0 U)
    (hx : x = x') (hbb : b = b') : S.conn k U x b hb = S.conn k U x' b' hb' := by
  subst hx; subst hbb; rfl

theorem act_congr {F E B : HomotopyData C} (S : KanFibSeq F E B) {U : C.Obj}
    {x x' : F.pi0.val U} {γ γ' : (B.pi 0).toPSh.val U}
    (hγ : (B.pi 0).base.app U γ = B.pt0 U) (hγ' : (B.pi 0).base.app U γ' = B.pt0 U)
    (hx : x = x') (hgg : γ = γ') : S.act U γ hγ x = S.act U γ' hγ' x' := by
  subst hx; subst hgg; rfl

theorem fk_surj {F₁ E₁ B₁ F₂ E₂ B₂ : HomotopyData C}
    {S₁ : KanFibSeq F₁ E₁ B₁} {S₂ : KanFibSeq F₂ E₂ B₂} (M : KanFibSeqMap S₁ S₂)
    (hg : LocWeakEquiv M.g) (hh : LocWeakEquiv M.h) (k : Nat) :
    FibLocSurj (M.f.fn k) := by
  intro U x b hb
  -- step 1
  have he2b : (E₂.pi k).base.app U ((S₂.i.fn k).toPShHom.app U b) =
      M.g.f0.app U (S₁.i.f0.app U x) := by
    rw [(S₂.i.fn k).comm_base, hb, M.comm_i_f0]
  refine C.cov_trans _ _ ((hg.2 k).1 U _ _ he2b) ?_
  rintro V f ⟨e1, he1b, he1⟩
  -- step 2
  have hp2 : (S₂.p.fn k).toPShHom.app U ((S₂.i.fn k).toPShHom.app U b) =
      (B₂.pi k).one U (B₂.pt0 U) :=
    (S₂.exact_E k U _ _ (by rw [(S₂.i.fn k).comm_base])).mpr ⟨b, rfl, rfl⟩
  have he1b' : (E₁.pi k).base.app V e1 = S₁.i.f0.app V (F₁.pi0.res f x) := by
    rw [he1b, S₁.i.f0.nat]
  have hpe1b : (B₁.pi k).base.app V ((S₁.p.fn k).toPShHom.app V e1) = B₁.pt0 V := by
    rw [(S₁.p.fn k).comm_base, he1b', S₁.p_comp_i_f0]
  have e5 : (M.h.fn k).toPShHom.app V ((S₁.p.fn k).toPShHom.app V e1) =
      (M.h.fn k).toPShHom.app V ((B₁.pi k).one V (B₁.pt0 V)) := by
    rw [M.comm_p_fn, he1, (S₂.p.fn k).toPShHom.nat, hp2, (B₂.pi k).res_one, B₂.res_pt0,
      (M.h.fn k).map_one, M.h.map_pt0]
  refine C.cov_trans _ _ ((hh.2 k).2 V _ _ (by rw [hpe1b, (B₁.pi k).base_one]) e5) ?_
  intro W g hg'
  rw [(B₁.pi k).res_one, B₁.res_pt0, ← (S₁.p.fn k).toPShHom.nat] at hg'
  have hre1b : (E₁.pi k).base.app W ((E₁.pi k).toPSh.res g e1) =
      S₁.i.f0.app W (F₁.pi0.res g (F₁.pi0.res f x)) := by
    rw [(E₁.pi k).base.nat, he1b', ← S₁.i.f0.nat]
  obtain ⟨a, hab, ha⟩ := (S₁.exact_E k W _ _ hre1b).mp hg'
  -- step 3
  obtain ⟨y, hy⟩ : ∃ y, y = (F₂.pi k).toPSh.res g ((F₂.pi k).toPSh.res f b) := ⟨_, rfl⟩
  have hyb : (F₂.pi k).base.app W y = M.f.f0.app W (F₁.pi0.res g (F₁.pi0.res f x)) := by
    rw [hy, (F₂.pi k).base.nat, (F₂.pi k).base.nat, hb, M.f.f0.nat, M.f.f0.nat]
  have hfab : (F₂.pi k).base.app W ((M.f.fn k).toPShHom.app W a) =
      M.f.f0.app W (F₁.pi0.res g (F₁.pi0.res f x)) := by
    rw [(M.f.fn k).comm_base, hab]
  have hyz : (F₂.pi k).base.app W y = (F₂.pi k).base.app W ((M.f.fn k).toPShHom.app W a) := by
    rw [hyb, hfab]
  obtain ⟨c, hc⟩ : ∃ c, c = (F₂.pi k).mul W y ((F₂.pi k).inv W ((M.f.fn k).toPShHom.app W a)) :=
    ⟨_, rfl⟩
  have hcb : (F₂.pi k).base.app W c = M.f.f0.app W (F₁.pi0.res g (F₁.pi0.res f x)) := by
    rw [hc, (F₂.pi k).base_mul _ _ _ (by rw [(F₂.pi k).base_inv, hyz]), hyb]
  have hiz : (S₂.i.fn k).toPShHom.app W ((M.f.fn k).toPShHom.app W a) =
      (S₂.i.fn k).toPShHom.app W y := by
    rw [← M.comm_i_fn, ha, (M.g.fn k).toPShHom.nat, he1, hy, (S₂.i.fn k).toPShHom.nat,
      (S₂.i.fn k).toPShHom.nat]
  have hic : (S₂.i.fn k).toPShHom.app W c =
      (E₂.pi k).one W (S₂.i.f0.app W ((F₂.pi k).base.app W c)) := by
    rw [hc, gb_mul_inv (S₂.i.fn k) _ _ hyz, hiz, (E₂.pi k).mul_right_inv, (S₂.i.fn k).comm_base,
      (F₂.pi k).base_mul _ _ _ (by rw [(F₂.pi k).base_inv, hyz])]
  obtain ⟨β, hβ, hβc⟩ := (S₂.exact_F k W c).mp hic
  -- step 4
  have hβ' : (B₂.pi (k + 1)).base.app W β = M.h.f0.app W (B₁.pt0 W) := by
    rw [hβ, M.h.map_pt0]
  refine C.cov_trans _ _ ((hh.2 (k + 1)).1 W _ β hβ') ?_
  rintro Z h ⟨β1, hβ1b, hβ1⟩
  have hβ1b' : (B₁.pi (k + 1)).base.app Z β1 = B₁.pt0 Z := by rw [hβ1b, B₁.res_pt0]
  apply cov_all
  intro Q' l
  rw [← C.comp_assoc, ← C.comp_assoc]
  have hrab : (F₁.pi k).base.app Z ((F₁.pi k).toPSh.res h a) =
      F₁.pi0.res h (F₁.pi0.res g (F₁.pi0.res f x)) := by
    rw [(F₁.pi k).base.nat, hab]
  have hcnb : (F₁.pi k).base.app Z (S₁.conn k Z ((F₁.pi k).base.app Z ((F₁.pi k).toPSh.res h a))
      β1 hβ1b') = F₁.pi0.res h (F₁.pi0.res g (F₁.pi0.res f x)) := by
    rw [S₁.conn_base, hrab]
  refine sieve_fsurj (M.f.fn k) x b Z Q' (C.comp (C.comp f g) h) l
    ⟨(F₁.pi k).mul Z (S₁.conn k Z ((F₁.pi k).base.app Z ((F₁.pi k).toPSh.res h a)) β1 hβ1b')
      ((F₁.pi k).toPSh.res h a), ?_, ?_⟩
  · rw [(F₁.pi k).base_mul _ _ _ (by rw [hcnb, hrab]), hcnb, F₁.pi0.res_comp, F₁.pi0.res_comp]
  · rw [(M.f.fn k).map_mul _ _ _ (by rw [hcnb, hrab]), M.comm_conn]
    have hcc : S₂.conn k Z (M.f.f0.app Z ((F₁.pi k).base.app Z ((F₁.pi k).toPSh.res h a)))
        ((M.h.fn (k + 1)).toPShHom.app Z β1)
        (by rw [(M.h.fn (k + 1)).comm_base, hβ1b', M.h.map_pt0]) =
        (F₂.pi k).toPSh.res h c := by
      rw [← hβc, S₂.conn_nat]
      apply conn_congr
      · rw [hrab, hcb, M.f.f0.nat]
      · exact hβ1
    rw [hcc, (M.f.fn k).toPShHom.nat,
      ← (F₂.pi k).res_mul _ _ _ (by rw [hcb, hfab]), hc, gb_cancel (F₂.pi k) _ _ hyz, hy,
      (F₂.pi k).toPSh.res_comp, (F₂.pi k).toPSh.res_comp]

end OMA.X211k

namespace OMA.X211k

variable {C : Site}

theorem fk_inj {F₁ E₁ B₁ F₂ E₂ B₂ : HomotopyData C}
    {S₁ : KanFibSeq F₁ E₁ B₁} {S₂ : KanFibSeq F₂ E₂ B₂} (M : KanFibSeqMap S₁ S₂)
    (hg : LocWeakEquiv M.g) (hh : LocWeakEquiv M.h) (k : Nat) :
    FibLocInj (M.f.fn k) := by
  intro U a a' hb ha
  obtain ⟨x, hxa⟩ : ∃ x, (F₁.pi k).base.app U a = x := ⟨_, rfl⟩
  have hxa' : (F₁.pi k).base.app U a' = x := hb ▸ hxa
  obtain ⟨d, hd⟩ : ∃ d, d = (F₁.pi k).mul U a ((F₁.pi k).inv U a') := ⟨_, rfl⟩
  have hdb : (F₁.pi k).base.app U d = x := by
    rw [hd, (F₁.pi k).base_mul _ _ _ (by rw [(F₁.pi k).base_inv, hb]), hxa]
  have hfd : (M.f.fn k).toPShHom.app U d = (F₂.pi k).one U (M.f.f0.app U x) := by
    rw [hd, gb_mul_inv (M.f.fn k) _ _ hb, ha, (F₂.pi k).mul_right_inv, (M.f.fn k).comm_base, hxa']
  suffices key : C.Cov U (fun V f => (F₁.pi k).toPSh.res f d =
      (F₁.pi k).one V (F₁.pi0.res f x)) by
    refine C.cov_trans _ _ key ?_
    intro V f hf
    apply cov_all
    intro W g
    rw [(F₁.pi k).toPSh.res_comp, (F₁.pi k).toPSh.res_comp]
    congr 1
    refine res_eq_of_div (F₁.pi k) f a a' hb ?_
    rw [← hd, hf, hxa]
  have e4 : (M.g.fn k).toPShHom.app U ((S₁.i.fn k).toPShHom.app U d) =
      (M.g.fn k).toPShHom.app U ((E₁.pi k).one U (S₁.i.f0.app U x)) := by
    rw [M.comm_i_fn, hfd, (S₂.i.fn k).map_one, (M.g.fn k).map_one, M.comm_i_f0]
  have hb4 : (E₁.pi k).base.app U ((S₁.i.fn k).toPShHom.app U d) =
      (E₁.pi k).base.app U ((E₁.pi k).one U (S₁.i.f0.app U x)) := by
    rw [(S₁.i.fn k).comm_base, (E₁.pi k).base_one, hdb]
  refine C.cov_trans _ _ ((hg.2 k).2 U _ _ hb4 e4) ?_
  intro V f hf
  rw [(E₁.pi k).res_one, ← (S₁.i.fn k).toPShHom.nat, ← S₁.i.f0.nat] at hf
  have hrdb : (F₁.pi k).base.app V ((F₁.pi k).toPSh.res f d) = F₁.pi0.res f x := by
    rw [(F₁.pi k).base.nat, hdb]
  obtain ⟨β, hβ, hβd⟩ := (S₁.exact_F k V _).mp (by rw [hf, hrdb])
  -- conn₂ (f x0) (h β) = one
  have hx0 : (F₁.pi k).base.app V ((F₁.pi k).toPSh.res f d) = F₁.pi0.res f x := hrdb
  have hc2 : S₂.conn k V (M.f.f0.app V ((F₁.pi k).base.app V ((F₁.pi k).toPSh.res f d)))
      ((M.h.fn (k + 1)).toPShHom.app V β)
      (by rw [(M.h.fn (k + 1)).comm_base, hβ, M.h.map_pt0]) =
      (F₂.pi k).one V (M.f.f0.app V ((F₁.pi k).base.app V ((F₁.pi k).toPSh.res f d))) := by
    rw [← M.comm_conn k V _ β hβ, hβd, (M.f.fn k).toPShHom.nat, hfd, (F₂.pi k).res_one, hrdb, M.f.f0.nat]
  obtain ⟨ε, hεb, hε⟩ := (S₂.exact_B k V _ _ _).mp hc2
  have hεb' : (E₂.pi (k + 1)).base.app V ε =
      M.g.f0.app V (S₁.i.f0.app V ((F₁.pi k).base.app V ((F₁.pi k).toPSh.res f d))) := by
    rw [hεb, M.comm_i_f0]
  refine C.cov_trans _ _ ((hg.2 (k + 1)).1 V _ ε hεb') ?_
  rintro W g ⟨ε1, hε1b, hε1⟩
  have hpε1b : (B₁.pi (k + 1)).base.app W ((S₁.p.fn (k + 1)).toPShHom.app W ε1) =
      (B₁.pi (k + 1)).base.app W ((B₁.pi (k + 1)).toPSh.res g β) := by
    rw [(S₁.p.fn (k + 1)).comm_base, hε1b, ← S₁.i.f0.nat, S₁.p_comp_i_f0, (B₁.pi (k + 1)).base.nat,
      hβ, B₁.res_pt0]
  have e5 : (M.h.fn (k + 1)).toPShHom.app W ((S₁.p.fn (k + 1)).toPShHom.app W ε1) =
      (M.h.fn (k + 1)).toPShHom.app W ((B₁.pi (k + 1)).toPSh.res g β) := by
    rw [M.comm_p_fn, hε1, (S₂.p.fn (k + 1)).toPShHom.nat, hε, (M.h.fn (k + 1)).toPShHom.nat]
  refine C.cov_trans _ _ ((hh.2 (k + 1)).2 W _ _ hpε1b e5) ?_
  intro Z h hh'
  rw [← (S₁.p.fn (k + 1)).toPShHom.nat] at hh'
  apply cov_all
  intro Q' l
  rw [← C.comp_assoc, ← C.comp_assoc]
  beta_reduce
  have hβr : (B₁.pi (k + 1)).base.app Z ((B₁.pi (k + 1)).toPSh.res h ((B₁.pi (k + 1)).toPSh.res g β))
      = B₁.pt0 Z := by
    rw [(B₁.pi (k + 1)).base.nat, (B₁.pi (k + 1)).base.nat, hβ, B₁.res_pt0, B₁.res_pt0]
  have hcz := (S₁.exact_B k Z (F₁.pi0.res h (F₁.pi0.res g
      ((F₁.pi k).base.app V ((F₁.pi k).toPSh.res f d)))) _ hβr).mpr
    ⟨(E₁.pi (k + 1)).toPSh.res h ε1, by
      rw [(E₁.pi (k + 1)).base.nat, hε1b, ← S₁.i.f0.nat, ← S₁.i.f0.nat], hh'⟩
  have hn := S₁.conn_nat k g ((F₁.pi k).base.app V ((F₁.pi k).toPSh.res f d)) β hβ
  have hn2 := S₁.conn_nat k h (F₁.pi0.res g ((F₁.pi k).base.app V ((F₁.pi k).toPSh.res f d)))
    ((B₁.pi (k + 1)).toPSh.res g β) (by rw [(B₁.pi (k + 1)).base.nat, hβ, B₁.res_pt0] :
    (B₁.pi (k + 1)).base.app W ((B₁.pi (k + 1)).toPSh.res g β) = B₁.pt0 W)
  rw [hβd] at hn
  have hfin : (F₁.pi k).toPSh.res h ((F₁.pi k).toPSh.res g ((F₁.pi k).toPSh.res f d)) =
      (F₁.pi k).one Z (F₁.pi0.res h (F₁.pi0.res g (F₁.pi0.res f x))) := by
    rw [hn, hn2, hcz, hrdb]
  rw [(F₁.pi k).toPSh.res_comp, (F₁.pi k).toPSh.res_comp, (F₁.pi k).toPSh.res_comp, hfin,
    (F₁.pi k).res_one, F₁.pi0.res_comp, F₁.pi0.res_comp, F₁.pi0.res_comp]

end OMA.X211k

namespace OMA.X211k

variable {C : Site}

theorem f0_surj {F₁ E₁ B₁ F₂ E₂ B₂ : HomotopyData C}
    {S₁ : KanFibSeq F₁ E₁ B₁} {S₂ : KanFibSeq F₂ E₂ B₂} (M : KanFibSeqMap S₁ S₂)
    (hg : LocWeakEquiv M.g) (hh : LocWeakEquiv M.h) : LocSurj M.f.f0 := by
  intro U y
  refine C.cov_trans _ _ (hg.1.1 U (S₂.i.f0.app U y)) ?_
  rintro V f ⟨e1, he1⟩
  have e5 : M.h.f0.app V (S₁.p.f0.app V e1) = M.h.f0.app V (B₁.pt0 V) := by
    rw [M.comm_p_f0, he1, S₂.p.f0.nat, S₂.p_comp_i_f0, B₂.res_pt0, M.h.map_pt0]
  refine C.cov_trans _ _ (hh.1.2 V _ _ e5) ?_
  intro W g hg'
  rw [B₁.res_pt0, ← S₁.p.f0.nat] at hg'
  obtain ⟨x1, hx1⟩ := (S₁.im_eq_ker W _).mp hg'
  have hi2 : S₂.i.f0.app W (M.f.f0.app W x1) =
      S₂.i.f0.app W (F₂.pi0.res g (F₂.pi0.res f y)) := by
    rw [← M.comm_i_f0, hx1, M.g.f0.nat, he1, S₂.i.f0.nat, S₂.i.f0.nat]
  obtain ⟨γ, hγ, hγa⟩ := (S₂.same_im_iff_orbit W _ _).mp hi2
  have hγ' : (B₂.pi 0).base.app W γ = M.h.f0.app W (B₁.pt0 W) := by rw [hγ, M.h.map_pt0]
  refine C.cov_trans _ _ ((hh.2 0).1 W _ γ hγ') ?_
  rintro Z h ⟨γ1, hγ1b, hγ1⟩
  have hγ1b' : (B₁.pi 0).base.app Z γ1 = B₁.pt0 Z := by rw [hγ1b, B₁.res_pt0]
  apply cov_all
  intro Q' l
  rw [← C.comp_assoc, ← C.comp_assoc]
  refine sieve_surj M.f.f0 y Z Q' (C.comp (C.comp f g) h) l
    ⟨S₁.act Z γ1 hγ1b' (F₁.pi0.res h x1), ?_⟩
  rw [M.comm_act, F₂.pi0.res_comp, F₂.pi0.res_comp, ← hγa, S₂.act_nat]
  apply act_congr
  · exact M.f.f0.nat h x1
  · exact hγ1

theorem f0_inj {F₁ E₁ B₁ F₂ E₂ B₂ : HomotopyData C}
    {S₁ : KanFibSeq F₁ E₁ B₁} {S₂ : KanFibSeq F₂ E₂ B₂} (M : KanFibSeqMap S₁ S₂)
    (hg : LocWeakEquiv M.g) (hh : LocWeakEquiv M.h) : LocInj M.f.f0 := by
  intro U x₁ x₂ hx
  have e1 : M.g.f0.app U (S₁.i.f0.app U x₁) = M.g.f0.app U (S₁.i.f0.app U x₂) := by
    rw [M.comm_i_f0, M.comm_i_f0, hx]
  refine C.cov_trans _ _ (hg.1.2 U _ _ e1) ?_
  intro V f hf
  rw [← S₁.i.f0.nat, ← S₁.i.f0.nat] at hf
  obtain ⟨γ, hγ, hγa⟩ := (S₁.same_im_iff_orbit V _ _).mp hf
  have hstab : S₂.act V ((M.h.fn 0).toPShHom.app V γ)
      (by rw [(M.h.fn 0).comm_base, hγ, M.h.map_pt0]) (M.f.f0.app V (F₁.pi0.res f x₁)) =
      M.f.f0.app V (F₁.pi0.res f x₁) := by
    rw [← M.comm_act V γ hγ, hγa, M.f.f0.nat, M.f.f0.nat, hx]
  obtain ⟨ε, hεb, hε⟩ := (S₂.stab_eq_im V _ _ _).mp hstab
  have hεb' : (E₂.pi 0).base.app V ε = M.g.f0.app V (S₁.i.f0.app V (F₁.pi0.res f x₁)) := by
    rw [hεb, M.comm_i_f0]
  refine C.cov_trans _ _ ((hg.2 0).1 V _ ε hεb') ?_
  rintro W g ⟨ε1, hε1b, hε1⟩
  have hpb : (B₁.pi 0).base.app W ((S₁.p.fn 0).toPShHom.app W ε1) =
      (B₁.pi 0).base.app W ((B₁.pi 0).toPSh.res g γ) := by
    rw [(S₁.p.fn 0).comm_base, hε1b, ← S₁.i.f0.nat, S₁.p_comp_i_f0, (B₁.pi 0).base.nat, hγ,
      B₁.res_pt0]
  have e5 : (M.h.fn 0).toPShHom.app W ((S₁.p.fn 0).toPShHom.app W ε1) =
      (M.h.fn 0).toPShHom.app W ((B₁.pi 0).toPSh.res g γ) := by
    rw [M.comm_p_fn, hε1, (S₂.p.fn 0).toPShHom.nat, hε, (M.h.fn 0).toPShHom.nat]
  refine C.cov_trans _ _ ((hh.2 0).2 W _ _ hpb e5) ?_
  intro Z h hh'
  rw [← (S₁.p.fn 0).toPShHom.nat] at hh'
  apply cov_all
  intro Q' l
  rw [← C.comp_assoc, ← C.comp_assoc]
  beta_reduce
  have hγr : (B₁.pi 0).base.app Z ((B₁.pi 0).toPSh.res h ((B₁.pi 0).toPSh.res g γ)) = B₁.pt0 Z := by
    rw [(B₁.pi 0).base.nat, (B₁.pi 0).base.nat, hγ, B₁.res_pt0, B₁.res_pt0]
  have hfix := (S₁.stab_eq_im Z (F₁.pi0.res h (F₁.pi0.res g (F₁.pi0.res f x₁))) _ hγr).mpr
    ⟨(E₁.pi 0).toPSh.res h ε1, by
      rw [(E₁.pi 0).base.nat, hε1b, ← S₁.i.f0.nat, ← S₁.i.f0.nat], hh'⟩
  have hn := S₁.act_nat g γ hγ (F₁.pi0.res f x₁)
  have hn2 := S₁.act_nat h ((B₁.pi 0).toPSh.res g γ)
    (by rw [(B₁.pi 0).base.nat, hγ, B₁.res_pt0]) (F₁.pi0.res g (F₁.pi0.res f x₁))
  rw [hγa] at hn
  have hfin : F₁.pi0.res h (F₁.pi0.res g (F₁.pi0.res f x₁)) =
      F₁.pi0.res h (F₁.pi0.res g (F₁.pi0.res f x₂)) := by
    rw [hn, hn2, hfix]
  rw [F₁.pi0.res_comp, F₁.pi0.res_comp, F₁.pi0.res_comp, F₁.pi0.res_comp, F₁.pi0.res_comp,
    F₁.pi0.res_comp, hfin]

end OMA.X211k

theorem OMA.solution : type_of% @OMA.S_mo_356576.main := by
  refine ⟨fun f hf => OMA.X211k.sec_loc f hf, fun g f hg hf => OMA.X211k.comp_loc g f hg hf, ?_,
    ?_, OMA.X211k.part4⟩
  · intro C P Q φ A₁ A₂ A₃ A₄ A₅ B₁ B₂ B₃ B₄ B₅ f₁ f₂ f₃ f₄ g₁ g₂ g₃ g₄ α₁ α₂ α₃ α₄ α₅
      eA2 eA3 eA4 eB2 eB3 eB4 c1 c2 c3 c4 h1 h2 h4 h5
    exact ⟨OMA.X211k.five_surj f₂ f₃ f₄ g₂ g₃ g₄ α₂ α₃ α₄ α₅ eA4 eB3 eB4 c2 c3 c4 h2.1 h4.1 h5.2,
      OMA.X211k.five_inj f₁ f₂ f₃ g₁ g₂ g₃ α₁ α₂ α₃ α₄ eA2 eA3 eB2 c1 c2 c3 h1.1 h2.2 h4.2⟩
  · intro C F F' E B Ft Et Bt S₁ S₂ e M he hg hh
    have hf : LocWeakEquiv M.f :=
      ⟨⟨OMA.X211k.f0_surj M hg hh, OMA.X211k.f0_inj M hg hh⟩,
        fun k => ⟨OMA.X211k.fk_surj M hg hh k, OMA.X211k.fk_inj M hg hh k⟩⟩
    exact ⟨hf, OMA.X211k.comp_loc M.f e hf (OMA.X211k.sec_loc e he)⟩
