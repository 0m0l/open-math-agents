import OMAStatements.S_mo_226737
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_226737

instance x_z {R : CommRing} (M : RMod R) : Zero M.Carrier := ⟨M.zero⟩
instance x_a {R : CommRing} (M : RMod R) : Add M.Carrier := ⟨M.add⟩
instance x_n {R : CommRing} (M : RMod R) : Neg M.Carrier := ⟨M.neg⟩

instance x_acg {R : CommRing} (M : RMod R) : AddCommGroup M.Carrier where
  add_assoc := M.add_assoc
  zero_add := M.zero_add
  add_zero := fun a => by
    show M.add a M.zero = a
    rw [M.add_comm]; exact M.zero_add a
  neg_add_cancel := M.add_left_neg
  add_comm := M.add_comm
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem x_add {R : CommRing} (M : RMod R) (a b : M.Carrier) : M.add a b = a + b := rfl
theorem x_zero {R : CommRing} (M : RMod R) : M.zero = (0 : M.Carrier) := rfl
theorem x_neg {R : CommRing} (M : RMod R) (a : M.Carrier) : M.neg a = -a := rfl

def x_hom {R : CommRing} {M N : RMod R} (f : RLin M N) : M.Carrier →+ N.Carrier :=
  AddMonoidHom.mk' f.toFun f.map_add

theorem x_map_add {R : CommRing} {M N : RMod R} (f : RLin M N) (x y : M.Carrier) :
    f.toFun (x + y) = f.toFun x + f.toFun y := f.map_add x y
theorem x_map_zero {R : CommRing} {M N : RMod R} (f : RLin M N) :
    f.toFun 0 = 0 := (x_hom f).map_zero
theorem x_map_neg {R : CommRing} {M N : RMod R} (f : RLin M N) (x : M.Carrier) :
    f.toFun (-x) = - f.toFun x := (x_hom f).map_neg x
theorem x_map_sub {R : CommRing} {M N : RMod R} (f : RLin M N) (x y : M.Carrier) :
    f.toFun (x - y) = f.toFun x - f.toFun y := (x_hom f).map_sub x y

def x_comp {R : CommRing} {M N P : RMod R} (f : RLin N P) (g : RLin M N) : RLin M P where
  toFun := fun x => f.toFun (g.toFun x)
  map_add := fun x y => by rw [g.map_add, f.map_add]
  map_smul := fun r x => by rw [g.map_smul, f.map_smul]

/-! tensor lemmas -/

def x_tph {R : CommRing} (K M : RMod R) (k : K.Carrier) : M.Carrier →+ (tensorMod R K M).Carrier :=
  AddMonoidHom.mk' (tensorPure K M k) (fun a b => Quot.sound (.pure_add_right k a b))

def x_tphL {R : CommRing} (K M : RMod R) (m : M.Carrier) : K.Carrier →+ (tensorMod R K M).Carrier :=
  AddMonoidHom.mk' (fun k => tensorPure K M k m) (fun a b => Quot.sound (.pure_add_left a b m))

theorem x_tp_zero_right {R : CommRing} (K M : RMod R) (k : K.Carrier) :
    tensorPure K M k 0 = 0 := (x_tph K M k).map_zero
theorem x_tp_zero_left {R : CommRing} (K M : RMod R) (m : M.Carrier) :
    tensorPure K M 0 m = 0 := (x_tphL K M m).map_zero
theorem x_tp_sub_right {R : CommRing} (K M : RMod R) (k : K.Carrier) (a b : M.Carrier) :
    tensorPure K M k (a - b) = tensorPure K M k a - tensorPure K M k b := (x_tph K M k).map_sub a b

theorem x_tm_mk {R : CommRing} (K : RMod R) {M N : RMod R} (f : RLin M N) (t : TensorTerm K M) :
    (tensorMap K f).toFun (Quot.mk _ t) = Quot.mk _ (tensorTermMap f t) := rfl

theorem x_ttm_comp {R : CommRing} (K : RMod R) {M N P : RMod R} (f : RLin N P) (g : RLin M N)
    (t : TensorTerm K M) : tensorTermMap f (tensorTermMap g t) = tensorTermMap (x_comp f g) t := by
  induction t with
  | zero => rfl
  | pure k m => rfl
  | add a b iha ihb => simp only [tensorTermMap, iha, ihb]
  | neg a ih => simp only [tensorTermMap, ih]

theorem x_tm_comp {R : CommRing} (K : RMod R) {M N P : RMod R} (f : RLin N P) (g : RLin M N)
    (q : (tensorMod R K M).Carrier) :
    (tensorMap K f).toFun ((tensorMap K g).toFun q) = (tensorMap K (x_comp f g)).toFun q := by
  induction q using Quot.ind with
  | _ t => exact congrArg (Quot.mk _) (x_ttm_comp K f g t)

theorem x_ttm_id {R : CommRing} (K : RMod R) {M : RMod R} (f : RLin M M)
    (hf : ∀ x, f.toFun x = x) (t : TensorTerm K M) : tensorTermMap f t = t := by
  induction t with
  | zero => rfl
  | pure k m => simp only [tensorTermMap, hf]
  | add a b iha ihb => simp only [tensorTermMap, iha, ihb]
  | neg a ih => simp only [tensorTermMap, ih]

theorem x_tm_id {R : CommRing} (K : RMod R) {M : RMod R} (f : RLin M M)
    (hf : ∀ x, f.toFun x = x) (q : (tensorMod R K M).Carrier) : (tensorMap K f).toFun q = q := by
  induction q using Quot.ind with
  | _ t => exact congrArg (Quot.mk _) (x_ttm_id K f hf t)

theorem x_tm_zero {R : CommRing} (K : RMod R) {M N : RMod R} (f : RLin M N)
    (hf : ∀ x, f.toFun x = 0) (q : (tensorMod R K M).Carrier) : (tensorMap K f).toFun q = 0 := by
  induction q using Quot.ind with
  | _ t =>
    induction t with
    | zero => rfl
    | pure k m =>
      show tensorPure K N k (f.toFun m) = 0
      rw [hf]; exact x_tp_zero_right K N k
    | add a b iha ihb =>
      show (tensorMap K f).toFun (Quot.mk _ a) + (tensorMap K f).toFun (Quot.mk _ b) = 0
      rw [iha, ihb, add_zero]
    | neg a ih =>
      show -(tensorMap K f).toFun (Quot.mk _ a) = 0
      rw [ih, neg_zero]

def x_mk {R : CommRing} (K M : RMod R) (t : TensorTerm K M) : (tensorMod R K M).Carrier :=
  Quot.mk _ t

theorem x_mk_add {R : CommRing} (K M : RMod R) (a b : TensorTerm K M) :
    x_mk K M (.add a b) = x_mk K M a + x_mk K M b := rfl
theorem x_mk_neg {R : CommRing} (K M : RMod R) (a : TensorTerm K M) :
    x_mk K M (.neg a) = - x_mk K M a := rfl
theorem x_mk_zero {R : CommRing} (K M : RMod R) :
    x_mk K M .zero = 0 := rfl

theorem x_tm_sub {R : CommRing} (K : RMod R) {M : RMod R} (f g : RLin M M)
    (hf : ∀ x, f.toFun x = x - g.toFun x) (q : (tensorMod R K M).Carrier) :
    (tensorMap K f).toFun q = q - (tensorMap K g).toFun q := by
  induction q using Quot.ind with
  | _ t =>
    show (tensorMap K f).toFun (x_mk K M t) = x_mk K M t - (tensorMap K g).toFun (x_mk K M t)
    induction t with
    | zero => rw [x_mk_zero, x_map_zero, x_map_zero, sub_zero]
    | pure k m =>
      show tensorPure K M k (f.toFun m) = tensorPure K M k m - tensorPure K M k (g.toFun m)
      rw [hf, x_tp_sub_right]
    | add a b iha ihb =>
      rw [x_mk_add, x_map_add, x_map_add, iha, ihb]; abel
    | neg a ih =>
      rw [x_mk_neg, x_map_neg, x_map_neg, ih]; abel

/-! Part 1(a) -/

def x_P {R : CommRing} (C : TwoTermCpx R) : RLin C.C1 (h1Mod C) where
  toFun := Quot.mk _
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

theorem x_Pd {R : CommRing} (C : TwoTermCpx R) (x : C.C0.Carrier) :
    (x_P C).toFun (C.d.toFun x) = 0 := by
  apply Quot.sound
  refine ⟨x, ?_⟩
  show C.d.toFun x + -(0 : C.C1.Carrier) = C.d.toFun x
  rw [neg_zero, add_zero]

theorem x_psi_wd {R : CommRing} (C : TwoTermCpx R) (K : RMod R)
    (a b : (tensorMod R K C.C1).Carrier) (x : (tensorMod R K C.C0).Carrier)
    (hx : a - b = (tensorMap K C.d).toFun x) :
    (tensorMap K (x_P C)).toFun a = (tensorMap K (x_P C)).toFun b := by
  have h := congrArg (tensorMap K (x_P C)).toFun hx
  rw [x_map_sub, x_tm_comp, x_tm_zero K _ (fun y => x_Pd C y)] at h
  exact sub_eq_zero.mp h

def x_psi {R : CommRing} (C : TwoTermCpx R) (K : RMod R) :
    (h1Mod (baseChangeCpx R C K)).Carrier → (tensorMod R K (h1Mod C)).Carrier :=
  Quot.lift (tensorMap K (x_P C)).toFun (fun a b hab => by
    rcases hab with ⟨x, hx⟩
    exact x_psi_wd C K a b x hx)

theorem x_psi_add {R : CommRing} (C : TwoTermCpx R) (K : RMod R)
    (u v : (h1Mod (baseChangeCpx R C K)).Carrier) :
    x_psi C K ((h1Mod (baseChangeCpx R C K)).add u v) = x_psi C K u + x_psi C K v := by
  induction u using Quot.ind with
  | _ a =>
  induction v using Quot.ind with
  | _ b => exact (tensorMap K (x_P C)).map_add a b

theorem x_psi_neg {R : CommRing} (C : TwoTermCpx R) (K : RMod R)
    (u : (h1Mod (baseChangeCpx R C K)).Carrier) :
    x_psi C K ((h1Mod (baseChangeCpx R C K)).neg u) = - x_psi C K u := by
  induction u using Quot.ind with
  | _ a => exact x_map_neg (tensorMap K (x_P C)) a

theorem x_psi_phi {R : CommRing} (C : TwoTermCpx R) (K : RMod R)
    (q : (tensorMod R K (h1Mod C)).Carrier) :
    x_psi C K ((h1BaseChangeMap R C K).toFun q) = q := by
  induction q using Quot.ind with
  | _ t =>
    induction t with
    | zero => rfl
    | pure k q' =>
      induction q' using Quot.ind with
      | _ y => rfl
    | add a b iha ihb =>
      have iha' : x_psi C K (h1BaseChangeAux R C K a) = Quot.mk _ a := iha
      have ihb' : x_psi C K (h1BaseChangeAux R C K b) = Quot.mk _ b := ihb
      show x_psi C K ((h1Mod (baseChangeCpx R C K)).add (h1BaseChangeAux R C K a)
        (h1BaseChangeAux R C K b)) = _
      rw [x_psi_add, iha', ihb']; rfl
    | neg a ih =>
      have ih' : x_psi C K (h1BaseChangeAux R C K a) = Quot.mk _ a := ih
      show x_psi C K ((h1Mod (baseChangeCpx R C K)).neg (h1BaseChangeAux R C K a)) = _
      rw [x_psi_neg, ih']; rfl

theorem x_phi_surj_aux {R : CommRing} (C : TwoTermCpx R) (K : RMod R) (u : TensorTerm K C.C1) :
    (h1BaseChangeMap R C K).toFun (Quot.mk _ (tensorTermMap (x_P C) u)) = Quot.mk _ (Quot.mk _ u) := by
  induction u with
  | zero => rfl
  | pure k y => rfl
  | add a b iha ihb =>
    have iha' : h1BaseChangeAux R C K (tensorTermMap (x_P C) a) = Quot.mk _ (Quot.mk _ a) := iha
    have ihb' : h1BaseChangeAux R C K (tensorTermMap (x_P C) b) = Quot.mk _ (Quot.mk _ b) := ihb
    show (h1Mod (baseChangeCpx R C K)).add (h1BaseChangeAux R C K (tensorTermMap (x_P C) a))
      (h1BaseChangeAux R C K (tensorTermMap (x_P C) b)) = _
    rw [iha', ihb']; rfl
  | neg a ih =>
    have ih' : h1BaseChangeAux R C K (tensorTermMap (x_P C) a) = Quot.mk _ (Quot.mk _ a) := ih
    show (h1Mod (baseChangeCpx R C K)).neg (h1BaseChangeAux R C K (tensorTermMap (x_P C) a)) = _
    rw [ih']; rfl

theorem x_part1a {R : CommRing} (C : TwoTermCpx R) (K : RMod R) :
    IsBijective (h1BaseChangeMap R C K) := by
  refine ⟨fun x y h => ?_, fun y => ?_⟩
  · have := congrArg (x_psi C K) h
    rwa [x_psi_phi, x_psi_phi] at this
  · induction y using Quot.ind with
    | _ t =>
    induction t using Quot.ind with
    | _ u => exact ⟨_, x_phi_surj_aux C K u⟩

end OMA.S_mo_226737
namespace OMA.S_mo_226737

theorem x_part1b_h1_aux {R : CommRing} (C : TwoTermCpx R) (K : RMod R) (s : RLin C.C1 C.C0)
    (hs : ∀ y, C.d.toFun (s.toFun y) = y) (t : (tensorMod R K C.C1).Carrier) :
    t + -0 = (tensorMap K C.d).toFun ((tensorMap K s).toFun t) := by
  rw [x_tm_comp, x_tm_id K _ hs, neg_zero, add_zero]

theorem x_part1b_h1 {R : CommRing} (C : TwoTermCpx R) (K : RMod R) (s : RLin C.C1 C.C0)
    (hs : ∀ y, C.d.toFun (s.toFun y) = y) :
    ∀ y : (h1Mod (baseChangeCpx R C K)).Carrier, y = (h1Mod (baseChangeCpx R C K)).zero := by
  intro y
  induction y using Quot.ind with
  | _ t =>
    apply Quot.sound
    refine ⟨(tensorMap K s).toFun t, ?_⟩
    exact x_part1b_h1_aux C K s hs t

theorem x_h0zero {R : CommRing} (C : TwoTermCpx R) (x : (h0Mod C).Carrier) :
    C.d.toFun x.1 = 0 := x.2

def x_pi {R : CommRing} (C : TwoTermCpx R) (s : RLin C.C1 C.C0)
    (hs : ∀ y, C.d.toFun (s.toFun y) = y) : RLin C.C0 (h0Mod C) where
  toFun := fun x => ⟨x - s.toFun (C.d.toFun x), by
    show C.d.toFun (x - s.toFun (C.d.toFun x)) = 0
    rw [x_map_sub, hs, sub_self]⟩
  map_add := fun x y => by
    apply Subtype.ext
    show (x + y) - s.toFun (C.d.toFun (x + y)) =
      (x - s.toFun (C.d.toFun x)) + (y - s.toFun (C.d.toFun y))
    rw [x_map_add, x_map_add]; abel
  map_smul := fun r x => by
    apply Subtype.ext
    show C.C0.smul r x - s.toFun (C.d.toFun (C.C0.smul r x)) =
      C.C0.smul r (x - s.toFun (C.d.toFun x))
    rw [C.d.map_smul, s.map_smul]
    exact ((AddMonoidHom.mk' (C.C0.smul r) (C.C0.smul_add r)).map_sub _ _).symm

theorem x_part1b_h0_aux {R : CommRing} (C : TwoTermCpx R) (K : RMod R) (s : RLin C.C1 C.C0)
    (hs : ∀ y, C.d.toFun (s.toFun y) = y) (w : (tensorMod R K C.C0).Carrier)
    (hw' : (tensorMap K C.d).toFun w = 0) :
    (tensorMap K (h0Incl C)).toFun ((tensorMap K (x_pi C s hs)).toFun w) = w := by
  rw [x_tm_comp, x_tm_sub K _ (x_comp s C.d) (fun x => rfl), ← x_tm_comp, hw', x_map_zero,
    sub_zero]

theorem x_part1b_h0 {R : CommRing} (C : TwoTermCpx R) (K : RMod R) (s : RLin C.C1 C.C0)
    (hs : ∀ y, C.d.toFun (s.toFun y) = y) :
    IsBijective (h0BaseChangeMap R C K) := by
  have hpi : ∀ x : (h0Mod C).Carrier, (x_pi C s hs).toFun ((h0Incl C).toFun x) = x := by
    intro x
    apply Subtype.ext
    show x.1 - s.toFun (C.d.toFun x.1) = x.1
    rw [x_h0zero C x, x_map_zero, sub_zero]
  refine ⟨fun a b h => ?_, fun y => ?_⟩
  · have h1 : (tensorMap K (h0Incl C)).toFun a = (tensorMap K (h0Incl C)).toFun b :=
      congrArg Subtype.val h
    have h2 := congrArg (tensorMap K (x_pi C s hs)).toFun h1
    rwa [x_tm_comp, x_tm_comp, x_tm_id K _ hpi, x_tm_id K _ hpi] at h2
  · rcases y with ⟨w, hw⟩
    refine ⟨(tensorMap K (x_pi C s hs)).toFun w, Subtype.ext ?_⟩
    exact x_part1b_h0_aux C K s hs w hw

end OMA.S_mo_226737
namespace OMA.S_mo_226737

instance x_rz (R : CommRing) : Zero R.Carrier := ⟨R.zero⟩
instance x_ro (R : CommRing) : One R.Carrier := ⟨R.one⟩
instance x_ra (R : CommRing) : Add R.Carrier := ⟨R.add⟩
instance x_rn (R : CommRing) : Neg R.Carrier := ⟨R.neg⟩
instance x_rm (R : CommRing) : Mul R.Carrier := ⟨R.mul⟩

instance x_racg (R : CommRing) : AddCommGroup R.Carrier where
  add_assoc := R.add_assoc
  zero_add := R.zero_add
  add_zero := fun a => by
    show R.add a R.zero = a
    rw [R.add_comm]; exact R.zero_add a
  neg_add_cancel := R.add_left_neg
  add_comm := R.add_comm
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem x_rdistr (R : CommRing) (a b c : R.Carrier) : (a + b) * c = a * c + b * c := by
  show R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c)
  rw [R.mul_comm, R.mul_add, R.mul_comm c a, R.mul_comm c b]

theorem x_rldistr (R : CommRing) (a b c : R.Carrier) : a * (b + c) = a * b + a * c := R.mul_add a b c

theorem x_zero_mul (R : CommRing) (a : R.Carrier) : 0 * a = 0 := by
  have h : 0 * a = 0 * a + 0 * a := by rw [← x_rdistr, add_zero]
  calc 0 * a = (0 * a + 0 * a) - 0 * a := by abel
    _ = 0 * a - 0 * a := by rw [← h]
    _ = 0 := sub_self _

instance x_cr (R : CommRing) : _root_.CommRing R.Carrier where
  __ := x_racg R
  mul_assoc := R.mul_assoc
  one_mul := R.one_mul
  mul_one := fun a => by
    show R.mul a R.one = a
    rw [R.mul_comm]; exact R.one_mul a
  left_distrib := x_rldistr R
  right_distrib := x_rdistr R
  zero_mul := x_zero_mul R
  mul_zero := fun a => by
    show R.mul a R.zero = R.zero
    rw [R.mul_comm]; exact x_zero_mul R a
  mul_comm := R.mul_comm

instance x_mod {R : CommRing} (M : RMod R) : Module R.Carrier M.Carrier where
  smul := M.smul
  one_smul := M.one_smul
  mul_smul := M.mul_smul
  smul_zero := fun r => (AddMonoidHom.mk' (M.smul r) (M.smul_add r)).map_zero
  smul_add := M.smul_add
  add_smul := M.add_smul
  zero_smul := fun x => (AddMonoidHom.mk' (fun r : R.Carrier => M.smul r x)
    (fun r s => M.add_smul r s x)).map_zero

theorem x_smul {R : CommRing} (M : RMod R) (r : R.Carrier) (x : M.Carrier) :
    M.smul r x = r • x := rfl

def x_ideal {R : CommRing} (I : Ideal R) : _root_.Ideal R.Carrier where
  carrier := {x | I.mem x}
  add_mem' := fun ha hb => I.add_mem ha hb
  zero_mem' := I.zero_mem
  smul_mem' := fun c _ hx => I.mul_mem c hx

theorem x_lc_span {R : CommRing} (M : RMod R) (gs : List M.Carrier) :
    ∀ terms : List (R.Carrier × M.Carrier), (∀ p ∈ terms, p.2 ∈ gs) →
      linComb M terms ∈ Submodule.span R.Carrier {g | g ∈ gs} := by
  intro terms
  induction terms with
  | nil => intro _; exact Submodule.zero_mem _
  | cons p rest ih =>
    intro h
    obtain ⟨r, m⟩ := p
    show r • m + linComb M rest ∈ _
    exact Submodule.add_mem _ (Submodule.smul_mem _ _
      (Submodule.subset_span (h (r, m) List.mem_cons_self)))
      (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))

theorem x_lc_ideal {R : CommRing} (I : Ideal R) (M : RMod R) :
    ∀ terms : List (R.Carrier × M.Carrier), (∀ p ∈ terms, I.mem p.1) →
      linComb M terms ∈ (x_ideal I) • (⊤ : Submodule R.Carrier M.Carrier) := by
  intro terms
  induction terms with
  | nil => intro _; exact Submodule.zero_mem _
  | cons p rest ih =>
    intro h
    obtain ⟨r, m⟩ := p
    show r • m + linComb M rest ∈ _
    exact Submodule.add_mem _ (Submodule.smul_mem_smul (h (r, m) List.mem_cons_self) trivial)
      (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))

theorem x_part2a (R : CommRing) (I : Ideal R) (M : RMod R) (gs : List M.Carrier)
    (hg : IsGenBy M gs) (hI : ∀ m : M.Carrier, InIdealMul I M m) :
    ∃ a : R.Carrier, I.mem a ∧ ∀ m : M.Carrier, M.smul (R.add R.one (R.neg a)) m = M.zero := by
  have hfg : (⊤ : Submodule R.Carrier M.Carrier).FG := by
    rw [Submodule.fg_def]
    refine ⟨{g | g ∈ gs}, gs.finite_toSet, ?_⟩
    refine eq_top_iff.mpr (fun m _ => ?_)
    obtain ⟨terms, ht, rfl⟩ := hg m
    exact x_lc_span M gs terms ht
  have hle : (⊤ : Submodule R.Carrier M.Carrier) ≤ (x_ideal I) • ⊤ := by
    intro m _
    obtain ⟨terms, ht, rfl⟩ := hI m
    exact x_lc_ideal I M terms ht
  obtain ⟨r, hr, hr0⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    (x_ideal I) ⊤ hfg hle
  refine ⟨1 - r, ?_, ?_⟩
  · have h := (x_ideal I).neg_mem hr
    have e : -(r - 1) = 1 - r := by ring
    rw [e] at h
    exact h
  · intro m
    show (1 + -(1 - r)) • m = 0
    rw [show (1 : R.Carrier) + -(1 - r) = r by ring]
    exact hr0 m trivial

end OMA.S_mo_226737
namespace OMA.S_mo_226737

theorem x_dvd_pow : ∀ D n : ℕ, 0 < D → 0 < n → (∀ q, q.Prime → q ∣ D → q ∣ n) → D ∣ n ^ D := by
  intro D
  induction D using Nat.strong_induction_on with
  | _ D ih =>
    intro n hD hn hq
    by_cases h1 : D = 1
    · subst h1; simp
    · obtain ⟨q, hqp, hqD⟩ := Nat.exists_prime_and_dvd h1
      obtain ⟨e, rfl⟩ := hqD
      have he : 0 < e := Nat.pos_of_mul_pos_left hD
      have hlt : e < q * e := by
        have := hqp.two_le; nlinarith
      have ihe := ih e hlt n he hn (fun r hr hre => hq r hr (Dvd.dvd.mul_left hre q))
      have hqn := hq q hqp (dvd_mul_right q e)
      have h2 : q * e ∣ n * n ^ e := Nat.mul_dvd_mul hqn ihe
      have h3 : n * n ^ e ∣ n ^ (q * e) := by
        rw [← pow_succ']
        apply Nat.pow_dvd_pow
        have := hqp.two_le; nlinarith
      exact h2.trans h3

theorem x_cast_add (n : ℕ) (hn : 1 ≤ n) (a b : ℤ) :
    zInvNCast n hn (a + b) = zInvNCast n hn a + zInvNCast n hn b := by
  apply Quot.sound
  simp [ZInvNRel]

theorem x_cast_mul (n : ℕ) (hn : 1 ≤ n) (a b : ℤ) :
    zInvNCast n hn (a * b) = zInvNCast n hn a * zInvNCast n hn b := by
  apply Quot.sound
  simp [ZInvNRel]

theorem x_cast_zero (n : ℕ) (hn : 1 ≤ n) : zInvNCast n hn 0 = 0 := rfl

theorem x_unit (n : ℕ) (hn : 1 ≤ n) (N : ℕ) :
    (zInvNRing n hn).mul (Quot.mk (ZInvNRel n) ((1 : ℤ), N)) (zInvNCast n hn ((n : ℤ) ^ N)) =
      (zInvNRing n hn).one := by
  apply Quot.sound
  simp [ZInvNRel]

theorem x_key (n : ℕ) (hn : 1 ≤ n) (p : ℕ) (x : ℤ) (k : ℕ) :
    zInvNCast n hn ((n : ℤ) ^ k - p * x) =
      (zInvNRing n hn).mul ((zInvNRing n hn).add (zInvNRing n hn).one ((zInvNRing n hn).neg
        ((zInvNRing n hn).mul (zInvNCast n hn p) (Quot.mk _ (x, k))))) (zInvNCast n hn ((n : ℤ) ^ k)) := by
  apply Quot.sound
  simp only [ZInvNRel]
  push_cast
  ring

def x_annJ (n : ℕ) (hn : 1 ≤ n) (M : RMod (zInvNRing n hn)) : _root_.Ideal ℤ where
  carrier := {z | ∀ m : M.Carrier, M.smul (zInvNCast n hn z) m = M.zero}
  add_mem' := by
    intro a b ha hb m
    show (zInvNCast n hn (a + b)) • m = 0
    rw [x_cast_add, add_smul]
    have h1 : zInvNCast n hn a • m = 0 := ha m
    have h2 : zInvNCast n hn b • m = 0 := hb m
    rw [h1, h2, add_zero]
  zero_mem' := by
    intro m
    show (zInvNCast n hn 0) • m = 0
    rw [x_cast_zero, zero_smul]
  smul_mem' := by
    intro c z hz m
    show (zInvNCast n hn (c * z)) • m = 0
    rw [x_cast_mul, mul_smul]
    have h1 : zInvNCast n hn z • m = 0 := hz m
    rw [h1, smul_zero]

theorem x_prime_of (p : ℕ) (hp : p.Prime) : IsPrimeNat p := Nat.prime_def.mp hp

theorem x_part2b (n : Nat) (hn : 1 ≤ n) (M : RMod (zInvNRing n hn)) (gs : List M.Carrier)
    (hg : IsGenBy M gs)
    (hp : ∀ p : Nat, IsPrimeNat p → ¬ (p ∣ n) →
          ∀ m : M.Carrier, InIdealMul (primeIdealZInvN n hn p) M m) :
    ∀ m : M.Carrier, m = M.zero := by
  -- for each good prime, an element of J not divisible by p
  have hJ : ∀ p : ℕ, p.Prime → ¬ p ∣ n → ∃ z : ℤ, z ∈ x_annJ n hn M ∧ ¬ (p : ℤ) ∣ z := by
    intro p hpp hpn
    obtain ⟨a, ha, ha0⟩ := x_part2a _ _ M gs hg (hp p (x_prime_of p hpp) hpn)
    obtain ⟨q, hq⟩ := ha
    induction q using Quot.ind with
    | _ xk =>
      obtain ⟨x, k⟩ := xk
      refine ⟨(n : ℤ) ^ k - p * x, ?_, ?_⟩
      · intro m
        rw [x_key, M.mul_smul, ← hq, ha0]
      · intro hdvd
        have h1 : (p : ℤ) ∣ (n : ℤ) ^ k := by
          have := dvd_add hdvd (Dvd.intro x rfl)
          simpa using this
        have h2 : p ∣ n ^ k := by exact_mod_cast h1
        exact hpn (hpp.dvd_of_dvd_pow h2)
  obtain ⟨d, hd⟩ := (IsPrincipalIdealRing.principal (x_annJ n hn M)).principal
  have hmemd : ∀ z, z ∈ x_annJ n hn M ↔ d ∣ z := by
    intro z; rw [hd]; exact Ideal.mem_span_singleton
  -- d ≠ 0
  obtain ⟨p0, hp0le, hp0⟩ := Nat.exists_infinite_primes (n + 1)
  have hp0n : ¬ p0 ∣ n := fun h => by have := Nat.le_of_dvd (by omega) h; omega
  have hd0 : d ≠ 0 := by
    intro h0
    obtain ⟨z, hz, hnz⟩ := hJ p0 hp0 hp0n
    rw [hmemd, h0, zero_dvd_iff] at hz
    exact hnz (hz ▸ dvd_zero _)
  have hD : d.natAbs ∣ n ^ d.natAbs := by
    apply x_dvd_pow _ _ (Int.natAbs_pos.mpr hd0) (by omega)
    intro q hq hqd
    by_contra hqn
    obtain ⟨z, hz, hnz⟩ := hJ q hq hqn
    rw [hmemd] at hz
    exact hnz ((Int.natCast_dvd.mpr hqd).trans hz)
  have hmem : ((n : ℤ) ^ d.natAbs) ∈ x_annJ n hn M := by
    rw [hmemd]
    rw [← Int.natAbs_dvd_natAbs]
    simpa [Int.natAbs_pow] using hD
  intro m
  have h0 : M.smul (zInvNCast n hn ((n : ℤ) ^ d.natAbs)) m = M.zero := hmem m
  obtain ⟨u, hu⟩ : ∃ u : (zInvNRing n hn).Carrier,
      (zInvNRing n hn).mul u (zInvNCast n hn ((n : ℤ) ^ d.natAbs)) = (zInvNRing n hn).one :=
    ⟨_, x_unit n hn d.natAbs⟩
  calc m = M.smul (zInvNRing n hn).one m := (M.one_smul m).symm
    _ = M.smul ((zInvNRing n hn).mul u (zInvNCast n hn ((n : ℤ) ^ d.natAbs))) m := by rw [hu]
    _ = M.zero := by
      rw [M.mul_smul, h0]
      exact (AddMonoidHom.mk' (M.smul _) (M.smul_add _)).map_zero

end OMA.S_mo_226737
namespace OMA.S_mo_226737

def x_N {R : CommRing} (a : R.Carrier) (M : RMod R) : Submodule R.Carrier M.Carrier :=
  LinearMap.range (a • (LinearMap.id : M.Carrier →ₗ[R.Carrier] M.Carrier))

theorem x_mem_N {R : CommRing} (a : R.Carrier) (M : RMod R) (m : M.Carrier) :
    m ∈ x_N a M ↔ ∃ x, a • x = m := by
  simp [x_N]

theorem x_g_wd {R : CommRing} (a : R.Carrier) (M : RMod R) (m : M.Carrier) (r1 r2 x : R.Carrier)
    (hx : r1 + -r2 = a * x) :
    Submodule.Quotient.mk (p := x_N a M) (r1 • m) = Submodule.Quotient.mk (p := x_N a M) (r2 • m) := by
  apply (Submodule.Quotient.eq _).mpr
  rw [x_mem_N]
  refine ⟨x • m, ?_⟩
  rw [← sub_smul, sub_eq_add_neg, hx, mul_smul]

def x_g {R : CommRing} (a : R.Carrier) (M : RMod R) (k : (quotMod R a).Carrier) (m : M.Carrier) :
    M.Carrier ⧸ x_N a M :=
  Quot.lift (fun r : R.Carrier => Submodule.Quotient.mk (p := x_N a M) (r • m)) (fun r1 r2 h => by
    rcases h with ⟨x, hx⟩
    exact x_g_wd a M m r1 r2 x hx) k

theorem x_g_add {R : CommRing} (a : R.Carrier) (M : RMod R) (m : M.Carrier) (r1 r2 : R.Carrier) :
    x_g a M (Quot.mk _ (r1 + r2)) m = x_g a M (Quot.mk _ r1) m + x_g a M (Quot.mk _ r2) m := by
  show Submodule.Quotient.mk ((r1 + r2) • m) = Submodule.Quotient.mk (r1 • m) +
      Submodule.Quotient.mk (r2 • m)
  rw [add_smul, Submodule.Quotient.mk_add]

theorem x_g_addr {R : CommRing} (a : R.Carrier) (M : RMod R) (m1 m2 : M.Carrier) (r : R.Carrier) :
    x_g a M (Quot.mk _ r) (m1 + m2) = x_g a M (Quot.mk _ r) m1 + x_g a M (Quot.mk _ r) m2 := by
  show Submodule.Quotient.mk (r • (m1 + m2)) = Submodule.Quotient.mk (r • m1) +
      Submodule.Quotient.mk (r • m2)
  rw [smul_add, Submodule.Quotient.mk_add]

theorem x_g_smul {R : CommRing} (a : R.Carrier) (M : RMod R) (m : M.Carrier) (r s : R.Carrier) :
    x_g a M (Quot.mk _ (r * s)) m = x_g a M (Quot.mk _ s) (r • m) := by
  show Submodule.Quotient.mk ((r * s) • m) = Submodule.Quotient.mk (s • (r • m))
  rw [mul_comm, mul_smul]

def x_th0 {R : CommRing} (a : R.Carrier) (M : RMod R) :
    TensorTerm (quotMod R a) M → M.Carrier ⧸ x_N a M
  | .zero => 0
  | .pure k m => x_g a M k m
  | .add t1 t2 => x_th0 a M t1 + x_th0 a M t2
  | .neg t => - x_th0 a M t

theorem x_th0_wd {R : CommRing} (a : R.Carrier) (M : RMod R) (t1 t2 : TensorTerm (quotMod R a) M)
    (h : TensorEq (quotMod R a) M t1 t2) : x_th0 a M t1 = x_th0 a M t2 := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | add_cong _ _ ih1 ih2 => simp only [x_th0, ih1, ih2]
  | neg_cong _ ih => simp only [x_th0, ih]
  | add_assoc _ _ _ => simp only [x_th0]; abel
  | add_comm _ _ => simp only [x_th0]; abel
  | zero_add _ => simp only [x_th0]; abel
  | add_left_neg _ => simp only [x_th0]; abel
  | pure_add_left k1 k2 m =>
    simp only [x_th0]
    induction k1 using Quot.ind with
    | _ r1 =>
    induction k2 using Quot.ind with
    | _ r2 => exact x_g_add a M m r1 r2
  | pure_add_right k m1 m2 =>
    simp only [x_th0]
    induction k using Quot.ind with
    | _ r => exact x_g_addr a M m1 m2 r
  | pure_smul r k m =>
    simp only [x_th0]
    induction k using Quot.ind with
    | _ s => exact x_g_smul a M m r s

theorem x_L {R : CommRing} (a : R.Carrier) (M : RMod R) (m : M.Carrier)
    (h : tensorPure (quotMod R a) M (Quot.mk _ R.one) m = (tensorMod R (quotMod R a) M).zero) :
    ∃ x : M.Carrier, a • x = m := by
  have h2 := congrArg (Quot.lift (x_th0 a M) (x_th0_wd a M)) h
  change Submodule.Quotient.mk ((1 : R.Carrier) • m) = (0 : M.Carrier ⧸ x_N a M) at h2
  rw [one_smul, Submodule.Quotient.mk_eq_zero, x_mem_N] at h2
  exact h2

theorem x_H1equiv {R : CommRing} (C : TwoTermCpx R) : Equivalence (H1Rel C) where
  refl := fun a => ⟨0, by
    show a + -a = C.d.toFun 0
    rw [x_map_zero, add_neg_cancel]⟩
  symm := fun {a b} ⟨x, hx⟩ => ⟨-x, by
    change a + -b = C.d.toFun x at hx
    show b + -a = C.d.toFun (-x)
    rw [x_map_neg, ← hx]; abel⟩
  trans := fun {a b c} ⟨x, hx⟩ ⟨y, hy⟩ => ⟨x + y, by
    change a + -b = C.d.toFun x at hx
    change b + -c = C.d.toFun y at hy
    show a + -c = C.d.toFun (x + y)
    rw [x_map_add, ← hx, ← hy]; abel⟩

theorem x_part3a (g c k : Nat) (hc : 2 ≤ c) (hk : 2 ≤ k) :
    (2 : Int) * (2 * (g : Int) - 2) < (k : Int) * (2 * (g : Int) - 2 + (c : Int)) := by
  have hc' : (2 : Int) ≤ c := by exact_mod_cast hc
  have hk' : (2 : Int) ≤ k := by exact_mod_cast hk
  rcases Nat.eq_zero_or_pos g with h | h
  · subst h; push_cast; nlinarith
  · have hg' : (1 : Int) ≤ g := by exact_mod_cast h
    nlinarith

theorem x_part3b (n : Nat) (hn : 3 ≤ n) (C : TwoTermCpx (zInvNRing n (by omega)))
    (gs : List (h1Mod C).Carrier) (hg : IsGenBy (h1Mod C) gs)
    (hsplit : (∀ y : C.C1.Carrier, ∃ x : C.C0.Carrier, C.d.toFun x = y) →
          ∃ s : RLin C.C1 C.C0, ∀ y : C.C1.Carrier, C.d.toFun (s.toFun y) = y)
    (hfib : ∀ p : Nat, IsPrimeNat p → ¬ (p ∣ n) →
          ∀ y : (h1Mod (baseChangeCpx (zInvNRing n (by omega)) C
            (quotMod (zInvNRing n (by omega)) (zInvNCast n (by omega) p)))).Carrier,
            y = (h1Mod (baseChangeCpx (zInvNRing n (by omega)) C
              (quotMod (zInvNRing n (by omega)) (zInvNCast n (by omega) p)))).zero) :
    (∀ y : (h1Mod C).Carrier, y = (h1Mod C).zero) ∧
        (∀ K : RMod (zInvNRing n (by omega)),
          IsBijective (h0BaseChangeMap (zInvNRing n (by omega)) C K)) := by
  have hn1 : 1 ≤ n := by omega
  have hH1 : ∀ y : (h1Mod C).Carrier, y = (h1Mod C).zero := by
    refine x_part2b n hn1 (h1Mod C) gs hg (fun p hp hpn m => ?_)
    have hbij := x_part1a C (quotMod (zInvNRing n hn1) (zInvNCast n hn1 p))
    have ht := hbij.1 (tensorPure _ (h1Mod C) (Quot.mk _ (zInvNRing n hn1).one) m)
      (tensorMod _ _ (h1Mod C)).zero
      ((hfib p hp hpn _).trans (hfib p hp hpn _).symm)
    obtain ⟨x, hx⟩ := x_L _ (h1Mod C) m ht
    refine ⟨[(zInvNCast n hn1 p, x)], ?_, ?_⟩
    · intro q hq
      rw [List.mem_singleton] at hq
      subst hq
      exact ⟨(zInvNRing n hn1).one, by
        rw [(zInvNRing n hn1).mul_comm, (zInvNRing n hn1).one_mul]⟩
    · show zInvNCast n hn1 p • x + 0 = m
      rw [add_zero, hx]
  refine ⟨hH1, fun K => ?_⟩
  have hsurj : ∀ y : C.C1.Carrier, ∃ x : C.C0.Carrier, C.d.toFun x = y := by
    intro y
    have h := Quot.eqvGen_exact (hH1 (Quot.mk _ y))
    rw [Equivalence.eqvGen_iff (x_H1equiv C)] at h
    obtain ⟨x, hx⟩ := h
    refine ⟨x, ?_⟩
    change y + -0 = C.d.toFun x at hx
    rw [← hx, neg_zero, add_zero]
  obtain ⟨s, hs⟩ := hsplit hsurj
  exact x_part1b_h0 C K s hs

theorem x_part4 (p : Nat) (hp : 2 ≤ p) :
      (∀ x : (h0Mod (mulByElemCpx zRing (p : Int))).Carrier,
        x = (h0Mod (mulByElemCpx zRing (p : Int))).zero) ∧
      (∃ z : (h0Mod (baseChangeCpx zRing (mulByElemCpx zRing (p : Int))
        (quotMod zRing (p : Int)))).Carrier,
        z ≠ (h0Mod (baseChangeCpx zRing (mulByElemCpx zRing (p : Int))
          (quotMod zRing (p : Int)))).zero) ∧
      ¬ IsBijective (h0BaseChangeMap zRing (mulByElemCpx zRing (p : Int))
        (quotMod zRing (p : Int))) := by
  have hp' : (2 : Int) ≤ p := by exact_mod_cast hp
  have h0 : ∀ x : (h0Mod (mulByElemCpx zRing (p : Int))).Carrier,
      x = (h0Mod (mulByElemCpx zRing (p : Int))).zero := by
    intro x
    apply Subtype.ext
    have aux : ∀ y : Int, (p : Int) * y = 0 → y = 0 := by
      intro y hy
      rcases mul_eq_zero.mp hy with h | h
      · omega
      · exact h
    exact aux _ x.2
  have hd : (tensorMap (quotMod zRing (p : Int)) (mulByElemCpx zRing (p : Int)).d).toFun
      (tensorPure (quotMod zRing (p : Int)) (selfMod zRing) (Quot.mk _ (1 : Int)) (1 : Int)) =
      (tensorMod zRing (quotMod zRing (p : Int)) (selfMod zRing)).zero := by
    have e1 : tensorPure (quotMod zRing (p : Int)) (selfMod zRing)
        ((quotMod zRing (p : Int)).smul (p : Int) (Quot.mk _ (1 : Int))) (1 : Int) =
        tensorPure (quotMod zRing (p : Int)) (selfMod zRing) (Quot.mk _ (1 : Int))
          ((selfMod zRing).smul (p : Int) (1 : Int)) :=
      Quot.sound (TensorEq.pure_smul _ _ _)
    have hk : (quotMod zRing (p : Int)).smul (p : Int) (Quot.mk _ (1 : Int)) = 0 := by
      apply Quot.sound
      exact ⟨(1 : Int), by
        show (p : Int) * 1 + -0 = (p : Int) * 1
        omega⟩
    exact e1.symm.trans ((congrArg (fun k => tensorPure (quotMod zRing (p : Int)) (selfMod zRing)
      k (1 : Int)) hk).trans (x_tp_zero_left _ _ _))
  let z : (h0Mod (baseChangeCpx zRing (mulByElemCpx zRing (p : Int))
        (quotMod zRing (p : Int)))).Carrier :=
    ⟨tensorPure (quotMod zRing (p : Int)) (selfMod zRing) (Quot.mk _ (1 : Int)) (1 : Int), hd⟩
  have hz : z ≠ (h0Mod (baseChangeCpx zRing (mulByElemCpx zRing (p : Int))
          (quotMod zRing (p : Int)))).zero := by
    intro hz
    have h1 := congrArg Subtype.val hz
    obtain ⟨x, hx⟩ := x_L (R := zRing) (p : Int) (selfMod zRing) (1 : Int) h1
    have aux : ∀ y : Int, (p : Int) * y = 1 → False := by
      intro y hy
      rcases le_or_gt y 0 with h | h
      · nlinarith
      · nlinarith
    exact aux x hx
  refine ⟨h0, ⟨z, hz⟩, fun hb => ?_⟩
  obtain ⟨t, ht⟩ := hb.2 z
  apply hz
  rw [← ht]
  apply Subtype.ext
  show (tensorMap (quotMod zRing (p : Int)) (h0Incl (mulByElemCpx zRing (p : Int)))).toFun t = 0
  exact x_tm_zero _ _ (fun x => congrArg Subtype.val (h0 x)) t

end OMA.S_mo_226737

theorem OMA.solution : type_of% @OMA.S_mo_226737.main :=
  ⟨fun _ C K => ⟨OMA.S_mo_226737.x_part1a C K, fun _ ⟨s, hs⟩ =>
      ⟨OMA.S_mo_226737.x_part1b_h1 C K s hs, OMA.S_mo_226737.x_part1b_h0 C K s hs⟩⟩,
    ⟨OMA.S_mo_226737.x_part2a, OMA.S_mo_226737.x_part2b⟩,
    ⟨OMA.S_mo_226737.x_part3a, OMA.S_mo_226737.x_part3b⟩, OMA.S_mo_226737.x_part4⟩
