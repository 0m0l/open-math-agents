import OMAStatements.S_mo_282163
import Mathlib

-- Problem: mo-282163
-- Upstream: https://mathoverflow.net/questions/282163
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_282163
namespace OMA.Aux_mo_282163

instance grp (A : AbGrp) : AddCommGroup A.Carrier where
  add := A.add
  zero := A.zero
  neg := A.neg
  add_assoc := A.add_assoc
  add_comm := A.add_comm
  zero_add := A.zero_add
  add_zero x := (A.add_comm _ _).trans (A.zero_add x)
  neg_add_cancel := A.neg_add
  nsmul := A.nsmul
  zsmul := A.zsmul
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => A.add_comm _ _
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => A.add_comm _ _
  zsmul_neg' := fun _ _ => rfl

variable {n : ℕ} (M : CyclicModule n)

def hom {A B : AbGrp} (f : AbHom A B) : A.Carrier →+ B.Carrier :=
  AddMonoidHom.mk' f.toFun f.map_add

def s : M.ab.Carrier →+ M.ab.Carrier := AddMonoidHom.mk' M.act M.act_add

def d : M.ab.Carrier →+ M.ab.Carrier := s M - AddMonoidHom.id _

lemma deq (x) : d M x = s M x - x := rfl

lemma itadd (k : ℕ) (x y) : iterFun M.act k (x+y) =
    iterFun M.act k x + iterFun M.act k y := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterFun, ih]; exact M.act_add _ _

def N : M.ab.Carrier →+ M.ab.Carrier := AddMonoidHom.mk' M.norm (by
  intro x y
  unfold CyclicModule.norm
  suffices ∀ k, M.normSum k (x+y) = M.normSum k x + M.normSum k y from this n
  intro k
  induction k with
  | zero => exact (zero_add (0 : M.ab.Carrier)).symm
  | succ k ih =>
    change iterFun M.act k (x+y) + M.normSum k (x+y) =
      (iterFun M.act k x + M.normSum k x) + (iterFun M.act k y + M.normSum k y)
    rw [itadd, ih, add_add_add_comm])

lemma telesc (x) (k : ℕ) :
    d M (M.normSum k x) = iterFun M.act k x - x := by
  induction k with
  | zero => exact (map_zero (d M)).trans (sub_self x).symm
  | succ k ih =>
    change d M (iterFun M.act k x + M.normSum k x) = s M (iterFun M.act k x) - x
    rw [map_add, ih, deq]; abel

lemma fixedN (x) : s M (N M x) = N M x := by
  apply sub_eq_zero.mp
  exact (telesc M x n).trans (by rw [M.act_pow_n, sub_self])

lemma commN (x) : N M (s M x) = s M (N M x) := by
  have aux (k) : M.normSum k (s M x) = s M (M.normSum k x) := by
    induction k with
    | zero => exact (map_zero (s M)).symm
    | succ k ih =>
      have hi : iterFun M.act k (s M x) = s M (iterFun M.act k x) := by
        clear ih
        induction k with
        | zero => rfl
        | succ k h => exact congrArg M.act h
      change iterFun M.act k (s M x) + M.normSum k (s M x) =
        s M (iterFun M.act k x + M.normSum k x)
      rw [hi, ih, map_add]
  exact aux n

lemma fixedSum (x) (h : s M x = x) (k) : M.normSum k x = k • x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hi : iterFun M.act k x = x := by
      clear ih
      induction k with
      | zero => rfl
      | succ k e => exact (congrArg M.act e).trans h
    change iterFun M.act k x + M.normSum k x = _
    rw [hi, ih, succ_nsmul, add_comm]

lemma acyclic (hd : M.ab.IsDivisible n) (ht : M.ab.IsTorsionFree n) :
    M.H1Zero ∧ M.H2Zero := by
  have tf (x : M.ab.Carrier) (h : n • x = 0) : x = 0 := ht x h
  constructor
  · intro x hx
    obtain ⟨y, rfl⟩ := hd x
    change N M (n • y) = 0 at hx
    rw [map_nsmul] at hx
    have aux (k : ℕ) : ∃ z, d M z = k • y - M.normSum k y := by
      induction k with
      | zero => exact ⟨0, (map_zero (d M)).trans (sub_self _).symm⟩
      | succ k ih =>
        obtain ⟨z,hz⟩ := ih
        refine ⟨z - M.normSum k y, ?_⟩
        change _ = (k+1) • y - (iterFun M.act k y + M.normSum k y)
        rw [map_sub, hz, telesc, succ_nsmul]; abel
    obtain ⟨z,hz⟩ := aux n
    change d M z = n • y - N M y at hz
    rw [tf _ hx, sub_zero] at hz
    exact ⟨z,hz⟩
  · intro x hx
    obtain ⟨y,rfl⟩ := hd x
    change s M (n • y) = n • y at hx
    rw [map_nsmul] at hx
    exact ⟨y, fixedSum M y (sub_eq_zero.mp (tf _ (by rw [smul_sub, hx, sub_self]))) n⟩

variable (K : KummerLaurentUnits n)
abbrev iA := hom K.inclA
abbrev iP := hom K.inclP

def coord (m : ℤ) (a : K.AUnits.Carrier) (p : K.P.ab.Carrier) :=
  m • K.u + (iA K a + iP K p)

lemma step (m a p) : s K.M (coord K m a p) =
    coord K m (m • K.zeta + a) (s K.P p) := by
  have hu : s K.M K.u = K.u + iA K K.zeta := K.act_u
  have ha : s K.M (iA K a) = iA K a := K.inclA_act a
  have hp : s K.M (iP K p) = iP K (s K.P p) := K.inclP_act p
  unfold coord
  rw [map_add, map_zsmul, hu, smul_add, map_add, ha, hp, map_add, map_zsmul]
  abel

lemma normU : ∃ b, N K.M K.u = (n : ℤ) • K.u + iA K b := by
  suffices ∀ k : ℕ, ∃ b, K.M.normSum k K.u = (k : ℤ) • K.u + iA K b from this n
  intro k
  induction k with
  | zero =>
    refine ⟨0, ?_⟩
    change (0 : K.M.ab.Carrier) = _
    simp
  | succ k ih =>
    obtain ⟨b,hb⟩ := ih
    refine ⟨(k : ℤ) • K.zeta + b, ?_⟩
    have e := telesc K.M K.u k
    rw [deq, hb, map_add, map_zsmul, show s K.M K.u = K.u + iA K K.zeta from K.act_u,
      show s K.M (iA K b) = iA K b from K.inclA_act b, smul_add] at e
    change iterFun K.M.act k K.u + K.M.normSum k K.u = _
    rw [hb, sub_eq_iff_eq_add.mp e.symm, Nat.cast_succ, add_smul, one_smul,
      map_add, map_zsmul]
    abel

lemma normP (p) : N K.M (iP K p) = iP K (N K.P p) := by
  suffices ∀ k, K.M.normSum k (iP K p) = iP K (K.P.normSum k p) from this n
  intro k
  induction k with
  | zero => exact (map_zero (iP K)).symm
  | succ k ih =>
    have e : iterFun K.M.act k (iP K p) = iP K (iterFun K.P.act k p) := by
      clear ih
      induction k with
      | zero => rfl
      | succ k h => exact (congrArg K.M.act h).trans (K.inclP_act _)
    change iterFun K.M.act k (iP K p) + K.M.normSum k (iP K p) =
      iP K (iterFun K.P.act k p + K.P.normSum k p)
    rw [e, ih, map_add]

lemma kummer (hn : 1 ≤ n) : K.M.H1Zero ∧ K.M.H2Zero := by
  obtain ⟨b,hb⟩ := normU K
  have formula (m a p) : N K.M (coord K m a p) =
      coord K (m * n) (m • b + n • a) (N K.P p) := by
    have ha : N K.M (iA K a) = n • iA K a := fixedSum K.M _ (K.inclA_act a) n
    unfold coord
    rw [map_add, map_zsmul, hb, map_add, ha, normP, smul_add, mul_smul,
      map_add, map_zsmul, map_nsmul]
    abel
  have uniq (m l a c p q) : coord K m a p = coord K l c q →
      m = l ∧ a = c ∧ p = q := K.decomp_unique m l a c p q
  have hp := acyclic K.P K.P_div K.P_tf
  constructor
  · intro x hx
    obtain ⟨m,a,p,h⟩ := K.decomp x
    change x = coord K m a p at h
    subst x
    change N K.M (coord K m a p) = 0 at hx
    rw [formula] at hx
    obtain ⟨hm,ha,hp'⟩ := uniq _ 0 _ 0 _ 0 (hx.trans (by simp [coord]))
    have em : m = 0 := (mul_eq_zero.mp hm).resolve_right (by omega)
    subst m
    simp only [zero_smul, zero_add] at ha
    obtain ⟨r,hr⟩ := K.AUnits_ntors a ha
    change a = r • K.zeta at hr
    subst a
    obtain ⟨q,hq⟩ := hp.1 p hp'
    change s K.P q - q = p at hq
    subst p
    refine ⟨coord K r 0 q, ?_⟩
    change s K.M (coord K r 0 q) - coord K r 0 q = coord K 0 _ _
    rw [step]
    simp only [coord, map_sub, map_zero, zero_smul, zero_add, add_zero]
    abel
  · intro x hx
    obtain ⟨m,a,p,h⟩ := K.decomp x
    change x = coord K m a p at h
    subst x
    change s K.M (coord K m a p) = coord K m a p at hx
    rw [step] at hx
    obtain ⟨_,ha,hp'⟩ := uniq _ _ _ _ _ _ hx
    obtain ⟨l,hl⟩ := (K.zeta_order m).mp (add_right_cancel (ha.trans (zero_add a).symm))
    subst m
    obtain ⟨q,hq⟩ := hp.2 p hp'
    obtain ⟨c,hc⟩ := K.AUnits_div (a - l • b)
    change n • c = a - l • b at hc
    change N K.P q = p at hq
    refine ⟨coord K l c q, ?_⟩
    change N K.M (coord K l c q) = coord K _ _ _
    rw [formula, hc, hq, mul_comm l, add_sub_cancel]

lemma split (r : ℕ) (h : M.H1Zero ∧ M.H2Zero) :
    (splitTorusModule M r).H1Zero ∧ (splitTorusModule M r).H2Zero := by
  have e (x : Fin r → M.ab.Carrier) (i : Fin r) :
      (splitTorusModule M r).norm x i = M.norm (x i) := by
    suffices ∀ k, (splitTorusModule M r).normSum k x i = M.normSum k (x i) from this n
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have t : iterFun (splitTorusModule M r).act k x i = iterFun M.act k (x i) := by
        clear ih
        induction k with
        | zero => rfl
        | succ k h' => exact congrArg M.act h'
      exact congrArg₂ M.ab.add t ih
  constructor
  · intro x hx
    choose y hy using fun i => h.1 (x i) ((e x i).symm.trans (congrFun hx i))
    exact ⟨y, funext hy⟩
  · intro x hx
    choose y hy using fun i => h.2 (x i) (congrFun hx i)
    exact ⟨y, funext fun i => (e y i).trans (hy i)⟩

lemma twist (V : CyclicModule 2) (h : V.H1Zero ∧ V.H2Zero) :
    (signTwistModule V).H1Zero ∧ (signTwistModule V).H2Zero := by
  constructor
  · intro x hx
    change V.ab.Carrier at x
    change -s V x + (x + 0) = 0 at hx
    rw [add_zero, neg_add_eq_zero] at hx
    obtain ⟨y,hy⟩ := h.2 x hx
    change s V y + (y + 0) = x at hy
    refine ⟨-y, ?_⟩
    change -s V (-y) + - -y = x
    simpa using hy
  · intro x hx
    change V.ab.Carrier at x
    change -s V x = x at hx
    obtain ⟨y,hy⟩ := h.1 x (by
      change s V x + (x + 0) = 0
      rw [add_zero, ← neg_eq_iff_add_eq_zero]
      exact hx)
    change s V y + -y = x at hy
    refine ⟨-y, ?_⟩
    change -s V (-y) + (-y + 0) = x
    simpa using hy

lemma hs {A B C D : AbGrp} (S : HSExactSeq A B C D)
    (ha : A.IsTrivial) (hd : D.IsTrivial) :
    S.res.IsIso ∧ (C.IsTrivial → B.IsTrivial) := by
  have inj (x y) (h : hom S.res x = hom S.res y) : x = y := by
    have e : hom S.res (x-y) = 0 := by rw [map_sub, h, sub_self]
    obtain ⟨a,he⟩ := (S.exact_at_H1Et _).mp e
    apply sub_eq_zero.mp
    exact he.symm.trans ((congrArg (hom S.inf) (ha a)).trans (map_zero _))
  exact ⟨⟨inj, fun y => (S.exact_at_PicInv y).mp (hd _)⟩,
    fun hc x => inj x 0 ((hc _).trans (map_zero (hom S.res)).symm)⟩

abbrev pack (G : Type) [AddCommGroup G] : AbGrp where
  Carrier := G
  zero := 0
  add := (· + ·)
  neg := (- ·)
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  neg_add := neg_add_cancel

lemma pn {G : Type} [AddCommGroup G] (k : ℕ) (x : G) :
    (pack G).nsmul k x = k • x := by
  induction k with
  | zero => exact (zero_smul ℕ x).symm
  | succ k ih =>
    change x + ((pack G).nsmul k x : G) = _
    rw [ih, succ_nsmul, add_comm]

lemma pz {G : Type} [AddCommGroup G] (k : ℤ) (x : G) :
    (pack G).zsmul k x = k • x := by
  cases k with
  | ofNat k => simpa only [Int.ofNat_eq_natCast, natCast_zsmul] using
      (show (pack G).zsmul (Int.ofNat k) x = (k : ℤ) • x from
        (pn k x).trans (natCast_zsmul x k).symm)
  | negSucc k =>
    change -( (pack G).nsmul (k+1) x : G) = _
    rw [pn, negSucc_zsmul]

abbrev T (n : ℕ) := AddCircle (n : ℚ)
def root (n : ℕ) : T n := ↑(1 : ℚ)

lemma orderRoot (k : ℤ) : k • root n = 0 ↔ ∃ q : ℤ, k = (n : ℤ) * q := by
  rw [root, ← AddCircle.coe_zsmul, AddCircle.coe_eq_zero_iff]
  simp only [zsmul_eq_mul, mul_one]
  constructor
  · rintro ⟨q,h⟩
    exact ⟨q, by rw [mul_comm]; exact_mod_cast h.symm⟩
  · rintro ⟨q,rfl⟩
    exact ⟨q, by push_cast; ring⟩

abbrev U (n : ℕ) := ℤ × T n × ℚ

def shift (f : ℚ →+ ℚ) (x : U n) : U n :=
  (x.1, x.2.1 + x.1 • root n, f x.2.2)

lemma shiftPow (f : ℚ →+ ℚ) (x : U n) (k : ℕ) :
    iterFun (shift f) k x =
      (x.1, x.2.1 + k • (x.1 • root n), iterFun f k x.2.2) := by
  induction k with
  | zero => simp [iterFun]
  | succ k ih => rw [iterFun, ih]; simp [shift, iterFun, succ_nsmul, add_assoc]

def model (hn : 1 ≤ n) (f : ℚ →+ ℚ) (hf : ∀ x, iterFun f n x = x) :
    KummerLaurentUnits n where
  M :=
    { ab := pack (U n)
      act := shift f
      act_add := by
        intro x y
        change shift f ((x : U n) + y) = shift f x + shift f y
        ext <;> simp [shift, add_smul, add_add_add_comm]
      act_pow_n := by
        intro x
        have h : (n : ℤ) • root n = 0 := (orderRoot _).mpr ⟨1, by simp⟩
        rw [natCast_zsmul] at h
        change iterFun (shift f) n (x : U n) = x
        rw [shiftPow, hf, smul_comm n, h, smul_zero, add_zero] }
  AUnits := pack (T n)
  P := ⟨pack ℚ, f, map_add f, hf⟩
  inclA := ⟨fun a => (0,a,0), by
    intro a b
    change ((0,a+b,0) : U n) = (0,a,0) + (0,b,0)
    ext <;> simp⟩
  inclP := ⟨fun p => (0,0,p), by
    intro a b
    change ((0,0,a+b) : U n) = (0,0,a) + (0,0,b)
    ext <;> simp⟩
  inclA_act := by
    intro a
    change shift f ((0,a,0) : U n) = (0,a,0)
    simp [shift]
  inclP_act := by
    intro p
    change shift f ((0,0,p) : U n) = (0,0,f p)
    simp [shift]
  u := (1,0,0)
  zeta := root n
  zeta_order := by
    intro k
    rw [pz]
    exact orderRoot k
  act_u := by
    change shift f ((1,0,0) : U n) = (1,0,0) + (0,root n,0)
    simp [shift]
  AUnits_div := by
    intro x
    change T n at x
    induction x using QuotientAddGroup.induction_on with
    | _ y =>
      refine ⟨(↑(y / n) : T n), ?_⟩
      rw [pn, ← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)]
  AUnits_ntors := by
    intro x
    change T n at x
    induction x using QuotientAddGroup.induction_on with
    | _ y =>
      intro h
      rw [pn] at h
      change n • (↑y : T n) = 0 at h
      rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at h
      obtain ⟨r,hr⟩ := h
      rw [zsmul_eq_mul, nsmul_eq_mul, mul_comm] at hr
      have e := mul_left_cancel₀ (by positivity : (n : ℚ) ≠ 0) hr
      refine ⟨r, ?_⟩
      rw [pz]
      change (↑y : T n) = r • root n
      rw [root, ← AddCircle.coe_zsmul, zsmul_eq_mul, mul_one, e]
  P_div := by
    intro x
    change ℚ at x
    refine ⟨x / (n : ℚ), ?_⟩
    rw [pn, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)]
  P_tf := by
    intro x h
    change ℚ at x
    rw [pn, nsmul_eq_mul] at h
    change (n : ℚ) * x = 0 at h
    exact (mul_eq_zero.mp h).resolve_left (by positivity)
  decomp := by
    intro x
    change U n at x
    refine ⟨x.1,x.2.1,x.2.2,?_⟩
    change x = ((pack (U n)).zsmul x.1 (1,0,0) : U n) +
      ((0,x.2.1,0) + (0,0,x.2.2))
    rw [pz]
    ext <;> simp
  decomp_unique := by
    intro m l a b p q h
    change ((pack (U n)).zsmul m (1,0,0) : U n) + ((0,a,0) + (0,0,p)) =
      ((pack (U n)).zsmul l (1,0,0) : U n) + ((0,b,0) + (0,0,q)) at h
    rw [pz, pz] at h
    simpa [Prod.ext_iff] using h

end OMA.Aux_mo_282163
open OMA.Aux_mo_282163

theorem OMA.solution : type_of% @OMA.S_mo_282163.main := by
  refine ⟨?_, fun _ hn K => kummer K hn,
    fun _ r hn K => OMA.Aux_mo_282163.split K.M r (kummer K hn),
    fun K => twist K.M (kummer K (by decide)), fun S => hs S, ?_, ?_, ?_, ?_, ?_⟩
  · intro n M
    refine ⟨?_, fixedN M, fun _ => acyclic M⟩
    intro x
    change N M (s M x - x) = 0
    rw [map_sub, commN, fixedN, sub_self]
  · exact ⟨⟨(1 : ℤ),rfl⟩, fun h => one_ne_zero (α := ℤ) (congrArg Subtype.val h)⟩
  · intro x
    apply Subtype.ext
    have h := x.property
    change -(x.val : ℤ) = x.val at h
    change (x.val : ℤ) = 0
    exact (show ∀ z : ℤ, -z = z → z = 0 by omega) _ h
  · exact ⟨⟨(1 : ℤ),rfl⟩, fun h => one_ne_zero (α := ℤ) (congrArg Subtype.val h)⟩
  · intro n hn
    refine ⟨model hn (AddMonoidHom.id ℚ) ?_⟩
    intro x
    clear hn
    induction n with
    | zero => rfl
    | succ k ih => exact ih
  · refine ⟨model (n := 2) (by decide) (-(AddMonoidHom.id ℚ)) (fun x => neg_neg x),
      (1 : ℚ), ?_⟩
    change -(1 : ℚ) ≠ 1
    norm_num
