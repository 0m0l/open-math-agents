import OMAStatements.S_mo_431471
import Mathlib
open OMA.S_mo_431471 Matrix
namespace Aux431
noncomputable section
variable (K : EuclideanField)
open scoped Classical
instance : Field K.carrier :=
  letI : Add K.carrier := ⟨K.add⟩
  letI : Neg K.carrier := ⟨K.neg⟩
  letI : Mul K.carrier := ⟨K.mul⟩
  letI : Zero K.carrier := ⟨K.zero⟩
  letI : One K.carrier := ⟨K.one⟩
  letI : Inv K.carrier := ⟨fun x => if x = K.zero then K.zero else K.inv x⟩
  Field.ofMinimalAxioms _ K.add_assoc K.zero_add
    (fun x => (K.add_comm _ _).trans (K.add_neg_cancel x))
    K.mul_assoc K.mul_comm K.one_mul
    (fun x h => by
      change K.mul x (if x = K.zero then _ else _) = _
      change x ≠ K.zero at h
      rw [if_neg h, K.mul_comm]
      exact K.inv_mul_cancel x h)
    (if_pos rfl) K.left_distrib ⟨_, _, K.zero_ne_one⟩

instance : LinearOrder K.carrier where
  lt := K.lt
  le a b := K.lt a b ∨ a = b
  le_refl _ := Or.inr rfl
  le_trans a b c := by
    rintro (h|rfl) (g|rfl)
    exact Or.inl (K.lt_trans _ _ _ h g)
    exact Or.inl h
    exact Or.inl g
    exact Or.inr rfl
  le_antisymm a b := by
    rintro (h|rfl) (g|e)
    exact (K.lt_irrefl _ (K.lt_trans _ _ _ h g)).elim
    all_goals first | rfl | exact e.symm
  le_total a b := by rcases K.lt_trichotomy a b with h|h|h <;> tauto
  lt_iff_le_not_ge a b := by
    have := K.lt_irrefl a
    have q := K.lt_trans a b a
    constructor
    · intro h
      exact ⟨Or.inl h, by rintro (g|rfl); exact this (q h g); exact this h⟩
    · rintro ⟨h|rfl,g⟩
      exact h
      exact (g (Or.inr rfl)).elim
  toDecidableLE := fun _ _ => Classical.propDecidable _

instance : IsOrderedAddMonoid K.carrier where
  add_le_add_left := by
    intro a b h c
    rcases h with h|rfl
    · first | exact Or.inl (K.add_lt_add_left _ _ c h) | rw [add_comm a, add_comm b]; exact Or.inl (K.add_lt_add_left _ _ c h)
    · exact le_rfl

instance : ZeroLEOneClass K.carrier where
  zero_le_one := by
    by_contra! h
    have p : (0 : K.carrier) < -1 := neg_pos.mpr h
    have q : (0 : K.carrier) < -1 * -1 := K.mul_pos _ _ p p
    simp only [neg_mul_neg, one_mul] at q
    exact lt_asymm q h

instance : IsStrictOrderedRing K.carrier := .of_mul_pos K.mul_pos

@[simp] lemma ka (x y) : K.add x y = x + y := rfl
@[simp] lemma km (x y) : K.mul x y = x * y := rfl
@[simp] lemma kn (x) : K.neg x = -x := rfl
@[simp] lemma kz : K.zero = 0 := rfl
@[simp] lemma ko : K.one = 1 := rfl
@[simp] lemma kt : two K = 2 := (one_add_one_eq_two)
abbrev C := ComplexOver K
lemma ce {x y : C K} (h : x.re = y.re) (g : x.im = y.im) : x = y := by
  cases x; cases y; congr

instance : Add (ComplexOver K) := ⟨cAdd K⟩
instance : Neg (ComplexOver K) := ⟨cNeg K⟩
instance : Mul (ComplexOver K) := ⟨cMul K⟩
instance : Zero (ComplexOver K) := ⟨cZero K⟩
instance : One (ComplexOver K) := ⟨cOne K⟩
@[simp] lemma ra (x y : C K) : (x+y).re = x.re+y.re := rfl
@[simp] lemma ia (x y : C K) : (x+y).im = x.im+y.im := rfl
@[simp] lemma rn (x : C K) : (-x).re = -x.re := rfl
@[simp] lemma inn (x : C K) : (-x).im = -x.im := rfl
@[simp] lemma rm (x y : C K) : (x*y).re = x.re*y.re + -(x.im*y.im) := rfl
@[simp] lemma im (x y : C K) : (x*y).im = x.re*y.im + x.im*y.re := rfl
@[simp] lemma rz : (0 : C K).re = 0 := rfl
@[simp] lemma iz : (0 : C K).im = 0 := rfl
@[simp] lemma ro : (1 : C K).re = 1 := rfl
@[simp] lemma io : (1 : C K).im = 0 := rfl
instance : CommRing (ComplexOver K) := by
  apply CommRing.ofMinimalAxioms
  all_goals intros; apply ce <;> simp <;> ring

instance : StarRing (ComplexOver K) where
  star := cConj K
  star_involutive := by intro x; apply ce <;> simp [cConj]
  star_mul := by intros; apply ce <;> simp [cConj] <;> ring
  star_add := by intros; apply ce <;> simp [cConj]; ring

def R : K.carrier →+* C K where
  toFun := cOfReal K
  map_zero' := rfl
  map_one' := rfl
  map_add' := by intros; apply ce <;> simp [cOfReal]
  map_mul' := by intros; apply ce <;> simp [cOfReal]

@[simp] lemma rr (x) : (R K x).re = x := rfl
@[simp] lemma ir (x) : (R K x).im = 0 := rfl
@[simp] lemma rs (x : C K) : (star x).re = x.re := rfl
@[simp] lemma is' (x : C K) : (star x).im = -x.im := rfl
@[simp] lemma sr (x) : star (R K x) = R K x := by apply ce <;> simp
@[simp] lemma si : star (cI K) = -cI K := by apply ce <;> simp [cI]
@[simp] lemma rt : (2 : C K).re = 2 := by rw [← one_add_one_eq_two]; simp; norm_num
@[simp] lemma it : (2 : C K).im = 0 := by rw [← one_add_one_eq_two]; simp
def p := R K (1/2)
def q := p K * cI K
@[simp] lemma sp : star (p K) = p K := sr K _
@[simp] lemma sq' : star (q K) = -q K := by simp [q]

lemma triple {V : Type} [AddCommGroup V] [Module (C K) V]
    (B : V → V → V)
    (ba : ∀ x y z, B (x+y) z = B x z + B y z)
    (bs : ∀ (a : C K) x y, B (a • x) y = a • B x y)
    (bz : ∀ x, B x x = 0) (bn : ∀ x y, B x y = -B y x)
    (h e f : V) (he : B h e = (2 : C K) • e)
    (hf : B h f = (-2 : C K) • f) (ef : B e f = h) :
    B (q K • h) (p K • (e - f)) = q K • (e + f) ∧
    B (p K • (e - f)) (q K • (e + f)) = q K • h ∧
    B (q K • (e + f)) (q K • h) = p K • (e - f) := by
  have ar (x y z) : B x (y+z) = B x y + B x z := by
    rw [bn, ba, neg_add, ← bn, ← bn]
  have br (a : C K) (x y) : B x (a • y) = a • B x y := by
    rw [bn, bs, ← smul_neg, ← bn]
  have bl (x y) : B (-x) y = -B x y := by
    rw [← neg_one_smul (C K) x, bs, neg_one_smul]
  have brr (x y) : B x (-y) = -B x y := by rw [bn, bl, ← bn]
  refine ⟨?_, ?_, ?_⟩
  all_goals
    simp only [sub_eq_add_neg, ba, ar, bs, br, bl, brr, bz, bn e h, bn f h, bn f e, he, hf, ef]
    match_scalars <;> apply ce <;> simp [q, p, cI] <;> ring

variable {K} (g : ComplexLieAlgebra K)
instance : AddCommGroup g.carrier :=
  letI : Add g.carrier := ⟨g.add⟩
  letI : Neg g.carrier := ⟨g.neg⟩
  letI : Zero g.carrier := ⟨g.zero⟩
  { AddGroup.ofLeftAxioms g.add_assoc g.zero_add
      (fun x => (g.add_comm _ _).trans (g.add_neg_cancel x)) with add_comm := g.add_comm }
instance : Module (ComplexOver K) g.carrier :=
  letI : SMul (C K) g.carrier := ⟨g.smul⟩
  Module.ofMinimalAxioms g.smul_add g.add_smul g.mul_smul g.one_smul

lemma ct (K : EuclideanField) : cOfReal K (two K) = 2 := by
  change R K (two K) = _
  rw [kt, map_ofNat]

lemma compact (σ : CompactInvolution K g) (t : Sl2Triple K g)
    (ht : IsTauSymmetricTriple K g σ t) :
    let a := q K • t.h
    let b := p K • (t.e - t.f)
    let c := q K • (t.e + t.f)
    σ.tau a = a ∧ σ.tau b = b ∧ σ.tau c = c ∧
    g.bracket a b = c ∧ g.bracket b c = a ∧ g.bracket c a = b ∧
    t.h = (-(2 * cI K)) • a ∧ t.e = b + -(cI K • c) ∧ t.f = -b + -(cI K • c) := by
  have he := t.br_he
  have hf := t.br_hf
  rw [ct] at he hf
  obtain ⟨x,y,z⟩ := triple K g.bracket g.bracket_add_left g.bracket_smul_left
    g.bracket_self g.bracket_antisymm t.h t.e t.f he hf t.br_ef
  have sa (x y) : σ.tau (x+y) = σ.tau x + σ.tau y := σ.map_add _ _
  have ss (a : C K) (x) : σ.tau (a • x) = star a • σ.tau x := σ.map_smul _ _
  have sn (x) : σ.tau (-x) = -σ.tau x := by rw [← neg_one_smul (C K) x, ss]; simp
  obtain ⟨hh,ee,ff⟩ := ht
  change σ.tau t.h = -t.h at hh
  change σ.tau t.e = -t.f at ee
  change σ.tau t.f = -t.e at ff
  refine ⟨?_, ?_, ?_, x, y, z, ?_, ?_, ?_⟩
  · simp [ss, hh]
  · simp [ss, sub_eq_add_neg, sa, sn, ee, ff, add_comm]
  · simp [ss, sa, ee, ff, smul_add, add_comm]
  all_goals match_scalars <;> apply ce <;> simp [q,p,cI] <;> ring

variable (K)
lemma obstruction (L : RealLieAlgebra K) (B : NegDefInvariantForm K L)
    (h x : L.carrier) (a : K.carrier) (ha : a ≠ 0)
    (hx : L.bracket h x = L.smul a x) : x = L.zero := by
  have w := B.invariant h x x
  rw [hx, B.symm x, B.map_smul_left, kn, km] at w
  have v : a * B.form x x = 0 := by linarith
  rcases B.neg_def x with u|u
  · exact ((ne_of_lt (show B.form x x < 0 from u)) ((mul_eq_zero.mp v).resolve_left ha)).elim
  exact u

lemma norm (x : C K) : star x * x = R K (x.re^2+x.im^2) := by
  apply ce <;> simp only [rm, im, rs, is', rr, ir] <;> ring
lemma pos (x : C K) (h : x ≠ 0) : 0 < x.re^2+x.im^2 := by
  by_contra! e
  apply h
  apply ce <;> simp <;> nlinarith [sq_nonneg x.re, sq_nonneg x.im]

instance : Nontrivial (ComplexOver K) :=
  ⟨0,1,fun e => K.zero_ne_one (congrArg ComplexOver.re e)⟩
instance : NoZeroDivisors (ComplexOver K) where
  eq_zero_or_eq_zero_of_mul_eq_zero := by
    intro x y h
    by_contra! w
    have e : (star x * x) * (star y * y) = 0 := by
      rw [mul_mul_mul_comm, h, mul_zero]
    rw [norm, norm, ← map_mul] at e
    exact (mul_pos (pos K x w.1) (pos K y w.2)).ne' (congrArg ComplexOver.re e)

abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) (C K)
variable {n : ℕ}
def W : CMat K n ≃ M K n := Matrix.of
lemma we {A B : CMat K n} : A = B ↔ W K A = W K B := (W K).injective.eq_iff.symm
lemma fs {n : ℕ} (f : Fin n → C K) : finSum (cZero K) (cAdd K) f = ∑ i, f i := by
  induction n with
  | zero => simp [finSum]; rfl
  | succ n ih => rw [finSum, Fin.sum_univ_castSucc, ih]; rfl
@[simp] lemma wm (A B : CMat K n) : W K (cMatMul K n A B) = W K A * W K B := by
  ext i j
  exact fs K _
@[simp] lemma wi : W K (cMatId K n) = 1 := by
  ext i j
  rw [one_apply]
  rfl
@[simp] lemma ws (a) (A : CMat K n) : W K (cMatSmul K n a A) = a • W K A := rfl
@[simp] lemma wn (A : CMat K n) : W K (cMatNeg K n A) = -W K A := rfl
@[simp] lemma wst (A : CMat K n) : W K (cMatConjTranspose K n A) = (W K A)ᴴ := rfl
@[simp] lemma wc (A B : CMat K n) : W K (cMatComm K n A B) = W K A * W K B - W K B * W K A := by
  rw [← wm, ← wm]; rfl
@[simp] lemma wt (A : CMat K n) : cMatTrace K n A = trace (W K A) := fs K _
@[simp] lemma ww (A : M K n) : W K A = A := rfl

lemma intertwine (G A B : M K n) (ha : Aᴴ = -A) (hb : Bᴴ = -B)
    (e : G*A = B*G) : Gᴴ*G*A = A*(Gᴴ*G) := by
  have t := congrArg Matrix.conjTranspose e
  simp only [conjTranspose_mul, ha, hb, neg_mul, mul_neg, neg_inj] at t
  rw [mul_assoc, e, ← mul_assoc, ← t, mul_assoc]

lemma normalize (hn : 1 ≤ n) (G D : M K n) (_dg : D * G = 1) (gd : G * D = 1)
    (c : C K) (h : Gᴴ * G = c • (1 : M K n)) :
    ∃ a : C K, (a • G)ᴴ * (a • G) = 1 ∧ (a • G) * (a • G)ᴴ = 1 := by
  let i : Fin n := ⟨0,hn⟩
  let s := ∑ j, ((G j i).re ^ 2 + (G j i).im ^ 2)
  have hc : R K s = c := by
    have e := congrArg (fun A : M K n => A i i) h
    simp only [mul_apply, conjTranspose_apply, norm, Matrix.smul_apply, one_apply_eq,
      smul_eq_mul, mul_one] at e
    unfold s
    rw [map_sum]
    exact e
  have hs : 0 < s := by
    have nn : 0 ≤ s := Finset.sum_nonneg fun j _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
    apply lt_of_le_of_ne nn
    intro z
    rw [← z, map_zero] at hc
    rw [← hc, zero_smul] at h
    have e : (1 : M K n) = 0 := by
      calc
        _ = (G * D)ᴴ * (G * D) := by rw [gd]; simp
        _ = Dᴴ * (Gᴴ * G) * D := by rw [conjTranspose_mul]; simp only [mul_assoc]
        _ = 0 := by rw [h]; simp
    have w := congrArg (fun A : M K n => A i i) e
    simp at w
  let r := K.sqrt s hs
  have hr : r*r = s := K.sqrt_sq _ _
  have nz : r ≠ 0 := (show 0 < r from K.sqrt_pos _ _).ne'
  let a := R K r⁻¹
  have ac : star a * a * c = 1 := by
    unfold a
    rw [sr, ← hc, ← map_mul, ← map_mul, ← hr, ← mul_inv, inv_mul_cancel₀ (mul_ne_zero nz nz), map_one]
  have v : (a • G)ᴴ * (a • G) = 1 := by
    rw [conjTranspose_smul, smul_mul_assoc, mul_smul_comm, h, smul_smul, smul_smul, ac, one_smul]
  exact ⟨a,v,mul_eq_one_comm.mp v⟩

def val (n i : ℕ) : K.carrier := i * ((n : K.carrier) - i)
lemma vp {i : ℕ} (a : 0 < i) (b : i < n) : 0 < val K n i :=
  mul_pos (by exact_mod_cast a) (sub_pos.mpr (by exact_mod_cast b))
def w (n i : ℕ) := if h : 0 < val K n i then K.sqrt _ h else (0 : K.carrier)
lemma wsq (i : ℕ) (b : i ≤ n) : w K n i * w K n i = val K n i := by
  unfold w
  split
  · exact K.sqrt_sq _ _
  · by_cases hi : i = 0 ∨ i = n
    · rcases hi with rfl|rfl <;> simp [val]
    · exact False.elim (by apply ‹¬ 0 < val K n i›; apply vp <;> omega)
def E (n) : M K n := Matrix.of fun i j => if i.val + 1 = j.val then R K (w K n j) else 0
def d (i : Fin n) : K.carrier := (n : K.carrier) - 1 - 2*i.val
def H (n) : M K n := diagonal fun i => R K (d K i)
lemma ef : E K n * (E K n)ᴴ - (E K n)ᴴ * E K n = H K n := by
  ext i j
  by_cases ij : i = j
  · subst j
    have a : (E K n * (E K n)ᴴ) i i = R K (val K n (i.val+1)) := by
      rw [mul_apply]
      by_cases h : i.val+1 < n
      · let k : Fin n := ⟨_,h⟩
        rw [Finset.sum_eq_single k]
        · simp only [E, conjTranspose_apply, of_apply, show i.val+1 = k.val from rfl,
            if_true, sr, ← map_mul, wsq K k.val k.isLt.le]
        · intro l _ hl
          have t : i.val+1 ≠ l.val := fun e => hl (Fin.ext e.symm)
          simp [E,t]
        · simp
      · have z : val K n (i.val+1) = 0 := by rw [show i.val+1 = n by omega]; simp [val]
        rw [z,map_zero]
        apply Finset.sum_eq_zero
        intro k _
        simp [E, show i.val+1 ≠ k.val by omega]
    have b : ((E K n)ᴴ * E K n) i i = R K (val K n i) := by
      rw [mul_apply]
      by_cases h : 0 < i.val
      · let k : Fin n := ⟨i.val-1,by omega⟩
        rw [Finset.sum_eq_single k]
        · have t : k.val+1 = i.val := by dsimp [k]; omega
          simp only [E, conjTranspose_apply, of_apply, t, if_true, sr, ← map_mul, wsq K i.val i.isLt.le]
        · intro l _ hl
          have t : l.val+1 ≠ i.val := by intro e; apply hl; ext; dsimp [k]; omega
          simp [E,t]
        · simp
      · have z : val K n i = 0 := by rw [show i.val = 0 by omega]; simp [val]
        rw [z,map_zero]
        apply Finset.sum_eq_zero
        intro k _
        simp [E, show k.val+1 ≠ i.val by omega]
    rw [Matrix.sub_apply, a,b,H,diagonal_apply_eq, ← map_sub]
    congr 1
    unfold val d
    push_cast
    ring
  · rw [Matrix.sub_apply, H, diagonal_apply_ne _ ij, mul_apply, mul_apply, ← Finset.sum_sub_distrib]
    apply Finset.sum_eq_zero
    intro k _
    simp only [E, of_apply, conjTranspose_apply]
    split_ifs <;> (simp <;> omega)

lemma he : H K n * E K n - E K n * H K n = (2 : C K) • E K n := by
  ext i j
  rw [Matrix.sub_apply,H, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul]
  simp only [E,of_apply]
  split
  next h =>
    rw [mul_comm _ (R K (d K j)), ← sub_mul, ← map_sub]
    have t : d K i - d K j = 2 := by unfold d; rw [← h]; push_cast; ring
    rw [t,map_ofNat]
  · simp

lemma hh : (H K n)ᴴ = H K n := by
  ext i j
  by_cases h : i = j
  · subst j; simp [H]
  simp [H,h,Ne.symm h]

lemma cancel (a : C K) (ha : a ≠ 0) (X Y : M K n)
    (h : X * (a • Y) = (a • Y) * X) : X*Y = Y*X := by
  rw [mul_smul_comm, smul_mul_assoc] at h
  ext i j
  exact mul_left_cancel₀ ha (congrArg (fun A : M K n => A i j) h)

lemma schur (hn : 2 ≤ n) (X : M K n)
    (a : X * (q K • H K n) = (q K • H K n) * X)
    (b : X * (p K • (E K n - (E K n)ᴴ)) = (p K • (E K n - (E K n)ᴴ)) * X) :
    ∃ c : C K, X = c • (1 : M K n) := by
  have hp : p K ≠ 0 := by
    intro e
    have := congrArg ComplexOver.re e
    simp [p] at this
  have hq : q K ≠ 0 := mul_ne_zero hp (fun e => K.zero_ne_one (congrArg ComplexOver.im e).symm)
  have t := cancel K _ hq _ _ a
  have u := cancel K _ hp _ _ b
  let D := fun i => X i i
  have diag : X = diagonal D := by
    ext i j
    by_cases h : i = j
    · subst j; simp [D]
    rw [diagonal_apply_ne _ h]
    have e := congrArg (fun A : M K n => A i j) t
    simp only [H,mul_diagonal,diagonal_mul] at e
    by_contra v
    rw [mul_comm _ (X i j)] at e
    have l := congrArg ComplexOver.re (mul_left_cancel₀ v e)
    simp only [rr,d] at l
    have m : (i.val : K.carrier) = j.val := by linarith
    exact h (Fin.ext (by exact_mod_cast m))
  rw [diag] at u ⊢
  let o : Fin n := ⟨0,by omega⟩
  have step (i j : Fin n) (h : i.val+1 = j.val) : D j = D i := by
    have e := congrArg (fun A : M K n => A i j) u
    simp only [diagonal_mul,mul_diagonal, Matrix.sub_apply, E, of_apply, h, if_true,
      conjTranspose_apply, if_neg (show j.val+1 ≠ i.val by omega), star_zero, sub_zero] at e
    have nz : R K (w K n j) ≠ 0 := by
      intro z
      have l := congrArg ComplexOver.re z
      simp only [rr,rz] at l
      have m := wsq K j.val j.isLt.le
      rw [l,zero_mul] at m
      exact (vp K (by omega : 0 < j.val) j.isLt).ne m
    rw [mul_comm (D i)] at e
    exact (mul_left_cancel₀ nz e).symm
  have constant (k : ℕ) (hk : k < n) : D ⟨k,hk⟩ = D o := by
    induction k with
    | zero => rfl
    | succ k ih => exact (step ⟨k,by omega⟩ _ rfl).trans (ih (by omega))
  refine ⟨D o, ?_⟩
  ext i j
  by_cases h : i = j
  · subst j; simpa using constant i.val i.isLt
  simp [one_apply,h]

lemma spin (hn : 2 ≤ n) :
    ∃ a b c : CMat K n, IsInSu K n a ∧ IsInSu K n b ∧ IsInSu K n c ∧
      cMatComm K n a b = c ∧ cMatComm K n b c = a ∧ cMatComm K n c a = b ∧
      IsSchurIrreducible K n (fun A => A = a ∨ A = b ∨ A = c) := by
  let A := q K • H K n
  let B := p K • (E K n - (E K n)ᴴ)
  let D := q K • (E K n + (E K n)ᴴ)
  have hf := congrArg Matrix.conjTranspose (he K (n := n))
  simp only [conjTranspose_sub,conjTranspose_mul,hh,conjTranspose_smul,star_ofNat] at hf
  obtain ⟨x,y,z⟩ := triple K (fun a b : M K n => a*b-b*a)
    (by intros; simp only [add_mul,mul_add]; abel)
    (by intros; rw [smul_mul_assoc,mul_smul_comm,smul_sub])
    (by intro; simp) (by intros; abel)
    (H K n) (E K n) (E K n)ᴴ (he K)
    (by rw [neg_smul, ← hf, neg_sub]) (ef K)
  change A * B - B * A = D at x
  change B * D - D * B = A at y
  change D * A - A * D = B at z
  have tr (U V T : M K n) (h : U*V - V*U = T) : trace T = 0 := by
    rw [← h, trace_sub, trace_mul_comm, sub_self]
  refine ⟨(W K).symm A,(W K).symm B,(W K).symm D,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [IsInSu, we, wst, wn, Equiv.apply_symm_apply, wt, Equiv.apply_symm_apply]
    exact ⟨by simp [A,hh],tr _ _ _ y⟩
  · rw [IsInSu, we, wst, wn, Equiv.apply_symm_apply, wt, Equiv.apply_symm_apply]
    exact ⟨by simp [B, ← smul_neg],tr _ _ _ z⟩
  · rw [IsInSu, we, wst, wn, Equiv.apply_symm_apply, wt, Equiv.apply_symm_apply]
    exact ⟨by simp [D,add_comm],tr _ _ _ x⟩
  · rw [we,wc]; exact x
  · rw [we,wc]; exact y
  · rw [we,wc]; exact z
  · intro X h
    have a := h ((W K).symm A) (.inl rfl)
    have b := h ((W K).symm B) (.inr (.inl rfl))
    rw [we,wm,wm] at a b
    obtain ⟨c,hc⟩ := schur K hn (W K X) a b
    exact ⟨c, by rw [we,ws,wi,hc]⟩

end
end Aux431
open Aux431
set_option maxHeartbeats 12000000 in
theorem OMA.solution : type_of% @OMA.S_mo_431471.main := by
  refine ⟨?_, ?_, spin, ?_, ?_, ?_⟩
  · rintro K L ⟨B⟩ h e f he hf ef
    have u := obstruction K L B h e _ (by simp) he
    have v := obstruction K L B h f _ (by simp) hf
    exact ⟨by rw [← ef,u,v,L.bracket_self],u,v⟩
  · intro K g σ t ht
    have j := compact g σ t ht
    rw [ct]
    exact ⟨_,_,_,j⟩
  · rintro K n hn a b c x y z ha hb hc hx hy hz hs ⟨G,D,dg,gd,u,v,w⟩
    simp only [IsInSu, we, wm, wst, wn, wi] at ha hb hc hx hy hz dg gd u v w
    obtain ⟨r,hr⟩ := hs ((W K).symm ((W K G)ᴴ * W K G)) (by
      rintro T (rfl|rfl|rfl) <;> rw [we,wm,wm]
      · exact intertwine K _ _ _ ha.1 hx.1 u
      · exact intertwine K _ _ _ hb.1 hy.1 v
      · exact intertwine K _ _ _ hc.1 hz.1 w)
    rw [we,ws,wi] at hr
    obtain ⟨s,h1,h2⟩ := normalize K hn _ _ dg gd r hr
    refine ⟨(W K).symm (s • W K G), ⟨?_,?_⟩, ?_, ?_, ?_⟩
    all_goals simp only [we,wm,wst,wi,Equiv.apply_symm_apply]
    · exact h1
    · exact h2
    all_goals rw [smul_mul_assoc,mul_smul_comm]; first | rw [u] | rw [v] | rw [w]
  · intro K
    constructor
    · let G : CMat K 2 := !![cI K, cZero K; cZero K, cNeg K (cI K)]
      let D : CMat K 2 := !![cNeg K (cI K), cZero K; cZero K, cI K]
      refine ⟨G,D,?_,?_,?_,?_⟩
      · apply ce <;> simp [G, cI,cAdd,cMul,cNeg,cZero,cOne,OMA.S_mo_431471.sub]
      all_goals
        funext i j
        fin_cases i <;> fin_cases j <;> apply ce <;>
          norm_num [cMatMul,cMatId,finSum,cMatNeg,cMatOfReal,sl2E,G,D,cOfReal,
            cI,cAdd,cMul,cNeg,cZero,cOne,OMA.S_mo_431471.sub,Fin.last]
    · intro G h e
      have l := congrFun (congrFun e 0) 0
      have m := congrFun (congrFun e 0) 1
      norm_num [rMatMul,finSum,sl2E,rMatNeg,Fin.last] at l m
      simp [IsInSL2Real,OMA.S_mo_431471.sub] at h
      rw [l,m] at h
      nlinarith [sq_nonneg (G 1 1)]
  · intro K
    let X : RMat K 3 := !![0,0,0; 0,0,-1; 0,1,0]
    let Y : RMat K 3 := !![0,0,1; 0,0,0; -1,0,0]
    let Z : RMat K 3 := !![0,-1,0; 1,0,0; 0,0,0]
    let A : RMat K 3 := !![2,0,0; 0,0,0; 0,0,-2]
    let B : RMat K 3 := !![0,1,0; 0,0,-2; 0,0,0]
    let D : RMat K 3 := !![0,0,0; 2,0,0; 0,-1,0]
    let P : CMat K 3 := !![1,0,1; -cI K,0,cI K; 0,1,0]
    let T : CMat K 3 := !![p K,q K,0; 0,0,1; p K,-q K,0]
    refine ⟨X,Y,Z,A,B,D,P,T,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    case refine_13 =>
      intro e
      have l := congrFun (congrFun e 0) 1
      simp [B,rMatZero] at l
    all_goals
      first
      | solve | norm_num [rMatTrace,finSum,X,Y,Z,A,B,D,Fin.last]
      | funext i j
        fin_cases i <;> fin_cases j <;>
          norm_num [rMatComm,rMatAdd,rMatNeg,rMatSmul,rMatMul,finSum,X,Y,Z,A,B,D,Fin.last]
    all_goals
      apply ce <;> norm_num [cMatMul,cMatId,cMatAdd,cMatNeg,cMatSmul,cMatOfReal,
        finSum,P,T,X,Y,Z,A,B,D,Fin.last,cAdd,cMul,cNeg,cZero,cOne,cOfReal,
        OMA.S_mo_431471.sub,q,p,cI] <;> ring
