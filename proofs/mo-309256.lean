import OMAStatements.S_mo_309256

namespace OMA.S_mo_309256
noncomputable section
open Polynomial Matrix

/- A determinant obstruction on a polynomial path with equal image endpoints. -/
abbrev YR := Polynomial ℂ

def ss : YR := 1 - 6 * X^2 + 4 * X^3
def rr : YR := X * (1 - X)
def hh : YR := 4 * X * (1 - X) * (3 - 2 * X) * (1 + 2 * X)

theorem path_norm : ss ^ 2 + rr * hh = 1 := by
  unfold ss rr hh
  ring

theorem path_ends :
    ss.eval 0 = 1 ∧ ss.eval 1 = -1 ∧
    rr.eval 0 = 0 ∧ rr.eval 1 = 0 ∧
    hh.eval 0 = 0 ∧ hh.eval 1 = 0 := by
  norm_num [ss, rr, hh]

abbrev Row (k : ℕ) := Fin k ⊕ Fin 1

def flip (n : ℕ) : Matrix (Row n) (Row n) ℂ :=
  fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) 0 0 (-1 : Matrix (Fin 1) (Fin 1) ℂ)

theorem det_flip (n : ℕ) : (flip n).det = -1 := by
  simp [flip, det_fromBlocks_zero₂₁]

def ev (a : ℂ) := evalRingHom a

theorem noOddFrame {n : ℕ} (M N : Matrix (Row n) (Row n) YR)
    (hi : M * N = 1)
    (he : (ev 1).mapMatrix M = flip n * (ev 0).mapMatrix M) : False := by
  have hd : M.det * N.det = 1 := by rw [← det_mul, hi, det_one]
  have hu : IsUnit M.det := isUnit_of_mul_isUnit_left (hd.symm ▸ isUnit_one)
  have hz : M.det.natDegree = 0 := natDegree_eq_zero_of_isUnit hu
  have hc : M.det = C (M.det.coeff 0) := eq_C_of_natDegree_eq_zero hz
  have h := congrArg Matrix.det he
  rw [det_mul, det_flip, ← RingHom.map_det, ← RingHom.map_det, hc] at h
  have h0 : M.det.coeff 0 = 0 := by
    change eval 1 (C (M.det.coeff 0)) = -1 * eval 0 (C (M.det.coeff 0)) at h
    rw [eval_C, eval_C] at h
    linear_combination (1 / 2 : ℂ) * h
  exact hu.ne_zero (by rw [hc, h0, map_zero])

def colY : Matrix (Fin 2) (Fin 1) YR := fun i _ => ![ss, rr] i
def rowY : Matrix (Fin 1) (Fin 2) YR :=
  fun _ j => ![ss, hh] j

theorem paired : rowY * colY = 1 := by
  apply Matrix.ext
  intro i j
  fin_cases i
  fin_cases j
  simp [rowY, colY, mul_apply, Fin.sum_univ_succ, ss, rr, hh]
  ring

theorem row_ends : rowY.map (ev 1) = -(rowY.map (ev 0)) := by
  apply Matrix.ext
  intro i j
  fin_cases j <;> norm_num [rowY, ev, ss, rr, hh]

abbrev Big (n : ℕ) := Fin n ⊕ Fin 2

def StableLine : Prop :=
  ∃ (n : ℕ) (U : Matrix (Big n) (Row n) YR) (V : Matrix (Row n) (Big n) YR),
    U * V = fromBlocks (1 : Matrix (Fin n) (Fin n) YR) 0 0 (colY * rowY) ∧
    U.map (ev 1) = U.map (ev 0)

theorem noStableLine : ¬ StableLine := by
  rintro ⟨n, U, V, huv, hend⟩
  let W := fromBlocks (1 : Matrix (Fin n) (Fin n) YR) 0 0 rowY
  let H := fromBlocks (1 : Matrix (Fin n) (Fin n) YR) 0 0 colY
  have hp : W * H = 1 := by
    simp [W, H, fromBlocks_multiply, paired, fromBlocks_one]
  have hx : U * V = H * W := by
    simp [H, W, fromBlocks_multiply, huv]
  have hw : W.map (ev 1) = flip n * W.map (ev 0) := by
    simp [W, flip, fromBlocks_map, Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_zero _ (map_zero _), fromBlocks_multiply, row_ends]
  apply noOddFrame (W * U) (V * H)
  · rw [← Matrix.mul_assoc, Matrix.mul_assoc W U, hx, ← Matrix.mul_assoc, hp,
      Matrix.one_mul, hp]
  · rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_mul,
      Matrix.map_mul, hw, hend, Matrix.mul_assoc]


section
variable {R : Type} [CommRing R] [IsDomain R] {I : Type}
variable {q : R[X]}

/- Monic division splits the cokernels used below over the coefficient ring. -/
def divideLin (hq : q.Monic) : R[X] →ₗ[R] R[X] where
  toFun p := p /ₘ q
  map_add' x y := by
    apply mul_left_cancel₀ hq.ne_zero
    rw [mul_add]
    linear_combination modByMonic_add_div (x + y) q -
      modByMonic_add_div x q - modByMonic_add_div y q -
      add_modByMonic (q := q) x y
  map_smul' a x := by
    change (a • x) /ₘ q = a • (x /ₘ q)
    apply mul_left_cancel₀ hq.ne_zero
    rw [mul_smul_comm]
    have h := congrArg (fun p : R[X] => a • p) (modByMonic_add_div x q)
    simp only [smul_add] at h
    have h' := modByMonic_add_div (a • x) q
    rw [smul_modByMonic] at h'
    exact add_left_cancel (h'.trans h.symm)

def divideAll (hq : q.Monic) : (I → R[X]) →ₗ[R] (I → R[X]) :=
  LinearMap.pi (fun i => (divideLin hq).comp (LinearMap.proj i))

theorem div_exact (hq : q.Monic) (x : I → R[X]) :
    divideAll hq (q • x) = x := by
  funext i
  exact mul_divByMonic_cancel_left _ hq

theorem div_rem (hq : q.Monic) (x : I → R[X]) :
    (fun i => (x i) %ₘ q) + q • divideAll hq x = x := by
  funext i
  exact modByMonic_add_div _ _

abbrev CokerBase {J : Type} (f : (J → R[X]) →ₗ[R[X]] (I → R[X])) :=
  (I → R[X]) ⧸ (f.restrictScalars R).range

variable [Fintype I]

theorem splitCoker (hq : q.Monic)
    (f g : (I → R[X]) →ₗ[R[X]] (I → R[X]))
    (hgf : ∀ x, g (f x) = q • x) :
    Module.Projective R (CokerBase f) := by
  let M := (f.restrictScalars R).range
  let d := (divideAll hq).comp (g.restrictScalars R)
  let r := LinearMap.id - (f.restrictScalars R).comp d
  have hr : M ≤ r.ker := by
    rintro _ ⟨x, rfl⟩
    change f x - f (divideAll hq (g (f x))) = 0
    rw [hgf, div_exact, sub_self]
  refine Module.Projective.of_split (M.liftQ r hr) M.mkQ ?_
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := M.mkQ_surjective x
  change M.mkQ (M.liftQ r hr (Submodule.Quotient.mk y)) = M.mkQ y
  rw [Submodule.liftQ_apply]
  change M.mkQ (y - f (d y)) = M.mkQ y
  rw [map_sub, sub_eq_self, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨d y, rfl⟩

theorem finiteCoker {J : Type} (hq : q.Monic)
    (f : (J → R[X]) →ₗ[R[X]] (I → R[X])) (g : (I → R[X]) →ₗ[R[X]] (J → R[X]))
    (hfg : ∀ x, f (g x) = q • x) :
    Module.Finite R (CokerBase f) := by
  let M := (f.restrictScalars R).range
  let D := degreeLT R q.natDegree
  let : Module.Finite R D := Module.Finite.equiv (degreeLTEquiv R q.natDegree).symm
  let s : (I → D) →ₗ[R] (I → R[X]) :=
    LinearMap.pi (fun i => D.subtype.comp (LinearMap.proj i))
  apply Module.Finite.of_surjective (M.mkQ.comp s)
  intro x
  obtain ⟨y, rfl⟩ := M.mkQ_surjective x
  have hy (i : I) : (y i) %ₘ q ∈ D := by
    rw [mem_degreeLT, ← degree_eq_natDegree hq.ne_zero]
    exact degree_modByMonic_lt _ hq
  refine ⟨fun i => ⟨_, hy i⟩, ?_⟩
  change M.mkQ (fun i => y i %ₘ q) = M.mkQ y
  have h := congrArg M.mkQ (div_rem hq y)
  rw [map_add, ← hfg] at h
  have hh : M.mkQ (f (g (divideAll hq y))) = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨_, rfl⟩
  rwa [hh, add_zero] at h

end
/- The eleven source variables, binary forms and generators of the subalgebra. -/
abbrev S := MvPolynomial (Fin 11) ℂ
abbrev B := MvPolynomial (Fin 4) ℂ
abbrev Binary := MvPolynomial (Fin 2) B

def norm3 {R : Type} [CommRing R] (v : Fin 3 → R) : R :=
  v 0 ^ 2 + v 1 * v 2

def gamma {R : Type} [CommRing R] (v : Fin 3 → R) : Fin 4 → R :=
  ![v 1 ^ 2, v 0 * v 1, v 0 * v 2, v 2 ^ 2]

def gram {R : Type} [CommRing R] (z : Fin 4 → R) : Matrix (Fin 3) (Fin 3) R :=
  let w := z 1 * z 2 + z 0 * z 3
  !![1 - w, z 1, z 2; z 1, z 0, w; z 2, w, z 3]

def bil : Matrix (Fin 3) (Fin 3) S :=
  let h : S := MvPolynomial.C (2⁻¹ : ℂ)
  !![1, 0, 0; 0, 0, h; 0, h, 0]

def bilInv : Matrix (Fin 3) (Fin 3) S := !![1,0,0; 0,0,2; 0,2,0]

def proj3 (z : Fin 4 → S) := gram z * bil

def correct (x : Matrix (Fin 3) (Fin 3) S) := 3 * x ^ 2 - 2 * x ^ 3

def tau (z : Fin 4 → S) : Fin 4 → S :=
  let d := correct (correct (correct (proj3 z))) * bilInv
  ![d 1 1, d 0 1, d 0 2, d 2 2]

structure Forms where
  G : Binary
  F : Fin 3 → Binary

def subBin {R : Type} [CommRing R] [Algebra ℂ R]
    (z : Fin 4 → R) (w : Fin 2 → R) : Binary →+* R :=
  MvPolynomial.eval₂Hom (MvPolynomial.aeval z).toRingHom w

def beta (v : Fin 3 → ℂ) (w : Fin 2 → ℂ) := v 2 * w 0 - v 0 * w 1

def Good (d : Forms) : Prop :=
  d.G.IsHomogeneous 8 ∧ (∀ i, (d.F i).IsHomogeneous 7) ∧
  (∀ (z : Fin 4 → ℂ) (w : Fin 2 → ℂ), w ≠ 0 → subBin z w d.G = 0 →
    norm3 (fun i => subBin z w (d.F i)) ≠ 0) ∧
  (∀ (v : Fin 3 → ℂ) (w : Fin 2 → ℂ), norm3 v = 1 →
    subBin (gamma v) w d.G = beta v w ^ 8 ∧
    (beta v w = 0 → ∃ a : ℂ, ∀ i, subBin (gamma v) w (d.F i) = a * v i))

def sx (i : Fin 11) : S := MvPolynomial.X i

def src : Fin 3 → S := ![sx 0, sx 1, sx 2]
def u : S := norm3 src - 1
def zv : Fin 4 → S := gamma src + u • ![sx 3, sx 4, sx 5, sx 6]

def wv : Fin 2 → S :=
  ![(1-u) * (sx 0 * sx 7 + sx 1 * (u * sx 8)) + u * sx 9,
    (1-u) * (sx 2 * sx 7 - sx 0 * (u * sx 8)) + u * sx 10]

def eta : Fin 2 → S :=
  ![-u * sx 7 + sx 0 * sx 9 + sx 1 * sx 10,
    -u * (u * sx 8) + sx 2 * sx 9 - sx 0 * sx 10]

def subSrc : Binary →+* S := subBin (tau zv) wv

def ell (d : Forms) : Fin 3 → S := fun i => src i - subSrc (d.F i)

def quotientIf (q p : S) : S := by
  classical
  exact if h : q ∣ p then Classical.choose h else 0

def divided (d : Forms) (i : Fin 3) : S :=
  quotientIf u (((1 - proj3 zv).mulVec (ell d)) i)

def jj (d : Forms) : S := quotientIf (u ^ 8) (subSrc d.G)

def minorAt {R : Type} [CommRing R] (z : Fin 4 → R) (i j k l : Fin 3) : R :=
  gram z i k * gram z j l - gram z i l * gram z j k

abbrev Ix := Unit ⊕ Fin 4 ⊕ Fin 3 ⊕ Unit ⊕ Fin 2
abbrev BasePol := MvPolynomial Ix ℂ
def iu : Ix := .inl ()
def iz (i : Fin 4) : Ix := .inr (.inl i)
def il (i : Fin 3) : Ix := .inr (.inr (.inl i))
def ij : Ix := .inr (.inr (.inr (.inl ())))
def ie (i : Fin 2) : Ix := .inr (.inr (.inr (.inr i)))

def ground (d : Forms) : Ix → S :=
  Sum.elim (fun _ => u) (Sum.elim zv (Sum.elim (ell d) (Sum.elim (fun _ => jj d) eta)))

def gens (d : Forms) : Set S :=
  Set.range (ground d) ∪ Set.range (divided d) ∪
    {p | ∃ i j k l, p = quotientIf u (minorAt zv i j k l)}

def A (d : Forms) : Subalgebra ℂ S := Algebra.adjoin ℂ (gens d)

def ExactDiv (d : Forms) : Prop :=
  subSrc d.G = u ^ 8 * jj d ∧
  (∀ i, (1 - proj3 zv).mulVec (ell d) i = u * divided d i) ∧
  (∀ i j k l, minorAt zv i j k l = u * quotientIf u (minorAt zv i j k l))

/- The path ring and the two specializations in the certificate. -/
def loopSub : B →ₐ[ℂ] YR := MvPolynomial.aeval (gamma ![ss, rr, hh])

abbrev LoopRing := loopSub.range

def line {R : Type} [CommRing R] (z : Fin 4 → R) : Matrix (Fin 2) (Fin 2) R :=
  let w := z 1 * z 2 + z 0 * z 3
  !![1 - w, z 2; z 1, w]

def lineB : Matrix (Fin 2) (Fin 2) B := line MvPolynomial.X
def lineK := lineB.map loopSub.rangeRestrict

theorem loop_ends (x : LoopRing) : ev 1 x.val = ev 0 x.val := by
  obtain ⟨y, hy⟩ := x.property
  rw [← hy]
  let evalAlgHom (a : ℂ) : YR →ₐ[ℂ] ℂ :=
    { ev a with commutes' := fun _ => eval_C }
  have h : (evalAlgHom (1 : ℂ)).comp loopSub = (evalAlgHom (0 : ℂ)).comp loopSub := by
    apply MvPolynomial.algHom_ext
    intro i
    change eval 1 (loopSub (MvPolynomial.X i)) = eval 0 (loopSub (MvPolynomial.X i))
    simp only [loopSub, MvPolynomial.aeval_X]
    fin_cases i
    · change eval 1 (rr ^ 2) = eval 0 (rr ^ 2)
      norm_num [rr]
    · change eval 1 (ss * rr) = eval 0 (ss * rr)
      norm_num [rr]
    · change eval 1 (ss * hh) = eval 0 (ss * hh)
      norm_num [hh]
    · change eval 1 (hh ^ 2) = eval 0 (hh ^ 2)
      norm_num [hh]
  exact DFunLike.congr_fun h y

theorem line_special :
    lineK.map (fun t : LoopRing => t.val) = colY * rowY := by
  apply Matrix.ext
  intro i j
  change loopSub (lineB i j) = (colY * rowY) i j
  fin_cases i <;> fin_cases j <;>
    simp [lineB, line, loopSub, gamma, colY, rowY, Matrix.mul_apply,
      ss, rr, hh] <;> ring

abbrev RatU := FractionRing B[X]
def incB : B[X] →+* RatU := algebraMap _ _
def loopPoly : B[X] →+* LoopRing[X] :=
  Polynomial.mapRingHom loopSub.rangeRestrict.toRingHom

structure Chart (R : Type) [CommRing R] where
  par : R
  p : Matrix (Fin 2) (Fin 2) R
  nz : par ≠ 0
  idem : ∃ D, p * p - p = par • D
  gen : R →+* RatU
  spec : R →+* LoopRing[X]
  par_gen : gen par = incB X
  par_spec : spec par = X
  p_spec : p.map spec = lineK.map C
  clear : ∀ a, ∃ (b : B[X]) (d : ℕ),
    incB b = incB (X ^ d) * gen a ∧ loopPoly b = X ^ d * spec a

def StableK : Prop :=
  ∃ (n : ℕ) (U : Matrix (Big n) (Row n) LoopRing) (V : Matrix (Row n) (Big n) LoopRing),
    U * V = fromBlocks (1 : Matrix (Fin n) (Fin n) LoopRing) 0 0 lineK

theorem toStableLine (h : StableK) : StableLine := by
  obtain ⟨n, U, V, huv⟩ := h
  let f : LoopRing →+* YR := loopSub.range.val.toRingHom
  refine ⟨n, U.map f, V.map f, ?_, ?_⟩
  · rw [← Matrix.map_mul, huv, fromBlocks_map, Matrix.map_one _ (map_zero f) (map_one f),
        Matrix.map_zero _ (map_zero f), Matrix.map_zero _ (map_zero f)]
    exact congrArg (fun z => fromBlocks (1 : Matrix (Fin n) (Fin n) YR) 0 0 z) line_special
  · apply Matrix.ext
    intro i j
    exact loop_ends (U i j)

theorem noStableK : ¬ StableK := fun h => noStableLine (toStableLine h)

theorem rank_count :
    (∑ i ∈ Finset.range 21, ((i + 1 - (i + 1 - 8) : ℕ) - (i + 1 - 14))) = 112 := by
  decide

/- A presentation on the divisor and clearing matrices over the punctured line. -/
abbrev Sq (n : ℕ) (R : Type) := Matrix (Big n) (Big n) R

def corner {R : Type} [CommRing R] (n : ℕ) (p : Matrix (Fin 2) (Fin 2) R) :
    Sq n R := fromBlocks 0 0 0 p

structure Presents {R : Type} [CommRing R] (a : R) (p : Matrix (Fin 2) (Fin 2) R)
    {n : ℕ} (F G : Sq n R) : Prop where
  fg : F * G = a • (1 : Sq n R)
  gf : G * F = a • (1 : Sq n R)
  kills : ∃ D, corner n p * F = a • D
  span : ∃ T, 1 - corner n p = F * T

theorem applyPres {R R' : Type} [CommRing R] [CommRing R']
    (f : R →+* R') {a : R} {p : Matrix (Fin 2) (Fin 2) R} {n : ℕ}
    {F G : Sq n R} (hp : Presents a p F G) :
    Presents (f a) (p.map f) (F.map f) (G.map f) := by
  have hsm (x : R) (Y : Sq n R) : (x • Y).map f = f x • Y.map f := by
    apply Matrix.ext
    intro i j
    exact map_mul f _ _
  have hcorn : (corner n p).map f = corner n (p.map f) := by
    simp only [corner, fromBlocks_map, Matrix.map_zero f (map_zero f)]
  have ho : (1 : Sq n R).map f = 1 := Matrix.map_one f (map_zero f) (map_one f)
  constructor
  · rw [← Matrix.map_mul, hp.fg, hsm, ho]
  · rw [← Matrix.map_mul, hp.gf, hsm, ho]
  · obtain ⟨D,hD⟩ := hp.kills
    exact ⟨D.map f, by rw [← hcorn, ← Matrix.map_mul, hD, hsm]⟩
  · obtain ⟨T,hT⟩ := hp.span
    refine ⟨T.map f, ?_⟩
    rw [← hcorn, ← Matrix.map_mul, ← hT]
    change 1 - f.mapMatrix (corner n p) = f.mapMatrix (1 - corner n p)
    rw [map_sub, map_one]

theorem clearMat {R : Type} [CommRing R] (c : Chart R) {n : ℕ} (F : Sq n R) :
    ∃ (d : ℕ) (D : Sq n B[X]),
      D.map incB = incB (X ^ d) • F.map c.gen ∧
      D.map loopPoly = (X ^ d : LoopRing[X]) • F.map c.spec := by
  classical
  choose b k hk using fun i j => c.clear (F i j)
  let d := Finset.univ.sup (fun i => Finset.univ.sup (k i))
  have hle (i j : Big n) : k i j ≤ d := by
    exact le_trans (Finset.le_sup (f := k i) (Finset.mem_univ j))
      (Finset.le_sup (f := fun a => Finset.univ.sup (k a)) (Finset.mem_univ i))
  refine ⟨d, Matrix.of (fun i j => X ^ (d - k i j) * b i j), ?_, ?_⟩
  · apply Matrix.ext
    intro i j
    change incB (X ^ (d - k i j) * b i j) = incB (X ^ d) * c.gen (F i j)
    rw [map_mul, (hk i j).1, ← mul_assoc, ← map_mul, ← pow_add, Nat.sub_add_cancel (hle i j)]
  · apply Matrix.ext
    intro i j
    change loopPoly (X ^ (d - k i j) * b i j) = X ^ d * c.spec (F i j)
    have hx : loopPoly X = X := Polynomial.map_X _
    rw [map_mul, (hk i j).2, map_pow, hx, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (hle i j)]

theorem clearProd {R : Type} [CommRing R] (c : Chart R)
    {n : ℕ} {F G : Sq n R} {D E : Sq n B[X]} {d e : ℕ}
    (hd : D.map incB = incB (X ^ d) • F.map c.gen)
    (he : E.map incB = incB (X ^ e) • G.map c.gen)
    (hfg : F * G = c.par • (1 : Sq n R)) :
    D * E = (X ^ (d + e + 1) : B[X]) • (1 : Sq n B[X]) := by
  have h (Y : Sq n R) : (c.par • Y).map c.gen = incB X • Y.map c.gen := by
    rw [← c.par_gen]
    apply Matrix.ext
    intro i j
    exact map_mul c.gen c.par (Y i j)
  have hi : Function.Injective incB := IsFractionRing.injective _ _
  have heq : (D * E).map incB = ((X ^ (d + e + 1) : B[X]) • (1 : Sq n B[X])).map incB := by
    rw [Matrix.map_mul, hd, he, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.map_mul, hfg,
      h, Matrix.map_one _ (map_zero _) (map_one _), smul_smul, smul_smul,
      ← map_mul, ← map_mul, ← pow_add, ← pow_succ]
    apply Matrix.ext
    intro i j
    have h1 := Matrix.map_one (n := Big n) incB (map_zero _) (map_one _)
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul,
      show incB ((1 : Sq n B[X]) i j) = (1 : Sq n RatU) i j from congrFun (congrFun h1 i) j]
  apply Matrix.ext
  intro i j
  exact hi (congrArg (fun A => A i j) heq)

theorem matrixCoker {n : ℕ} (D E : Sq n B[X]) (k : ℕ)
    (h1 : D * E = (X ^ k : B[X]) • (1 : Sq n B[X]))
    (h2 : E * D = (X ^ k : B[X]) • (1 : Sq n B[X])) :
    Module.Finite B (CokerBase D.mulVecLin) ∧ Module.Projective B (CokerBase D.mulVecLin) := by
  constructor
  · apply finiteCoker (monic_X_pow k) D.mulVecLin E.mulVecLin
    intro x
    rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, h1, smul_mulVec, one_mulVec]
  · apply splitCoker (monic_X_pow k) D.mulVecLin E.mulVecLin
    intro x
    rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, h2, smul_mulVec, one_mulVec]

/- The idempotent presenting the modification of a free module. -/
abbrev Dup := Fin 2 ⊕ Fin 2
abbrev Two (R : Type) := Matrix (Fin 2) (Fin 2) R

section
variable {R : Type} [CommRing R]
def embedJ (a : R) (p : Two R) : Matrix (Fin 2) Dup R :=
  Matrix.fromCols (1 - p) (a • (1 : Two R))

def liftS (a : R) (p : Two R) : Matrix Dup (Fin 2) R :=
  Matrix.fromRows (a • (1 : Two R)) p

def elemH (a : R) (p D : Two R) : Matrix Dup Dup R :=
  fromBlocks (1 - p) (a • (1 : Two R)) (-D) p

theorem j_s (a : R) (p : Two R) : embedJ a p * liftS a p = a • (1 : Two R) := by
  simp [embedJ, liftS, fromCols_mul_fromRows, smul_sub]

theorem blockScale {I J K L : Type} (a : R) (W : Matrix I J R) (X : Matrix I K R)
    (Y : Matrix L J R) (Z : Matrix L K R) :
    a • fromBlocks W X Y Z = fromBlocks (a • W) (a • X) (a • Y) (a • Z) := by
  apply Matrix.ext
  intro i j
  cases i <;> cases j <;> rfl

theorem s_j {a : R} {p D : Two R} (hp : p * p - p = a • D) :
    liftS a p * embedJ a p = a • elemH a p D := by
  have h : p * (1 - p) = a • (-D) := by
    rw [Matrix.mul_sub, Matrix.mul_one, smul_neg, ← hp, neg_sub]
  rw [embedJ, liftS, elemH, fromRows_mul_fromCols, blockScale, h]
  simp

variable [IsDomain R]

theorem cancelMat {I J : Type} {a : R} (ha : a ≠ 0)
    {M N : Matrix I J R} (he : a • M = a • N) : M = N := by
  apply Matrix.ext
  intro i j
  exact mul_left_cancel₀ ha (congrArg (fun Z => Z i j) he)

theorem j_h {a : R} {p D : Two R} (ha : a ≠ 0) (hp : p * p - p = a • D) :
    embedJ a p * elemH a p D = embedJ a p := by
  apply cancelMat ha
  rw [← Matrix.mul_smul, ← s_j hp, ← Matrix.mul_assoc, j_s, Matrix.smul_mul, Matrix.one_mul]

theorem h_s {a : R} {p D : Two R} (ha : a ≠ 0) (hp : p * p - p = a • D) :
    elemH a p D * liftS a p = liftS a p := by
  apply cancelMat ha
  rw [← Matrix.smul_mul, ← s_j hp, Matrix.mul_assoc, j_s, Matrix.mul_smul, Matrix.mul_one]

theorem h_h {a : R} {p D : Two R} (ha : a ≠ 0) (hp : p * p - p = a • D) :
    elemH a p D * elemH a p D = elemH a p D := by
  apply cancelMat ha
  rw [← Matrix.smul_mul, ← s_j hp, Matrix.mul_assoc, j_h ha hp, s_j hp]

end
abbrev Wide (n : ℕ) := Fin n ⊕ Dup

def stab {R : Type} [CommRing R] (n : ℕ) {I J : Type} (M : Matrix I J R) :
    Matrix (Fin n ⊕ I) (Fin n ⊕ J) R :=
  fromBlocks (1 : Matrix (Fin n) (Fin n) R) 0 0 M

def shifted {R : Type} [CommRing R] (n : ℕ) (a : R) (p : Two R) :
    Matrix (Wide n) (Big n) R :=
  fromBlocks (a • (1 : Matrix (Fin n) (Fin n) R)) 0 0 (liftS a p)

theorem presentOfStable {R : Type} [CommRing R] [IsDomain R] {a : R} {p D : Two R}
    (ha : a ≠ 0) (hp : p * p - p = a • D) {n : ℕ}
    (U : Matrix (Wide n) (Big n) R) (V : Matrix (Big n) (Wide n) R)
    (huv : U * V = stab n (elemH a p D)) (hvu : V * U = 1) :
    Presents a p (stab n (embedJ a p) * U) (V * shifted n a p) := by
  let J := stab n (embedJ a p)
  let S' := shifted n a p
  have hj : J * (U * V) = J := by
    rw [huv]
    simp [J, stab, fromBlocks_multiply, j_h ha hp]
  have hjs : J * S' = a • 1 := by
    simp only [J, S', stab, shifted, fromBlocks_multiply, j_s, ← fromBlocks_one
      (l := Fin n) (m := Fin 2) (α := R), blockScale]
    simp
  have hsj : S' * J = a • (U * V) := by
    rw [huv]
    simp only [J, S', stab, shifted, fromBlocks_multiply, s_j hp, blockScale]
    simp
  change Presents a p (J * U) (V * S')
  constructor
  · rw [← Matrix.mul_assoc, Matrix.mul_assoc J U, hj, hjs]
  · rw [← Matrix.mul_assoc, Matrix.mul_assoc V S', hsj, Matrix.mul_smul,
      ← Matrix.mul_assoc V U, hvu, Matrix.one_mul, Matrix.smul_mul, hvu]
  · let K := Matrix.fromCols (-D) p
    have hk : p * embedJ a p = a • K := by
      have h : p * (1 - p) = a • (-D) := by
        rw [Matrix.mul_sub, Matrix.mul_one, smul_neg, ← hp, neg_sub]
      rw [embedJ, mul_fromCols, h, Matrix.mul_smul, Matrix.mul_one]
      apply Matrix.ext
      intro i j
      cases j <;> rfl
    refine ⟨fromBlocks (0 : Matrix (Fin n) (Fin n) R) 0 0 K * U, ?_⟩
    rw [← Matrix.mul_assoc, ← Matrix.smul_mul]
    simp [J, corner, stab, fromBlocks_multiply, hk, blockScale]
  · let T := Matrix.fromRows (1 : Two R) (0 : Two R)
    refine ⟨V * stab n T, ?_⟩
    rw [← Matrix.mul_assoc, Matrix.mul_assoc J U, hj]
    have ht : embedJ a p * T = 1 - p := by
      simp [T, embedJ, fromCols_mul_fromRows]
    simp only [J, stab, fromBlocks_multiply, ht, corner, Matrix.one_mul, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add]
    apply Matrix.ext
    intro i j
    cases i <;> cases j <;> simp [Matrix.one_apply]

section
variable {I : Type} [Fintype I] [DecidableEq I]
/- Stable freeness. Use a polynomial path with a unit leading coefficient,
   then compare two quotients by the same submodule. -/
def weight (w : I → ℕ) (d : I →₀ ℕ) : ℕ := ∑ i, w i * d i

theorem getWeights (s : Finset (I →₀ ℕ)) :
    ∃ w : I → ℕ, (∀ i, 0 < w i) ∧ Set.InjOn (weight w) s := by
  have aux (t : Finset I) :
      ∃ w : I → ℕ, (∀ i, 0 < w i) ∧
      ∀ a ∈ s, ∀ b ∈ s, weight w a = weight w b → ∀ i ∈ t, a i = b i := by
    induction t using Finset.induction_on with
    | empty => exact ⟨fun _ => 1, fun _ => Nat.one_pos, by simp⟩
    | @insert j t _ ih =>
      obtain ⟨w, hw, h⟩ := ih
      let b := s.sup (weight w) + 1
      have hb (a) (ha : a ∈ s) : weight w a < b :=
        Nat.lt_succ_of_le (Finset.le_sup (f := weight w) ha)
      let v := fun i => w i + if i = j then b else 0
      have he (x : I →₀ ℕ) : weight v x = weight w x + b * x j := by
        simp [weight, v, add_mul, Finset.sum_add_distrib, ite_mul]
      refine ⟨v, fun i => Nat.add_pos_left (hw i) _, ?_⟩
      intro a ha c hc heq
      rw [he, he] at heq
      have eq : a j = c j := by
        have h1 := hb a ha
        have h2 := hb c hc
        rcases lt_trichotomy (a j) (c j) with hlt | he | hlt
        · have ht := Nat.mul_le_mul_left b hlt
          rw [Nat.mul_succ] at ht
          omega
        · exact he
        · have ht := Nat.mul_le_mul_left b hlt
          rw [Nat.mul_succ] at ht
          omega
      rw [eq] at heq
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact eq
      · exact h a ha c hc (Nat.add_right_cancel heq) i hi
  obtain ⟨w, hw, h⟩ := aux Finset.univ
  exact ⟨w, hw, fun a ha b hb he => Finsupp.ext fun i => h a ha b hb he i (Finset.mem_univ i)⟩
end

section
variable {R : Type} [CommRing R] [IsDomain R] [Algebra ℂ R]

theorem leadTerm {m : ℕ} (w : Fin m → ℕ) (hw : ∀ i, 0 < w i)
    (v : Fin m → R) (d : Fin m →₀ ℕ) (a : ℂ) (ha : a ≠ 0) :
    let p := MvPolynomial.aeval (fun i => (X : R[X]) ^ w i + C (v i))
      (MvPolynomial.monomial d a)
    p.natDegree = weight w d ∧ IsUnit p.leadingCoeff := by
  let f (i : Fin m) := (X : R[X]) ^ w i + C (v i)
  have hf (i) : (f i).Monic := monic_X_pow_add_C _ (hw i).ne'
  have hd (i) : (f i).natDegree = w i := by
    simp [f]
  have hdeg : (d.prod fun i k => (f i)^k).natDegree = weight w d := by
    rw [Finsupp.prod, natDegree_prod _ _ (fun i _ => pow_ne_zero _ (hf i).ne_zero)]
    simp only [natDegree_pow, hd, weight]
    simp_rw [show ∀ i, d i * w i = w i * d i from fun _ => mul_comm _ _]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    simp [Finsupp.notMem_support_iff.mp hi]
  have hm : (d.prod fun i k => (f i)^k).Monic := by
    rw [Finsupp.prod]
    exact monic_prod_of_monic _ _ fun i _ => (hf i).pow _
  let z := algebraMap ℂ R a
  have hz : IsUnit z := (isUnit_iff_ne_zero.mpr ha).map _
  dsimp only
  rw [MvPolynomial.aeval_monomial]
  change (C z * (d.prod fun i k => (f i)^k)).natDegree = _ ∧
    IsUnit (C z * (d.prod fun i k => (f i)^k)).leadingCoeff
  rw [natDegree_mul (C_ne_zero.mpr hz.ne_zero) hm.ne_zero, natDegree_C, zero_add, hdeg,
      leadingCoeff_mul, leadingCoeff_C, hm.leadingCoeff, mul_one]
  exact ⟨rfl, hz⟩

theorem monicPath {m : ℕ} (e : R ≃ₐ[ℂ] MvPolynomial (Fin m) ℂ)
    (a : R) (ha : a ≠ 0) :
    ∃ f : R →+* R[X], (∀ r, constantCoeff (f r) = r) ∧ IsUnit (f a).leadingCoeff := by
  let p := e a
  have hp : p ≠ 0 := (map_ne_zero_iff e e.injective).mpr ha
  obtain ⟨w, hw, hinj⟩ := getWeights p.support
  let v (i : Fin m) := e.symm (MvPolynomial.X i)
  let g : MvPolynomial (Fin m) ℂ →ₐ[ℂ] R[X] := MvPolynomial.aeval (fun i => (X : R[X]) ^ w i + C (v i))
  refine ⟨(g.comp e.toAlgHom).toRingHom, ?_, ?_⟩
  · let ε : R[X] →ₐ[ℂ] R :=
      { constantCoeff with commutes' := by intro z; change constantCoeff (C (algebraMap ℂ R z)) = _; simp }
    have h : ε.comp g = e.symm.toAlgHom := by
      apply MvPolynomial.algHom_ext
      intro i
      change constantCoeff (g (MvPolynomial.X i)) = v i
      simp [g, (hw i).ne]
    intro r
    change constantCoeff (g (e r)) = r
    exact (DFunLike.congr_fun h (e r)).trans (e.symm_apply_apply r)
  · change IsUnit (g p).leadingCoeff
    let t (d : Fin m →₀ ℕ) := g (MvPolynomial.monomial d (MvPolynomial.coeff d p))
    have ht (d) (hd : d ∈ p.support) :
        (t d).natDegree = weight w d ∧ IsUnit (t d).leadingCoeff :=
      leadTerm w hw v d _ (MvPolynomial.mem_support_iff.mp hd)
    obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image p.support (weight w)
      (MvPolynomial.support_nonempty.mpr hp)
    have hsum : g p = ∑ i ∈ p.support, t i := by
      conv_lhs => rw [MvPolynomial.as_sum p, map_sum]
    have hlt (i) (hi : i ∈ p.support.erase j) : (t i).degree < (t j).degree := by
      obtain ⟨ne,hi'⟩ := Finset.mem_erase.mp hi
      have hj0 : t j ≠ 0 := leadingCoeff_ne_zero.mp (ht j hj).2.ne_zero
      have hi0 : t i ≠ 0 := leadingCoeff_ne_zero.mp (ht i hi').2.ne_zero
      rw [degree_eq_natDegree hi0, degree_eq_natDegree hj0, (ht i hi').1, (ht j hj).1]
      exact WithBot.coe_lt_coe.mpr (lt_of_le_of_ne (hmax i hi') (fun he => ne (hinj hi' hj he)))
    rw [hsum, ← Finset.sum_erase_add _ t hj, leadingCoeff_add_of_degree_lt]
    · exact (ht j hj).2
    · apply lt_of_le_of_lt (degree_sum_le _ _)
      have hb := bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr (leadingCoeff_ne_zero.mp (ht j hj).2.ne_zero))
      apply (Finset.sup_lt_iff hb).mpr
      exact hlt
end

section
variable {R : Type} [CommRing R] [IsDomain R]
variable {I J : Type} [Fintype I] [Fintype J]

theorem clearFrac (U : Matrix I J (FractionRing R)) :
    ∃ (a : R) (A : Matrix I J R), a ≠ 0 ∧
    A.map (algebraMap R (FractionRing R)) = algebraMap R (FractionRing R) a • U := by
  classical
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors R)
    Finset.univ (fun ij : I × J => U ij.1 ij.2)
  choose v hv using fun i j => hb (i,j) (Finset.mem_univ _)
  refine ⟨b.val, Matrix.of v, nonZeroDivisors.ne_zero b.property, ?_⟩
  apply Matrix.ext
  intro i j
  exact (hv i j).trans (Algebra.smul_def _ _)

omit [IsDomain R] [Fintype I] [Fintype J] in
theorem map_inj_mat {K : Type} [CommRing K] (f : R →+* K) (hf : Function.Injective f)
    {A B : Matrix I J R} (h : A.map f = B.map f) : A = B := by
  exact Matrix.ext fun i j => hf (congrArg (fun M => M i j) h)

omit [IsDomain R] [Fintype I] [Fintype J] in
theorem map_scale {K : Type} [CommRing K] (f : R →+* K) (r : R) (A : Matrix I J R) :
    (r • A).map f = f r • A.map f := by
  exact Matrix.ext fun i j => map_mul f r (A i j)

theorem fieldSplit {K : Type} [Field K] [DecidableEq I] (P : Matrix I I K) (hp : P * P = P) :
    ∃ (r : ℕ) (U : Matrix (Fin r) I K) (V : Matrix I (Fin r) K), U * V = 1 ∧ V * U = P := by
  let g := P.mulVecLin
  have h : ∀ x : g.range, P *ᵥ x.val = x.val := by
    rintro ⟨_, y, rfl⟩
    exact (mulVec_mulVec y P P).trans (by rw [hp]; rfl)
  let e := (Module.finBasis K g.range).equivFun
  let u := e.toLinearMap.comp g.rangeRestrict
  let v := g.range.subtype.comp e.symm.toLinearMap
  refine ⟨_, LinearMap.toMatrix' u, LinearMap.toMatrix' v, ?_, ?_⟩
  · apply Matrix.mulVec_injective
    funext x
    rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, one_mulVec]
    have hx : g.rangeRestrict (e.symm x).val = e.symm x := Subtype.ext (h _)
    change e (g.rangeRestrict (e.symm x).val) = x
    rw [hx, e.apply_symm_apply]
  · apply Matrix.mulVec_injective
    funext x
    rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
    change (e.symm (e (g.rangeRestrict x))).val = _
    rw [e.symm_apply_apply]
    rfl

theorem genericSplit [DecidableEq I] (P : Matrix I I R) (hp : P * P = P) :
    ∃ (a : R) (r : ℕ) (A : Matrix (Fin r) I R) (D : Matrix I (Fin r) R),
      a ≠ 0 ∧ A * D = a • 1 ∧ D * A = a • P := by
  let f := algebraMap R (FractionRing R)
  have hf : Function.Injective f := IsFractionRing.injective _ _
  obtain ⟨r, U, V, hu, hv⟩ := fieldSplit (P.map f) (by rw [← Matrix.map_mul, hp])
  obtain ⟨a, A, ha, hA⟩ := clearFrac U
  obtain ⟨b, D, hb, hD⟩ := clearFrac V
  refine ⟨a*b, r, A, D, mul_ne_zero ha hb, map_inj_mat f hf ?_, map_inj_mat f hf ?_⟩
  · rw [Matrix.map_mul, hA, hD, Matrix.smul_mul, Matrix.mul_smul, hu, smul_smul,
      map_scale, map_mul, Matrix.map_one f (map_zero _) (map_one _)]
  · rw [Matrix.map_mul, hD, hA, Matrix.smul_mul, Matrix.mul_smul, hv, smul_smul,
      map_scale, map_mul, mul_comm (f b) (f a)]
end
def StablyFree (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] : Prop :=
  ∃ n k : ℕ, Nonempty ((Fin k → R) ≃ₗ[R] ((Fin n → R) × M))

section
variable {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]

theorem splitFree (R N : Type) [CommRing R] [AddCommGroup N] [Module R N]
    [Module.Finite R N] [Module.Projective R N] :
    ∃ (m : ℕ) (f : (Fin m → R) →ₗ[R] N), Nonempty ((Fin m → R) ≃ₗ[R] (f.ker × N)) := by
  obtain ⟨m, f, g, _, _, h⟩ := Module.Finite.exists_comp_eq_id_of_projective R N
  have hfg (x : N) : f (g x) = x := DFunLike.congr_fun h x
  let s := (LinearMap.id - g.comp f).codRestrict f.ker (by
    intro x
    change f (x - g (f x)) = 0
    rw [map_sub, hfg, sub_self])
  refine ⟨m, f, ⟨LinearEquiv.ofBijective (s.prod f) ⟨?_, ?_⟩⟩⟩
  · intro x y hxy
    have h1 : x - g (f x) = y - g (f y) := congrArg (fun p => p.1.val) hxy
    have h2 : f x = f y := congrArg Prod.snd hxy
    rw [h2] at h1
    exact sub_left_inj.mp h1
  · rintro ⟨x,y⟩
    have h1 : f (x.val + g y) = y := by
      rw [map_add, show f x.val = 0 from x.property, zero_add, hfg]
    refine ⟨x.val + g y, Prod.ext (Subtype.ext ?_) h1⟩
    change x.val + g y - g (f (x.val + g y)) = x.val
    rw [h1, add_sub_cancel_right]

theorem absorb [Module.Finite R N] [Module.Projective R N]
    {r : ℕ} (e : (N × (Fin r → R)) ≃ₗ[R] (N × M)) : StablyFree R M := by
  obtain ⟨m, f, ⟨t⟩⟩ := splitFree R N
  let h := LinearEquiv.piCongrLeft R (fun _ : Fin m ⊕ Fin r => R) finSumFinEquiv.symm
  let h' := LinearEquiv.sumPiEquivProdPi R (Fin m) (Fin r) (fun _ => R)
  refine ⟨m, m + r, ⟨(h.trans h').trans (?_ : ((Fin m → R) × (Fin r → R)) ≃ₗ[R] ((Fin m → R) × M))⟩⟩
  exact (t.prodCongr (LinearEquiv.refl R _)).trans
    ((LinearEquiv.prodAssoc R _ _ _).trans
    (((LinearEquiv.refl R f.ker).prodCongr e).trans
    ((LinearEquiv.prodAssoc R _ _ _).symm.trans
    (t.symm.prodCongr (LinearEquiv.refl R M)))))
end

section
variable {R : Type} [CommRing R] [IsDomain R]
variable {I : Type}

def atZero : (I → R[X]) →ₗ[R] (I → R) :=
  LinearMap.pi (fun i => (lcoeff R 0).comp (LinearMap.proj i))

def cv (x : I → R) : I → R[X] := fun i => C (x i)

omit [IsDomain R] in
theorem atZero_cv (x : I → R) : atZero (cv x) = x := by
  funext i
  exact coeff_C_zero

omit [IsDomain R] in
theorem atZero_X (x : I → R[X]) : atZero ((X : R[X]) • x) = 0 := by
  funext i
  change (X * (x i)).coeff 0 = 0
  simp

omit [IsDomain R] in
theorem atZero_eq (x : I → R[X]) (hx : atZero x = 0) :
    ∃ y, x = (X : R[X]) • y := by
  have h (i : I) : X ∣ x i := X_dvd_iff.mpr (congrFun hx i)
  choose y hy using h
  exact ⟨y, funext hy⟩

theorem cv_div (x : I → R) : divideAll monic_X (cv x) = 0 := by
  funext i
  change C (x i) /ₘ X = 0
  rw [divByMonic_eq_zero_iff monic_X, degree_X]
  exact lt_of_le_of_lt degree_C_le (by decide)

variable {J : Type} {M : Type} [AddCommGroup M] [Module R M]
variable {q : R[X]}

theorem splitRect [Fintype I] (hq : q.Monic)
    (f : (J → R[X]) →ₗ[R[X]] (I → R[X]))
    (g : (I → R[X]) →ₗ[R[X]] (J → R[X]))
    (P : (J → R[X]) →ₗ[R[X]] (J → R[X]))
    (hgf : ∀ x, g (f x) = q • P x) (hfp : ∀ x, f (P x) = f x) :
    Module.Projective R (CokerBase f) := by
  let L := (f.restrictScalars R).range
  let d := (divideAll hq).comp (g.restrictScalars R)
  let r := LinearMap.id - (f.restrictScalars R).comp d
  have hr : L ≤ r.ker := by
    rintro _ ⟨x, rfl⟩
    change f x - f (divideAll hq (g (f x))) = 0
    rw [hgf, div_exact, hfp, sub_self]
  refine Module.Projective.of_split (L.liftQ r hr) L.mkQ ?_
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := L.mkQ_surjective x
  change L.mkQ (L.liftQ r hr (Submodule.Quotient.mk y)) = L.mkQ y
  rw [Submodule.liftQ_apply]
  change L.mkQ (y - f (d y)) = L.mkQ y
  rw [map_sub, sub_eq_self, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨d y, rfl⟩

theorem compareCoker
    (f : (J → R[X]) →ₗ[R[X]] (I → R[X]))
    (s : (I → R[X]) →ₗ[R] M)
    (p : (J → R) →ₗ[R] M)
    (i : M →ₗ[R] (J → R))
    (P : (J → R[X]) →ₗ[R[X]] (J → R[X]))
    (hpi : ∀ x, p (i x) = x)
    (hs : ∀ w, s (f w) = p (atZero w))
    (hP : ∀ w, atZero (P w) = i (p (atZero w)))
    (hfp : ∀ w, f (P w) = f w) :
    Nonempty ((CokerBase f × (I → R)) ≃ₗ[R] (CokerBase f × M)) := by
  let L := (f.restrictScalars R).range
  let c := L.mkQ
  have hc (z : I → R[X]) : c z = 0 ↔ ∃ w, f w = z :=
    Submodule.Quotient.mk_eq_zero L
  have hz (w) : c (f w) = 0 := (hc _).mpr ⟨w, rfl⟩
  let l := (c.comp (divideAll monic_X)).prod (atZero (R := R))
  let r := c.prod s
  have hl : Function.Surjective l := by
    rintro ⟨y,v⟩
    obtain ⟨z,rfl⟩ := L.mkQ_surjective y
    refine ⟨(X : R[X]) • z + cv v, Prod.ext ?_ ?_⟩
    · change c (divideAll monic_X ((X : R[X]) • z + cv v)) = c z
      rw [map_add, div_exact, cv_div, add_zero]
    · change atZero ((X : R[X]) • z + cv v) = v
      rw [map_add, atZero_X, atZero_cv, zero_add]
  have hr : Function.Surjective r := by
    rintro ⟨y,v⟩
    obtain ⟨z,rfl⟩ := L.mkQ_surjective y
    let w := cv (i (v - s z))
    refine ⟨z + f w, Prod.ext ?_ ?_⟩
    · change c (z + f w) = c z
      rw [map_add, hz, add_zero]
    · change s (z + f w) = v
      rw [map_add, hs, atZero_cv, hpi, add_sub_cancel]
  have he : l.ker = r.ker := by
    apply le_antisymm
    · intro x hx
      have hx0 : atZero x = 0 := congrArg Prod.snd (LinearMap.mem_ker.mp hx)
      obtain ⟨w,rfl⟩ := atZero_eq x hx0
      have hc0 : c (divideAll monic_X ((X : R[X]) • w)) = 0 :=
        congrArg Prod.fst (LinearMap.mem_ker.mp hx)
      rw [div_exact, hc] at hc0
      obtain ⟨u,rfl⟩ := hc0
      apply LinearMap.mem_ker.mpr
      rw [← map_smul]
      exact Prod.ext (hz _) (by change s (f ((X : R[X]) • u)) = 0; rw [hs, atZero_X, map_zero])
    · intro x hx
      have hx0 : c x = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp hx)
      obtain ⟨w,rfl⟩ := (hc x).mp hx0
      have hs0 : s (f w) = 0 := congrArg Prod.snd (LinearMap.mem_ker.mp hx)
      rw [hs] at hs0
      obtain ⟨z,hz'⟩ := atZero_eq (P w) (by rw [hP, hs0, map_zero])
      apply LinearMap.mem_ker.mpr
      rw [← hfp w, hz', map_smul]
      exact Prod.ext (by change c (divideAll monic_X ((X : R[X]) • f z)) = 0; rw [div_exact, hz])
        (atZero_X _)
  exact ⟨(l.quotKerEquivOfSurjective hl).symm.trans
    ((Submodule.quotEquivOfEq _ _ he).trans (r.quotKerEquivOfSurjective hr))⟩

end

section
variable {R M : Type} [CommRing R] [IsDomain R]
  [AddCommGroup M] [Module R M]
variable {n r : ℕ}

omit [IsDomain R] in
theorem monicFactor {a : R} {P : Matrix (Fin n) (Fin n) R} (f : R →+* R[X])
    (h : IsUnit (f a).leadingCoeff)
    (A : Matrix (Fin r) (Fin n) R) (D : Matrix (Fin n) (Fin r) R)
    (hA : A * D = a • 1) (hD : D * A = a • P) :
    ∃ (q : R[X]) (U : Matrix (Fin r) (Fin n) R[X]) (V : Matrix (Fin n) (Fin r) R[X]),
      q.Monic ∧ U * V = q • 1 ∧ V * U = q • P.map f := by
  let b : R := ↑h.unit⁻¹
  refine ⟨b • f a, A.map f, C b • D.map f, monic_of_isUnit_leadingCoeff_inv_smul h, ?_, ?_⟩
  · rw [Matrix.mul_smul, ← Matrix.map_mul, hA, map_scale, Matrix.map_one f (map_zero f) (map_one f),
        smul_eq_C_mul, smul_smul]
  · rw [Matrix.smul_mul, ← Matrix.map_mul, hD, map_scale, smul_eq_C_mul, smul_smul]

theorem isStable {q : R[X]} (hq : q.Monic)
    {A : Matrix (Fin r) (Fin n) R[X]} {D : Matrix (Fin n) (Fin r) R[X]}
    {P : Matrix (Fin n) (Fin n) R[X]}
    (hA : A * D = q • 1)
    (hD : D * A = q • P)
    (p : (Fin n → R) →ₗ[R] M)
    (i : M →ₗ[R] (Fin n → R))
    (hpi : ∀ x, p (i x) = x)
    (hP : ∀ w, atZero (P *ᵥ w) = i (p (atZero w))) : StablyFree R M := by
  have hfg (x : Fin r → R[X]) : A.mulVecLin (D.mulVecLin x) = q • x := by
    rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, hA, smul_mulVec, one_mulVec]
  have hgf (x : Fin n → R[X]) : D.mulVecLin (A.mulVecLin x) = q • P.mulVecLin x := by
    rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, hD, smul_mulVec, mulVecLin_apply]
  have hfp (x : Fin n → R[X]) : A.mulVecLin (P.mulVecLin x) = A.mulVecLin x := by
    have he := hfg (A.mulVecLin x)
    rw [hgf, map_smul] at he
    exact funext fun j => mul_left_cancel₀ hq.ne_zero (congrFun he j)
  let s := p.comp ((atZero (I := Fin n)).comp
    ((divideAll hq).comp (D.mulVecLin.restrictScalars R)))
  have hs (w) : s (A.mulVecLin w) = p (atZero w) := by
    change p (atZero (divideAll hq (D.mulVecLin (A.mulVecLin w)))) = p (atZero w)
    rw [hgf, div_exact, mulVecLin_apply, hP, hpi]
  have : Module.Finite R (CokerBase A.mulVecLin) :=
    finiteCoker hq A.mulVecLin D.mulVecLin hfg
  have : Module.Projective R (CokerBase A.mulVecLin) :=
    splitRect hq A.mulVecLin D.mulVecLin P.mulVecLin hgf hfp
  obtain ⟨b⟩ := compareCoker A.mulVecLin s p i P.mulVecLin hpi hs hP hfp
  exact absorb b

end

theorem polyFree (R : Type) [CommRing R] [IsDomain R] [Algebra ℂ R] (m : ℕ)
    (e : R ≃ₐ[ℂ] MvPolynomial (Fin m) ℂ)
    (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M] :
    StablyFree R M := by
  obtain ⟨n, p, i, _, _, h⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  have hpi (x : M) : p (i x) = x := DFunLike.congr_fun h x
  let P := LinearMap.toMatrix' (i.comp p)
  have hp : P * P = P := by
    dsimp only [P]
    rw [← LinearMap.toMatrix'_comp, LinearMap.comp_assoc, ← LinearMap.comp_assoc p i, h,
      LinearMap.id_comp]
  obtain ⟨a, r, A, D, ha, hA, hD⟩ := genericSplit P hp
  obtain ⟨f, hf, hf'⟩ := monicPath e a ha
  obtain ⟨q, U, V, hq, hu, hv⟩ := monicFactor f hf' A D hA hD
  refine isStable hq hu hv p i hpi ?_
  intro w
  have hmap : (P.map f).map (constantCoeff : R[X] →+* R) = P :=
    Matrix.ext fun j k => hf _
  change constantCoeff ∘ (P.map f *ᵥ w) = _
  have hmul := funext (RingHom.map_mulVec (constantCoeff : R[X] →+* R) (P.map f) w)
  rw [hmap] at hmul
  exact hmul.trans (LinearMap.toMatrix'_mulVec (i.comp p) _)

section
variable {R T : Type} [CommRing R] [CommRing T]
variable {I : Type} [Fintype I] [DecidableEq I]

/- Descend a stable basis to a surjective specialization. -/
theorem sumBasis {I : Type} [Fintype I] [DecidableEq I] (x : I → R) :
    (∑ i, x i • (Pi.single i 1 : I → R)) = x := by
  funext j
  simp [Finset.sum_apply, Pi.single_apply]

theorem makeSplit {k : ℕ} (φ : R →+* T) (hs : Function.Surjective φ)
    (H : Matrix I I T) (l : (Fin k → R) →ₛₗ[φ] (I → T))
    (hl : ∀ x, H *ᵥ l x = l x)
    (hr : ∀ y, ∃ x, l x = H *ᵥ y)
    (hk : ∀ x, l x = 0 → φ ∘ x = 0) :
    ∃ (U : Matrix I (Fin k) T) (V : Matrix (Fin k) I T), U * V = H ∧ V * U = 1 := by
  let U : Matrix I (Fin k) T := Matrix.of (fun i j => l (Pi.single j 1) i)
  have hrep (x : Fin k → R) : U *ᵥ (φ ∘ x) = l x := by
    conv_rhs => rw [← sumBasis x]
    rw [map_sum]
    funext i
    simp [mulVec, dotProduct, U, Finset.sum_apply, map_smulₛₗ, mul_comm]
  have hinj : Function.Injective U.mulVec := by
    intro x y he
    obtain ⟨a, ha⟩ := show ∃ a, φ ∘ a = x from by
      choose a ha using fun i => hs (x i)
      exact ⟨a, funext ha⟩
    obtain ⟨b, hb⟩ := show ∃ b, φ ∘ b = y from by
      choose b hb using fun i => hs (y i)
      exact ⟨b, funext hb⟩
    rw [← ha, ← hb, hrep, hrep] at he
    have h := hk (a-b) (by rw [map_sub, he, sub_self])
    rw [← ha, ← hb]
    funext i
    have ht := congrFun h i
    change φ (a i - b i) = 0 at ht
    rw [map_sub, sub_eq_zero] at ht
    exact ht
  choose y hy using fun j : I => hr (Pi.single j 1)
  let V : Matrix (Fin k) I T := Matrix.of (fun i j => φ (y j i))
  have h1 : U * V = H := by
    apply ext_of_mulVec_single
    intro j
    rw [← mulVec_mulVec]
    have : V *ᵥ Pi.single j 1 = φ ∘ y j := by
      simp [V, mulVec_single, Matrix.col]
      rfl
    rw [this, hrep, hy]
  refine ⟨U, V, h1, ?_⟩
  apply ext_of_mulVec_single
  intro j
  apply hinj
  rw [mulVec_mulVec, ← Matrix.mul_assoc, h1, ← mulVec_mulVec, one_mulVec]
  have : U *ᵥ Pi.single j 1 = l (Pi.single j 1) := by
    simp [U, mulVec_single, Matrix.col]
    rfl
  rw [this, hl]

variable {M : Type} [AddCommGroup M] [Module R M]

def HasStableSplit (H : Matrix I I T) : Prop :=
  ∃ (n k : ℕ) (U : Matrix (Fin n ⊕ I) (Fin k) T) (V : Matrix (Fin k) (Fin n ⊕ I) T),
    U * V = stab n H ∧ V * U = 1

theorem stableImage (h : StablyFree R M)
    (φ : R →+* T) (hs : Function.Surjective φ)
    (H : Matrix I I T) (l : M →ₛₗ[φ] (I → T))
    (hl : ∀ x, H *ᵥ l x = l x)
    (hr : ∀ y, ∃ x, l x = H *ᵥ y)
    (hk : ∀ x, l x = 0 → ∀ g : M →ₗ[R] R, φ (g x) = 0) :
    HasStableSplit H := by
  obtain ⟨n, k, ⟨e⟩⟩ := h
  let L : (Fin k → R) →ₛₗ[φ] ((Fin n ⊕ I) → T) :=
    { toFun := fun x => Sum.elim (φ ∘ (e x).1) (l (e x).2)
      map_add' := by
        intro x y
        funext i
        cases i <;> simp
      map_smul' := by
        intro a x
        funext i
        cases i <;> simp [map_smulₛₗ] }
  refine ⟨n, k, makeSplit φ hs (stab n H) L ?_ ?_ ?_⟩
  · intro x
    simp [stab, fromBlocks_mulVec, L, Function.comp_def, hl]
  · intro y
    choose a ha using fun i : Fin n => hs (y (.inl i))
    obtain ⟨b, hb⟩ := hr (y ∘ Sum.inr)
    refine ⟨e.symm (a, b), ?_⟩
    funext i
    cases i <;> simp [L, stab, fromBlocks_mulVec, ha, hb]
  · intro x hx
    have ha (i : Fin n) : φ ((e x).1 i) = 0 := congrFun hx (.inl i)
    have hb : l (e x).2 = 0 := funext fun i => congrFun hx (.inr i)
    funext j
    let g := (LinearMap.proj j).comp e.symm.toLinearMap
    have hv : φ (g (e x)) = 0 := by
      have hde : e x = (∑ i, ((e x).1 i) • ((Pi.single i 1, 0) : (Fin n → R) × M))
                          + (0, (e x).2) := by
        apply Prod.ext
        · simp [Prod.fst_sum, sumBasis]
        · simp [Prod.snd_sum]
      rw [hde, map_add, map_sum, map_add, map_sum]
      have hlast : φ (g (0, (e x).2)) = 0 := hk _ hb (g.comp (LinearMap.inr _ _ _))
      simp only [map_smul, smul_eq_mul, map_mul, ha, zero_mul, Finset.sum_const_zero, hlast, add_zero]
    simpa [g] using hv

end

theorem blockTrace {R I J : Type} [CommRing R] [Fintype I] [Fintype J]
    (A : Matrix I I R) (B : Matrix I J R) (C : Matrix J I R) (D : Matrix J J R) :
    trace (fromBlocks A B C D) = trace A + trace D := by
  simp [trace, diag, Fintype.sum_sum_type]

theorem splitRank {R I : Type} [CommRing R] [CharZero R] [Fintype I]
    (J : Type) [Fintype J] [DecidableEq J] {H : Matrix I I R}
    (h : HasStableSplit H) (ht : trace H = ↑(Fintype.card J)) :
    ∃ (n : ℕ) (U : Matrix (Fin n ⊕ I) (Fin n ⊕ J) R)
      (V : Matrix (Fin n ⊕ J) (Fin n ⊕ I) R), U * V = stab n H ∧ V * U = 1 := by
  obtain ⟨n, k, U, V, h1, h2⟩ := h
  have hc : Fintype.card (Fin n ⊕ J) = Fintype.card (Fin k) := by
    have hh := trace_mul_comm U V
    rw [h1, h2, trace_one, stab, blockTrace, trace_one, ht, ← Nat.cast_add] at hh
    rw [Fintype.card_sum]
    exact Nat.cast_injective (R := R) hh
  let f := Fintype.equivOfCardEq hc
  refine ⟨n, U.submatrix id f, V.submatrix f id, ?_, ?_⟩
  · rw [submatrix_mul_equiv, submatrix_id_id, h1]
  · exact (submatrix_mul_equiv V U f (Equiv.refl _) f).trans
      (by rw [h2, submatrix_one_equiv])

theorem splitIdem {R : Type} [CommRing R] [IsDomain R] [Algebra ℂ R]
    (m : ℕ) (e : R ≃ₐ[ℂ] MvPolynomial (Fin m) ℂ)
    {I : Type} [Fintype I] [DecidableEq I] (H : Matrix I I R) (hh : H * H = H) :
    HasStableSplit H := by
  let f := H.mulVecLin
  have hid : ∀ x : f.range, H *ᵥ x.val = x.val := by
    rintro ⟨_, y, rfl⟩
    exact (mulVec_mulVec y H H).trans (by rw [hh]; rfl)
  have : Module.Projective R f.range := by
    apply Module.Projective.of_split f.range.subtype f.rangeRestrict
    apply LinearMap.ext
    intro x
    exact Subtype.ext (hid x)
  have hf := polyFree R m e f.range
  apply stableImage hf (RingHom.id R) (fun y => ⟨y, rfl⟩) H f.range.subtype hid
  · exact fun y => ⟨f.rangeRestrict y, rfl⟩
  · intro x hx g
    have hx' : x = 0 := Subtype.ext hx
    rw [hx']
    exact map_zero g

/- The first d coefficients and the projected next coefficient give the cokernel. -/
def loopIncl : LoopRing →+* YR := loopSub.range.val.toRingHom

theorem line_idem : lineK * lineK = lineK := by
  have h : lineK.map loopIncl = colY * rowY := line_special
  have eq : (lineK * lineK).map loopIncl = lineK.map loopIncl := by
    rw [Matrix.map_mul, h, Matrix.mul_assoc, ← Matrix.mul_assoc rowY, paired, Matrix.one_mul]
  apply Matrix.ext
  intro i j
  exact Subtype.ext (congrArg (fun M => M i j) eq)

theorem line_trace : trace lineK = 1 := by
  have h : lineK.map loopIncl = colY * rowY := line_special
  apply Subtype.ext
  change loopIncl (trace lineK) = loopIncl 1
  have h' : loopIncl (trace lineK) = trace (lineK.map loopIncl) := by
    simp [trace, diag, Matrix.map_apply]
  rw [h', h, trace_mul_comm, paired, trace_one, map_one]
  simp

abbrev Pieces (n d : ℕ) := Fin d × Big n
abbrev Tags (n d : ℕ) := Pieces n d ⊕ Fin 2

def target (n d : ℕ) : Matrix (Tags n d) (Tags n d) LoopRing :=
  fromBlocks (1 : Matrix (Pieces n d) (Pieces n d) LoopRing) 0 0 lineK

def slice {n : ℕ} (d : ℕ) :
    (Big n → LoopRing[X]) →ₗ[LoopRing] (Tags n d → LoopRing) where
  toFun x := Sum.elim (fun i => (x i.2).coeff i.1)
    (lineK *ᵥ fun i => (x (.inr i)).coeff d)
  map_add' x y := by
    funext i
    cases i with
    | inl i => simp
    | inr i => fin_cases i <;> simp [mulVec_add, ← Pi.add_def]
  map_smul' a x := by
    funext i
    cases i with
    | inl i => simp
    | inr i => fin_cases i <;> simp <;> ring

theorem slice_in {n d : ℕ} (x : Big n → LoopRing[X]) :
    target n d *ᵥ slice d x = slice d x := by
  rw [target, fromBlocks_mulVec, one_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add]
  change Sum.elim _ (lineK *ᵥ (lineK *ᵥ (fun i => (x (.inr i)).coeff d))) = _
  rw [mulVec_mulVec, line_idem]
  rfl

theorem slice_onto {n d : ℕ} (y : Tags n d → LoopRing) :
    ∃ x, slice d x = target n d *ᵥ y := by
  let z : Big n → LoopRing := Sum.elim 0 (y ∘ Sum.inr)
  let x (i : Big n) : LoopRing[X] :=
    (∑ j : Fin d, C (y (.inl (j, i))) * X ^ (j : ℕ)) + C (z i) * X ^ d
  have h1 (j : Fin d) (i : Big n) : (x i).coeff j = y (.inl (j,i)) := by
    simp [x, j.isLt.ne, Fin.val_inj]
  have h2 (i : Fin 2) : (x (.inr i)).coeff d = y (.inr i) := by
    have ne : ∀ j : Fin d, d ≠ (j : ℕ) := fun j => j.isLt.ne'
    simp [x, ne, z]
  exact ⟨x, by simp [slice, target, fromBlocks_mulVec, h1, h2, Function.comp_def]⟩

theorem slice_head {n d : ℕ} (v : Big n → LoopRing[X]) :
    slice d ((X ^ d : LoopRing[X]) • v) = 0 ↔
      ∃ z, corner n (lineK.map C) *ᵥ v = (X : LoopRing[X]) • z := by
  let w := corner n (lineK.map C) *ᵥ v
  have h : (fun i => (w i).coeff 0) =
      Sum.elim (0 : Fin n → LoopRing) (lineK *ᵥ fun i => (v (.inr i)).coeff 0) := by
    change constantCoeff ∘ w = _
    have hmap : (lineK.map C).map (constantCoeff : LoopRing[X] →+* LoopRing) = lineK := by
      apply Matrix.ext
      intro i j
      change constantCoeff (C (lineK i j)) = _
      simp [constantCoeff_apply]
    have := funext (RingHom.map_mulVec (constantCoeff : LoopRing[X] →+* LoopRing)
      (corner n (lineK.map C)) v)
    rw [corner, fromBlocks_map, hmap, Matrix.map_zero _ (map_zero _),
      Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _)] at this
    have hright : constantCoeff ∘ w = (fromBlocks (0 : Matrix (Fin n) (Fin n) LoopRing) 0 0 lineK) *ᵥ (constantCoeff ∘ v) := this
    rw [hright, fromBlocks_mulVec, zero_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add]
    rfl
  have hlo (i : Pieces n d) : (((X ^ d : LoopRing[X]) • v) i.2).coeff i.1 = 0 := by
    simp [coeff_X_pow_mul', i.1.isLt.not_ge]
  have hhi (i : Fin 2) : (((X ^ d : LoopRing[X]) • v) (.inr i)).coeff d = (v (.inr i)).coeff 0 := by
    simp [coeff_X_pow_mul']
  have hs : slice d ((X ^ d : LoopRing[X]) • v) = Sum.elim (0 : Pieces n d → LoopRing)
      (lineK *ᵥ fun i => (v (.inr i)).coeff 0) := by
    change Sum.elim (fun i : Pieces n d => (((X ^ d : LoopRing[X]) • v) i.2).coeff i.1)
      (lineK *ᵥ fun i => (((X ^ d : LoopRing[X]) • v) (.inr i)).coeff d) = _
    simp only [hlo, hhi]
    rfl
  rw [hs]
  constructor
  · intro he
    have hzero : (fun i => (w i).coeff 0) = 0 := by
      rw [h]
      funext i
      cases i with
      | inl i => rfl
      | inr i => exact congrFun he (.inr i)
    choose z hz using fun i => X_dvd_iff.mpr (congrFun hzero i)
    exact ⟨z, funext hz⟩
  · rintro ⟨z, hz⟩
    have hzero : (fun i => (w i).coeff 0) = 0 := by
      funext i
      exact X_dvd_iff.mp ⟨z i, congrFun hz i⟩
    rw [h] at hzero
    funext i
    cases i with
    | inl i => rfl
    | inr i => exact congrFun hzero (.inr i)

theorem slice_kernel {n d : ℕ} {F G : Sq n LoopRing[X]}
    (hp : Presents X (lineK.map C) F G) (x : Big n → LoopRing[X]) :
    slice d x = 0 ↔ ∃ y, x = ((X ^ d : LoopRing[X]) • F) *ᵥ y := by
  constructor
  · intro hx
    have hl (i : Big n) : X ^ d ∣ x i := by
      rw [X_pow_dvd_iff]
      exact fun j hj => congrFun hx (.inl (⟨j,hj⟩, i))
    choose v hv using hl
    have he : x = (X ^ d : LoopRing[X]) • v := funext hv
    rw [he] at hx
    obtain ⟨z, hz⟩ := (slice_head (d := d) v).mp hx
    obtain ⟨T, hT⟩ := hp.span
    refine ⟨T *ᵥ v + G *ᵥ z, ?_⟩
    rw [smul_mulVec, mulVec_add, mulVec_mulVec, mulVec_mulVec, ← hT, hp.fg, smul_mulVec,
        one_mulVec, ← hz, ← add_mulVec]
    have h1 := sub_add_cancel (1 : Sq n LoopRing[X]) (corner n (lineK.map C))
    have h2 := congrArg (fun M : Sq n LoopRing[X] => (X ^ d : LoopRing[X]) • M.mulVec v) h1
    exact he.trans ((congrArg (fun t => (X ^ d : LoopRing[X]) • t) (one_mulVec v)).symm.trans h2.symm)
  · rintro ⟨y,rfl⟩
    rw [smul_mulVec, slice_head, mulVec_mulVec]
    obtain ⟨D,hD⟩ := hp.kills
    rw [hD, smul_mulVec]
    exact ⟨_, rfl⟩

def rho : B →+* LoopRing := loopSub.rangeRestrict.toRingHom
theorem rho_surj : Function.Surjective rho := by
  intro x
  obtain ⟨y, hy⟩ := x.property
  exact ⟨y, Subtype.ext hy⟩

def applyLoop {I : Type} : (I → B[X]) →ₛₗ[rho] (I → LoopRing[X]) where
  toFun x := loopPoly ∘ x
  map_add' _ _ := by funext i; exact map_add loopPoly _ _
  map_smul' a _ := by funext i; exact Polynomial.map_smul rho a

theorem applyLoop_on {I : Type} : Function.Surjective (applyLoop (I := I)) := by
  intro x
  choose y hy using fun i => Polynomial.map_surjective rho rho_surj (x i)
  exact ⟨y, funext hy⟩

theorem applyLoop_mul {n : ℕ} (D : Sq n B[X]) (v : Big n → B[X]) :
    applyLoop (D *ᵥ v) = D.map loopPoly *ᵥ applyLoop v :=
  funext (RingHom.map_mulVec loopPoly D v)

theorem dual_zero {I : Type} [Fintype I] [DecidableEq I] (v : I → B[X])
    (hv : applyLoop v = 0) (g : (I → B[X]) →ₗ[B] B) : rho (g v) = 0 := by
  have hz (i : I) (k : ℕ) : rho ((v i).coeff k) = 0 := by
    rw [← coeff_map]
    have h : Polynomial.map rho (v i) = 0 := congrFun hv i
    rw [h, coeff_zero]
  rw [← sumBasis v]
  rw [map_sum, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  let e : I → B[X] := Pi.single i 1
  change rho (g (v i • e)) = 0
  rw [as_sum_range_C_mul_X_pow (v i)]
  rw [Finset.sum_smul, map_sum, map_sum]
  apply Finset.sum_eq_zero
  intro k _
  rw [← smul_eq_C_mul, smul_assoc, map_smul, smul_eq_mul, map_mul, hz, zero_mul]

theorem indexSplit {n : ℕ} (F G : Sq n LoopRing[X])
    (hp : Presents X (lineK.map C) F G)
    (d : ℕ) (D : Sq n B[X]) (hD : D.map loopPoly = (X ^ d : LoopRing[X]) • F)
    (hfree : StablyFree B (CokerBase D.mulVecLin)) :
    HasStableSplit (target n d) := by
  let M := (D.mulVecLin.restrictScalars B).range
  let f : (Big n → B[X]) →ₛₗ[rho] (Tags n d → LoopRing) := (slice d).comp applyLoop
  have hf : M ≤ f.ker := by
    rintro _ ⟨v, rfl⟩
    change slice d (applyLoop (D *ᵥ v)) = 0
    rw [applyLoop_mul, hD, slice_kernel hp]
    exact ⟨v |> applyLoop, rfl⟩
  let q := M.liftQ f hf
  have hq (v : Big n → B[X]) : q (M.mkQ v) = slice d (applyLoop v) := rfl
  apply stableImage hfree rho rho_surj (target n d) q
  · intro x
    obtain ⟨v, rfl⟩ := M.mkQ_surjective x
    rw [hq, slice_in]
  · intro y
    obtain ⟨x, hx⟩ := slice_onto y
    obtain ⟨v, hv⟩ := applyLoop_on x
    exact ⟨M.mkQ v, by rw [hq, hv, hx]⟩
  · intro x hx g
    obtain ⟨v, rfl⟩ := M.mkQ_surjective x
    rw [hq, slice_kernel hp] at hx
    obtain ⟨w, hw⟩ := hx
    obtain ⟨a, ha⟩ := applyLoop_on w
    have he : applyLoop (v - D *ᵥ a) = 0 := by
      rw [map_sub, applyLoop_mul, ha, hD, hw]
      exact sub_self (((X ^ d : LoopRing[X]) • F) *ᵥ w)
    have hg := dual_zero _ he (g.comp M.mkQ)
    have hh : M.mkQ (D *ᵥ a) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨a, rfl⟩
    rw [LinearMap.comp_apply, map_sub, hh, sub_zero] at hg
    exact hg

def bundleIdx (a : ℕ) (E : Type) [Fintype E] (k : ℕ) :
    Fin (a + Fintype.card E) ⊕ Fin k ≃ Fin a ⊕ E ⊕ Fin k :=
  let b : Fin (a + Fintype.card E) ≃ Fin a ⊕ E :=
    Fintype.equivOfCardEq (by simp)
  (Equiv.sumCongr b (Equiv.refl (Fin k))).trans (Equiv.sumAssoc _ _ _)

theorem reassoc {R : Type} [CommRing R] {E : Type} [Fintype E] [DecidableEq E]
    (a : ℕ) (p : Two R) :
    (stab a (fromBlocks (1 : Matrix E E R) 0 0 p)).submatrix
      (bundleIdx a E 2) (bundleIdx a E 2) = stab (a + Fintype.card E) p := by
  let b : Fin (a + Fintype.card E) ≃ Fin a ⊕ E :=
    Fintype.equivOfCardEq (by simp)
  apply Matrix.ext
  intro i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      have hij : b i = b j ↔ i = j := b.injective.eq_iff
      change (stab a (fromBlocks (1 : Matrix E E R) 0 0 p))
        ((Equiv.sumAssoc _ _ (Fin 2)) (.inl (b i))) ((Equiv.sumAssoc _ _ (Fin 2)) (.inl (b j))) =
          (1 : Matrix (Fin (a + Fintype.card E)) (Fin (a + Fintype.card E)) R) i j
      rw [Matrix.one_apply]
      simp only [← hij]
      cases b i <;> cases b j <;> simp [stab, Matrix.one_apply]
    | inr j =>
      change (stab a (fromBlocks (1 : Matrix E E R) 0 0 p))
        ((Equiv.sumAssoc _ _ (Fin 2)) (.inl (b i))) (.inr (.inr j)) = 0
      cases b i <;> rfl
  | inr i =>
    cases j with
    | inl j =>
      change (stab a (fromBlocks (1 : Matrix E E R) 0 0 p))
        (.inr (.inr i)) ((Equiv.sumAssoc _ _ (Fin 2)) (.inl (b j))) = 0
      cases b j <;> rfl
    | inr j => rfl

theorem getStableK {n d : ℕ} (h : HasStableSplit (target n d)) : StableK := by
  have ht : trace (target n d) = ↑(Fintype.card (Pieces n d ⊕ Fin 1)) := by
    simp [target, blockTrace, line_trace]
  obtain ⟨a, U, V, huv, _⟩ := splitRank (Pieces n d ⊕ Fin 1) h ht
  let f := bundleIdx a (Pieces n d) 2
  let g := bundleIdx a (Pieces n d) 1
  refine ⟨a + Fintype.card (Pieces n d), U.submatrix f g, V.submatrix g f, ?_⟩
  rw [submatrix_mul_equiv, huv]
  exact reassoc a lineK

/- Combine the stable basis, the presentation and the coefficient calculation. -/
theorem squarePart (R : Type) [CommRing R] [IsDomain R] [CharZero R] [Algebra ℂ R]
    (a : R) (p : Matrix (Fin 2) (Fin 2) R)
    (ha : a ≠ 0) (hp : ∃ D, p * p - p = a • D)
    (m : ℕ) (e : R ≃ₐ[ℂ] MvPolynomial (Fin m) ℂ) :
    ∃ (n : ℕ) (F G : Sq n R), Presents a p F G := by
  obtain ⟨D, hD⟩ := hp
  have hs := splitIdem m e _ (h_h ha hD)
  have ht : trace (elemH a p D) = ↑(Fintype.card (Fin 2)) := by
    simp [elemH, blockTrace, trace_sub]
  obtain ⟨n, U, V, huv, hvu⟩ := splitRank (Fin 2) hs ht
  exact ⟨n, _, _, presentOfStable ha hD U V huv hvu⟩

theorem indexPart {n : ℕ} (F G : Sq n LoopRing[X])
    (hp : Presents X (lineK.map C) F G)
    (d : ℕ) (D : Sq n B[X]) (hD : D.map loopPoly = (X ^ d : LoopRing[X]) • F)
    (hfin : Module.Finite B (CokerBase D.mulVecLin))
    (hproj : Module.Projective B (CokerBase D.mulVecLin)) :
    StableK := by
  have hf := polyFree B 4 (by rfl) (CokerBase D.mulVecLin)
  exact getStableK (indexSplit F G hp d D hD hf)

theorem transfer (R : Type) [CommRing R] [IsDomain R] [CharZero R] [Algebra ℂ R]
    (c : Chart R) (m : ℕ) (e : R ≃ₐ[ℂ] MvPolynomial (Fin m) ℂ) :
    StableK := by
  obtain ⟨n, F, G, hp⟩ := squarePart R c.par c.p c.nz c.idem m e
  obtain ⟨d, D, hd, hD⟩ := clearMat c F
  obtain ⟨k, E, hk, _⟩ := clearMat c G
  have h1 := clearProd c hd hk hp.fg
  have h2 := clearProd c hk hd hp.gf
  rw [Nat.add_comm k d] at h2
  obtain ⟨hfin, hproj⟩ := matrixCoker D E _ h1 h2
  have h := applyPres (R' := LoopRing[X]) c.spec hp
  rw [c.par_spec, c.p_spec] at h
  exact indexPart _ _ h d D hD hfin hproj

theorem chart_nonpoly {R : Type} [CommRing R] [IsDomain R] [CharZero R] [Algebra ℂ R]
    (c : Chart R) (m : ℕ) : ¬ Nonempty (R ≃ₐ[ℂ] MvPolynomial (Fin m) ℂ) := by
  rintro ⟨e⟩
  exact noStableK (transfer R c m e)

/- Construct the two simultaneous evaluations on the actual subalgebra. -/
abbrev PairR := RatU × LoopRing[X]
def pairMap : B[X] →+* PairR := incB.prod loopPoly
def ux : PairR := pairMap X
def baseMap (d : Forms) : BasePol →ₐ[ℂ] S := MvPolynomial.aeval (ground d)
def vals : Ix → B[X] :=
  Sum.elim (fun _ => X) (Sum.elim (fun i => C (MvPolynomial.X i)) (fun _ => 0))
def intoB : BasePol →ₐ[ℂ] B[X] := MvPolynomial.aeval vals

def Rel (d : Forms) (x : S) (y : PairR) : Prop :=
  ∃ (k : ℕ) (b : BasePol), baseMap d b = u ^ k * x ∧ pairMap (intoB b) = ux ^ k * y

theorem Rel.base (d : Forms) (b : BasePol) :
    Rel d (baseMap d b) (pairMap (intoB b)) := by
  exact ⟨0, b, by rw [pow_zero, one_mul], by rw [pow_zero, one_mul]⟩

theorem Rel.vars (d : Forms) (i : Ix) : Rel d (ground d i) (pairMap (vals i)) := by
  simpa only [baseMap, intoB, MvPolynomial.aeval_X] using Rel.base d (MvPolynomial.X i)

theorem liftU (d : Forms) : baseMap d (MvPolynomial.X iu) = u := by
  rw [baseMap, MvPolynomial.aeval_X]
  rfl

theorem intoU : intoB (MvPolynomial.X iu) = X := by
  rw [intoB, MvPolynomial.aeval_X]
  rfl

theorem Rel.add {d : Forms} {x x' : S} {y y' : PairR}
    (h : Rel d x y) (h' : Rel d x' y') : Rel d (x+x') (y+y') := by
  obtain ⟨i,b,hb,hc⟩ := h
  obtain ⟨j,a,ha,hd⟩ := h'
  refine ⟨i+j, MvPolynomial.X iu ^ j * b + MvPolynomial.X iu ^ i * a, ?_, ?_⟩
  · rw [map_add, map_mul, map_mul, map_pow, map_pow, liftU, hb, ha, pow_add]
    ring
  · simp only [map_add, map_mul, map_pow, intoU, hc, hd, pow_add, ux]
    ring

theorem Rel.mul {d : Forms} {x x' : S} {y y' : PairR}
    (h : Rel d x y) (h' : Rel d x' y') : Rel d (x*x') (y*y') := by
  obtain ⟨i,b,hb,hc⟩ := h
  obtain ⟨j,a,ha,hd⟩ := h'
  refine ⟨i+j, b*a, ?_, ?_⟩
  · rw [map_mul, hb, ha, pow_add]
    ring
  · rw [map_mul, map_mul, hc, hd, pow_add]
    ring

theorem ux_reg : IsLeftRegular ux := by
  have hn : incB X ≠ 0 := (map_ne_zero_iff incB (IsFractionRing.injective _ _)).mpr X_ne_zero
  have hp : loopPoly X = X := Polynomial.map_X _
  intro x y h
  change ux * x = ux * y at h
  apply Prod.ext
  · exact mul_left_cancel₀ hn (congrArg Prod.fst h)
  · exact mul_left_cancel₀ (hp ▸ X_ne_zero : loopPoly X ≠ 0) (congrArg Prod.snd h)

theorem Rel.unique {d : Forms} (hi : Function.Injective (baseMap d)) {x : S} {y y' : PairR}
    (h : Rel d x y) (h' : Rel d x y') : y = y' := by
  obtain ⟨i,b,hb,hc⟩ := h
  obtain ⟨j,a,ha,hd⟩ := h'
  have hh : MvPolynomial.X iu ^ j * b = MvPolynomial.X iu ^ i * a := by
    apply hi
    rw [map_mul, map_mul, map_pow, map_pow, liftU, hb, ha]
    ring
  have ht := congrArg (fun p => pairMap (intoB p)) hh
  simp only [map_mul, map_pow, intoU, hc, hd] at ht
  change ux ^ j * (ux ^ i * y) = ux ^ i * (ux ^ j * y') at ht
  rw [← mul_assoc, mul_comm (ux ^ j), mul_assoc] at ht
  exact ux_reg.pow j (ux_reg.pow i ht)

theorem u_nz : u ≠ 0 := by
  intro he
  have h := congrArg (MvPolynomial.eval (fun _ : Fin 11 => (0 : ℂ))) he
  simp [u, norm3, src, sx] at h

theorem independent_of_clear (g : Ix → S) (A0 : Subalgebra ℂ S)
    (hf : Module.Finite A0 S) (hm : Set.range g ⊆ A0)
    (hne : g iu ≠ 0)
    (hex : ∀ x ∈ A0, ∃ (k : ℕ) (b : BasePol), MvPolynomial.aeval g b = g iu ^ k * x) :
    Function.Injective (MvPolynomial.aeval g : BasePol →ₐ[ℂ] S) := by
  let T := Algebra.adjoin ℂ (Set.range g)
  have hle : T ≤ A0 := Algebra.adjoin_le hm
  let : Algebra T A0 := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have htower : IsScalarTower T A0 S := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hAlg : Algebra.IsAlgebraic T A0 := by
    constructor
    intro x
    obtain ⟨k,b,hb⟩ := hex x x.property
    let t : T := ⟨g iu, Algebra.subset_adjoin ⟨iu, rfl⟩⟩
    have ht : t ≠ 0 := fun e => hne (congrArg Subtype.val e)
    have hmem : MvPolynomial.aeval g b ∈ T := by
      rw [show T = _ from Algebra.adjoin_range_eq_range_aeval ℂ g]
      exact ⟨b, rfl⟩
    let r : T := ⟨MvPolynomial.aeval g b, hmem⟩
    have hr : (t ^ k) • x = algebraMap T A0 r := by
      apply Subtype.ext
      exact hb.symm
    apply IsAlgebraic.of_smul (y := t ^ k) (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ ht))
    rw [hr]
    exact (isIntegral_algebraMap (x := r)).isAlgebraic
  have hAlg' := Algebra.IsAlgebraic.of_finite A0 S
  have hfull := Algebra.IsAlgebraic.trans T A0 S
  have hcard : Cardinal.mk Ix ≤ Algebra.trdeg ℂ S := by
    rw [MvPolynomial.trdeg_of_isDomain]
    simp [Ix, Cardinal.mk_fintype]
  have hbase := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℂ g hcard
  exact algebraicIndependent_iff_injective_aeval.mp hbase.1

theorem independent (d : Forms) (hf : Module.Finite (A d) S)
    (hex : ∀ x ∈ A d, ∃ y, Rel d x y) : Function.Injective (baseMap d) := by
  refine independent_of_clear (ground d) (A d) hf
    (fun _ hx => Algebra.subset_adjoin (.inl (.inl hx))) u_nz ?_
  intro x hx
  obtain ⟨_,k,b,hb,_⟩ := hex x hx
  exact ⟨k,b,hb⟩

def quadY : Fin 3 → YR := ![ss,rr,hh]

theorem gram_quad (i j : Fin 3) :
    gram (gamma quadY) i j = quadY i * quadY j := by
  fin_cases i <;> fin_cases j <;>
    simp [gram, gamma, quadY, ss, rr, hh] <;> ring

theorem map_gram {R T : Type} [CommRing R] [CommRing T] (f : R →+* T)
    (z : Fin 4 → R) (i j : Fin 3) :
    f (gram z i j) = gram (f ∘ z) i j := by
  fin_cases i <;> fin_cases j <;> simp [gram]

theorem map_minor {R T : Type} [CommRing R] [CommRing T] (f : R →+* T)
    (z : Fin 4 → R) (i j k l : Fin 3) :
    f (minorAt z i j k l) = minorAt (f ∘ z) i j k l := by
  simp only [minorAt, map_sub, map_mul, map_gram]

theorem rho_minor (i j k l : Fin 3) : rho (minorAt MvPolynomial.X i j k l) = 0 := by
  apply Subtype.ext
  change loopSub.toRingHom (minorAt MvPolynomial.X i j k l) = 0
  rw [map_minor]
  have hh' : loopSub.toRingHom ∘ MvPolynomial.X = gamma quadY := by
    funext i
    exact MvPolynomial.aeval_X _ _
  rw [hh']
  simp only [minorAt, gram_quad]
  ring

def zb : Fin 4 → BasePol := fun i => MvPolynomial.X (iz i)
theorem base_z (d : Forms) : (baseMap d).toRingHom ∘ zb = zv := by
  funext i
  exact MvPolynomial.aeval_X (ground d) (iz i)

theorem into_z : intoB.toRingHom ∘ zb = C ∘ MvPolynomial.X := by
  funext i
  exact MvPolynomial.aeval_X vals (iz i)

theorem quotient_ok {a b : S} (h : a ∣ b) : b = a * quotientIf a b := by
  unfold quotientIf
  rw [dif_pos h]
  exact Classical.choose_spec h

theorem quotient_bad {a b : S} (h : ¬ a ∣ b) : quotientIf a b = 0 := by
  unfold quotientIf
  rw [dif_neg h]

theorem minor_quad {R : Type} [CommRing R] (v : Fin 3 → R) (hv : norm3 v = 1)
    (i j k l : Fin 3) : minorAt (gamma v) i j k l = 0 := by
  have hw : gamma v 1 * gamma v 2 + gamma v 0 * gamma v 3 = v 1 * v 2 := by
    change v 0 * v 1 * (v 0 * v 2) + v 1 ^ 2 * v 2 ^ 2 = v 1 * v 2
    unfold norm3 at hv
    linear_combination (v 1 * v 2) * hv
  have hc : 1 - v 1 * v 2 = v 0 ^ 2 := by
    unfold norm3 at hv
    linear_combination -hv
  have hg (a b : Fin 3) : gram (gamma v) a b = v a * v b := by
    simp only [gram, hw, hc]
    fin_cases a <;> fin_cases b <;> simp [gamma] <;> ring
  simp only [minorAt, hg]
  ring

theorem minor_exact (i j k l : Fin 3) :
    minorAt zv i j k l = u * quotientIf u (minorAt zv i j k l) := by
  apply quotient_ok
  let I := Ideal.span ({u} : Set S)
  let f := Ideal.Quotient.mk I
  have hu : f u = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hγ : f ∘ zv = gamma (f ∘ src) := by
    funext a
    change f (gamma src a + u * ![sx 3, sx 4, sx 5, sx 6] a) = _
    rw [map_add, map_mul, hu, zero_mul, add_zero]
    fin_cases a <;> simp [gamma]
  have hn : norm3 (f ∘ src) = 1 := by
    unfold u norm3 at hu
    rw [map_sub, map_add, map_pow, map_mul, map_one, sub_eq_zero] at hu
    exact hu
  apply Ideal.mem_span_singleton.mp
  apply (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp
  change f (minorAt zv i j k l) = 0
  rw [map_minor, hγ, minor_quad _ hn]

theorem rel_minor (d : Forms) (i j k l : Fin 3) :
    ∃ y, Rel d (quotientIf u (minorAt zv i j k l)) y := by
  let m : B := minorAt MvPolynomial.X i j k l
  let q : RatU := incB (C m) / incB X
  refine ⟨(q,0), 1, minorAt zb i j k l, ?_, ?_⟩
  · change (baseMap d).toRingHom _ = _
    rw [pow_one, map_minor, base_z]
    exact minor_exact i j k l
  · change pairMap (intoB.toRingHom _) = _
    rw [map_minor, into_z, ← map_minor, pow_one]
    apply Prod.ext
    · have hn : incB X ≠ 0 := (map_ne_zero_iff incB (IsFractionRing.injective _ _)).mpr X_ne_zero
      exact (mul_div_cancel₀ _ hn).symm
    · change Polynomial.map rho (C m) = loopPoly X * 0
      rw [Polynomial.map_C, rho_minor, map_zero, mul_zero]

theorem rel_lin (d : Forms) (i : Fin 3) : Rel d (divided d i) 0 := by
  let T := Algebra.adjoin ℂ (Set.range (ground d))
  have hz (i) : zv i ∈ T := Algebra.subset_adjoin ⟨iz i, rfl⟩
  have hg (i j) : gram zv i j ∈ T := by
    have hw := T.add_mem (T.mul_mem (hz 1) (hz 2)) (T.mul_mem (hz 0) (hz 3))
    have hc := T.sub_mem (T.one_mem) hw
    fin_cases i <;> fin_cases j
    · exact hc
    · exact hz 1
    · exact hz 2
    · exact hz 1
    · exact hz 0
    · exact hw
    · exact hz 2
    · exact hw
    · exact hz 3
  have hb (i j) : bil i j ∈ T := by
    fin_cases i <;> fin_cases j
    · exact T.one_mem
    · exact T.zero_mem
    · exact T.zero_mem
    · exact T.zero_mem
    · exact T.zero_mem
    · exact T.algebraMap_mem (2⁻¹ : ℂ)
    · exact T.zero_mem
    · exact T.algebraMap_mem (2⁻¹ : ℂ)
    · exact T.zero_mem
  have hp (j : Fin 3) : (1 - proj3 zv) i j ∈ T := by
    rw [Matrix.sub_apply, Matrix.one_apply, proj3, Matrix.mul_apply]
    apply T.sub_mem
    · split <;> simp
    · exact T.sum_mem fun k _ => T.mul_mem (hg i k) (hb k j)
  have hr (j : Fin 3) : Rel d ((1 - proj3 zv) i j * ell d j) 0 := by
    have h := hp j
    rw [show T = _ from Algebra.adjoin_range_eq_range_aeval ℂ (ground d)] at h
    obtain ⟨b,hb'⟩ := h
    have he : Rel d (ell d j) 0 := by
      have hv : vals (il j) = 0 := rfl
      have hq := Rel.vars d (il j)
      rw [hv, map_zero] at hq
      exact hq
    rw [← show baseMap d b = _ from hb']
    simpa only [mul_zero] using (Rel.base d b).mul he
  have hsum : Rel d (((1 - proj3 zv).mulVec (ell d)) i) 0 := by
    simpa only [mulVec, dotProduct, Fin.sum_univ_three, zero_add] using ((hr 0).add (hr 1)).add (hr 2)
  by_cases hh : u ∣ (1 - proj3 zv).mulVec (ell d) i
  · have hq : (1 - proj3 zv).mulVec (ell d) i = u * divided d i := quotient_ok hh
    rw [hq] at hsum
    obtain ⟨k,b,hb',hc⟩ := hsum
    exact ⟨k+1,b,by rw [hb', pow_succ, mul_assoc], by rw [hc, mul_zero, mul_zero]⟩
  · rw [divided, quotient_bad hh]
    simpa only [map_zero] using Rel.base d 0

theorem all_rel (d : Forms) : ∀ x ∈ A d, ∃ y, Rel d x y := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ((⟨i,rfl⟩ | ⟨i,rfl⟩) | ⟨i,j,k,l,rfl⟩)
    · exact ⟨_, Rel.vars d i⟩
    · exact ⟨_, rel_lin d i⟩
    · exact rel_minor d i j k l
  | algebraMap c =>
    have hc := Rel.base d (MvPolynomial.C c)
    rw [baseMap, MvPolynomial.aeval_C] at hc
    exact ⟨_, hc⟩
  | add x y _ _ hx hy =>
    obtain ⟨_,hx⟩ := hx
    obtain ⟨_,hy⟩ := hy
    exact ⟨_,hx.add hy⟩
  | mul x y _ _ hx hy =>
    obtain ⟨_,hx⟩ := hx
    obtain ⟨_,hy⟩ := hy
    exact ⟨_,hx.mul hy⟩

theorem map_line {R T : Type} [CommRing R] [CommRing T] (f : R →+* T) (z : Fin 4 → R) :
    (line z).map f = line (f ∘ z) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.map_apply, line]

theorem line_defect {R : Type} [CommRing R] (z : Fin 4 → R) :
    line z * line z - line z = (-minorAt z 0 1 0 2) • (1 : Two R) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [line, minorAt, gram] <;> ring

theorem algebra_chart (d : Forms) (hf : Module.Finite (A d) S)
    (hy : ∀ x ∈ A d, ∃ y, Rel d x y) : Nonempty (Chart (A d)) := by
  have hi := independent d hf hy
  choose v hv using fun x : A d => hy x x.property
  let ψ : A d →+* PairR :=
    { toFun := v
      map_zero' := (hv 0).unique hi (by change Rel d 0 0; simpa only [map_zero] using Rel.base d 0)
      map_one' := (hv 1).unique hi (by change Rel d 1 1; simpa only [map_one] using Rel.base d 1)
      map_add' := fun a b => (hv (a + b)).unique hi ((hv a).add (hv b))
      map_mul' := fun a b => (hv (a * b)).unique hi ((hv a).mul (hv b)) }
  let gen : A d →+* RatU := (RingHom.fst _ _).comp ψ
  let spec : A d →+* LoopRing[X] := (RingHom.snd _ _).comp ψ
  let s (i : Ix) : A d := ⟨ground d i, Algebra.subset_adjoin (.inl (.inl ⟨i,rfl⟩))⟩
  have hval (i : Ix) : ψ (s i) = pairMap (vals i) := (hv (s i)).unique hi (Rel.vars d i)
  let z (i : Fin 4) := s (iz i)
  let par := s iu
  refine ⟨⟨par, line z, fun he => u_nz (congrArg Subtype.val he), ?_, gen, spec, ?_, ?_, ?_, ?_⟩⟩
  · let c : A d := ⟨quotientIf u (minorAt zv 0 1 0 2),
      Algebra.subset_adjoin (.inr ⟨0,1,0,2,rfl⟩)⟩
    have h : minorAt z 0 1 0 2 = par * c := by
      apply Subtype.ext
      change (A d).val.toRingHom (minorAt z 0 1 0 2) = _
      rw [map_minor]
      exact minor_exact 0 1 0 2
    refine ⟨(-c) • (1 : Two (A d)), ?_⟩
    rw [line_defect, h, smul_smul]
    exact congrArg (fun a : A d => a • (1 : Two (A d))) (mul_neg par c).symm
  · exact congrArg Prod.fst (hval iu)
  · exact (congrArg Prod.snd (hval iu)).trans (Polynomial.map_X _)
  · refine (map_line (T := LoopRing[X]) spec z).trans ?_
    have hK : lineK = line (rho ∘ MvPolynomial.X) := map_line rho MvPolynomial.X
    rw [hK, map_line (T := LoopRing[X]) C]
    apply congrArg line
    funext i
    exact (congrArg Prod.snd (hval (iz i))).trans (Polynomial.map_C rho)
  · intro a
    obtain ⟨k,b,_,hb⟩ := hv a
    refine ⟨intoB b, k, ?_, ?_⟩
    · have h := congrArg (RingHom.fst RatU LoopRing[X]) hb
      rw [map_mul, map_pow] at h
      rw [map_pow]
      exact h
    · have h := congrArg (RingHom.snd RatU LoopRing[X]) hb
      rw [map_mul, map_pow] at h
      have hu : (RingHom.snd RatU LoopRing[X]) ux = X := Polynomial.map_X _
      rw [hu] at h
      exact h

theorem chartPart (d : Forms)
    (hf : Module.Finite (A d) S) : Nonempty (Chart (A d)) :=
  algebra_chart d hf (all_rel d)

theorem nonpoly (d : Forms)
    (hf : Module.Finite (A d) S) (m : ℕ) :
    ¬ Nonempty ((A d) ≃ₐ[ℂ] MvPolynomial (Fin m) ℂ) := by
  obtain ⟨c⟩ := chartPart d hf
  exact chart_nonpoly c m

section
variable {R M : Type} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]

/- Local generators plus a lower rank bound imply flatness. -/
theorem free_of_small_span [IsNoetherianRing R] [Module.Finite R M]
    (h : (⊤ : Submodule R M).spanFinrank ≤ Module.finrank R M) :
    Module.Free R M := by
  classical
  obtain ⟨s, hc, hs⟩ := (Module.Finite.fg_top (R := R) (M := M)).exists_span_finset_card_eq_spanFinrank
  let f := Fintype.linearCombination R (fun i : s => i.val)
  have hf : Function.Surjective f := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination]
    simpa using hs
  have he := f.quotKerEquivOfSurjective hf
  have hle := Module.finrank_quotient_add_finrank_le f.ker
  rw [he.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hc] at hle
  have h0 : f.ker = ⊥ := by
    by_contra hb
    have : Nontrivial f.ker := Submodule.nontrivial_iff_ne_bot.mpr hb
    have := Module.finrank_pos (R := R) (M := f.ker)
    omega
  exact Module.Free.of_equiv (LinearEquiv.ofBijective f ⟨LinearMap.ker_eq_bot.mp h0, hf⟩)

def SmallFibers (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (n : ℕ) : Prop :=
  ∀ (p : Ideal R) [p.IsMaximal],
    (⊤ : Submodule (Localization.AtPrime p) (LocalizedModule p.primeCompl M)).spanFinrank ≤ n

theorem flat_of_small [IsNoetherianRing R] [Module.Finite R M] {n : ℕ}
    (h : SmallFibers R M n) (hr : n ≤ Module.finrank R M) :
    Module.Flat R M := by
  apply Module.flat_of_localized_maximal
  intro p hp
  let D := Localization.AtPrime p
  let N := LocalizedModule p.primeCompl M
  obtain ⟨v,hv⟩ := exists_linearIndependent_of_le_finrank hr
  have hl := LinearIndependent.of_isLocalizedModule D p.primeCompl
    (LocalizedModule.mkLinearMap p.primeCompl M) hv
  have hl' : n ≤ Module.finrank D N := by
    simpa using hl.fintype_card_le_finrank
  have hfree : Module.Free D N := free_of_small_span ((h p).trans hl')
  exact Module.Flat.trans R D N

end

theorem noethA (d : Forms) : IsNoetherianRing (A d) := by
  apply isNoetherianRing_of_fg
  apply Subalgebra.fg_def.mpr
  refine ⟨gens d, ?_, rfl⟩
  apply ((Set.finite_range _).union (Set.finite_range _)).union
  let f (t : Fin 3 × Fin 3 × Fin 3 × Fin 3) :=
    quotientIf u (minorAt zv t.1 t.2.1 t.2.2.1 t.2.2.2)
  apply (Set.finite_range f).subset
  rintro x ⟨i,j,k,l,rfl⟩
  exact ⟨(i,j,k,l), rfl⟩

theorem flatCriterion (d : Forms) (hf : Module.Finite (A d) S)
    (hr : Module.finrank (A d) S = 112) (hb : SmallFibers (A d) S 112) :
    Module.Flat (A d) S := by
  have := noethA d
  exact flat_of_small hb hr.ge

/- The four outstanding declarations in the disproof skeleton. -/

namespace MkF

private abbrev cc : B →+* Binary := MvPolynomial.C
private abbrev xx : Binary := MvPolynomial.X 0
private abbrev yy : Binary := MvPolynomial.X 1
private abbrev z0 (i : Fin 4) : B := MvPolynomial.X i

/- H x y n records a degree n expression over B in the indicated linear forms.
   Its recursive witnesses support both top coefficient removal and changes of basis. -/
private def H (x y : Binary) : ℕ → Binary → Prop
  | 0, p => ∃ c : B, p = cc c
  | n+1, p => ∃ a b, H x y n a ∧ H x y n b ∧ p = x*a+y*b

section
variable {x y a b c d : Binary} {n m : ℕ}

private theorem hz (x y : Binary) (n : ℕ) : H x y n 0 := by
  induction n with
  | zero => exact ⟨0,(map_zero cc).symm⟩
  | succ n ih => exact ⟨0,0,ih,ih,by ring⟩
private theorem ho : H x y 0 1 := ⟨1,(map_one cc).symm⟩
private theorem hx : H x y 1 x := ⟨1,0,ho,hz _ _ _,by ring⟩
private theorem hy : H x y 1 y := ⟨0,1,hz _ _ _,ho,by ring⟩

private theorem H.plus (ha : H x y n a) (hb : H x y n b) : H x y n (a+b) := by
  induction n generalizing a b with
  | zero =>
    obtain ⟨a,rfl⟩ := ha
    obtain ⟨b,rfl⟩ := hb
    exact ⟨a+b,(map_add cc _ _).symm⟩
  | succ n ih =>
    obtain ⟨p,q,hp,hq,rfl⟩ := ha
    obtain ⟨r,s,hr,hs,rfl⟩ := hb
    exact ⟨_,_,ih hp hr,ih hq hs,by ring⟩

private theorem H.scale (k : B) (ha : H x y n a) : H x y n (cc k*a) := by
  induction n generalizing a with
  | zero =>
    obtain ⟨a,rfl⟩ := ha
    exact ⟨k*a,(map_mul cc _ _).symm⟩
  | succ n ih =>
    obtain ⟨p,q,hp,hq,rfl⟩ := ha
    exact ⟨_,_,ih hp,ih hq,by ring⟩

private theorem H.minus (ha : H x y n a) (hb : H x y n b) : H x y n (a-b) := by
  convert ha.plus (hb.scale (-1)) using 1
  rw [map_neg,map_one]
  ring

private theorem H.times (ha : H x y n a) (hb : H x y m b) : H x y (m+n) (a*b) := by
  induction n generalizing a with
  | zero =>
    obtain ⟨a,rfl⟩ := ha
    exact hb.scale a
  | succ n ih =>
    obtain ⟨p,q,hp,hq,rfl⟩ := ha
    exact ⟨_,_,ih hp,ih hq,by ring⟩

private theorem H.power (ha : H x y n a) (m : ℕ) : H x y (m*n) (a^m) := by
  induction m with
  | zero => rw [zero_mul,pow_zero]; exact ho
  | succ m ih => rw [Nat.succ_mul,pow_succ']; exact ha.times ih

private theorem H.swapBase (ha : H x y n a) (hu : H c d 1 x) (hv : H c d 1 y) :
    H c d n a := by
  induction n generalizing a with
  | zero => exact ha
  | succ n ih =>
    obtain ⟨p,q,hp,hq,rfl⟩ := ha
    exact (hu.times (ih hp)).plus (hv.times (ih hq))

private theorem H.hom (ha : H xx yy n a) : a.IsHomogeneous n := by
  induction n generalizing a with
  | zero =>
    obtain ⟨a,rfl⟩ := ha
    exact MvPolynomial.isHomogeneous_C _ _
  | succ n ih =>
    obtain ⟨p,q,hp,hq,rfl⟩ := ha
    rw [Nat.add_comm n]
    exact ((MvPolynomial.isHomogeneous_X B 0).mul (ih hp)).add
      ((MvPolynomial.isHomogeneous_X B 1).mul (ih hq))

private abbrev topC : Binary →+* B := MvPolynomial.eval ![1,0]

private theorem H.leading (ha : H xx yy (n+1) a) :
    ∃ p, H xx yy n p ∧ a = cc (topC a)*xx^(n+1)+yy*p := by
  have i : topC xx = 1 := by simp [topC,xx]
  have j : topC yy = 0 := by simp [topC,yy]
  induction n generalizing a with
  | zero =>
    obtain ⟨p,q,hp,hq,rfl⟩ := ha
    obtain ⟨k,rfl⟩ := hp
    refine ⟨q,hq,?_⟩
    have e : topC (cc k) = k := MvPolynomial.eval_C _
    rw [map_add,map_mul,map_mul,i,j,e]
    simp only [zero_mul,one_mul,add_zero]
    ring
  | succ n ih =>
    obtain ⟨p,q,hp,hq,rfl⟩ := ha
    obtain ⟨r,hr,he⟩ := ih hp
    refine ⟨_,((hx.times hr).plus hq),?_⟩
    rw [map_add,map_mul,map_mul,i,j,one_mul,zero_mul,add_zero]
    linear_combination xx * he

private def Split (q f : Binary) (n : ℕ) (p : Binary) :=
  ∃ a b, H xx yy (n+2) a ∧ H xx yy n b ∧ p = q*a+f*b

private theorem Split.add {q f : Binary} (ha : Split q f n a) (hb : Split q f n b) :
    Split q f n (a+b) := by
  obtain ⟨p,r,hp,hr,rfl⟩ := ha
  obtain ⟨s,t,hs,ht,rfl⟩ := hb
  exact ⟨_,_,hp.plus hs,hr.plus ht,by ring⟩

private theorem Split.mul {q f : Binary} (ha : Split q f n a) (hb : H xx yy m b) :
    Split q f (m+n) (a*b) := by
  obtain ⟨p,r,hp,hr,rfl⟩ := ha
  exact ⟨_,_,hp.times hb,hr.times hb,by ring⟩

/- Every form of degree at least five admits a split with the specified degrees.
   The square lemma uses a second split of the coefficient of the quartic. -/
private def Covers (q f : Binary) : Prop :=
  ∀ (n : ℕ) (a : Binary), H xx yy (n+5) a → Split q f (n+1) a

private theorem cover_aux {q f : Binary}
    (h : ∀ i j : ℕ, i+j=5 → Split q f 1 (x^i*y^j))
    (hu : H x y 1 xx) (hv : H x y 1 yy) (hx1 : H xx yy 1 x) (hy1 : H xx yy 1 y) :
    Covers q f := by
  intro n a ha
  have h' := ha.swapBase hu hv
  have hn (k i j : ℕ) (hk : i+j+k=5) (b : Binary) (hb : H x y (n+k) b) :
      Split q f (n+1) (x^i*y^j*b) := by
    induction k generalizing i j b with
    | zero => exact (h i j hk).mul (hb.swapBase hx1 hy1)
    | succ k ih =>
      obtain ⟨p,r,hp,hr,rfl⟩ := hb
      convert (ih (i+1) j (by omega) p hp).add (ih i (j+1) (by omega) r hr) using 1
      ring
  simpa only [pow_zero,one_mul] using hn 5 0 0 rfl a h'

private theorem Covers.modify {q f : Binary} (h : Covers q f) (ha : H xx yy 2 a) :
    Covers q (f+q*a) := by
  intro n b hb
  obtain ⟨r,s,hr,hs,he⟩ := h n b hb
  exact ⟨_,_,hr.minus (ha.times hs),hs,by rw [he]; ring⟩

private theorem Covers.square {q f : Binary} (h : Covers q f) (hf : H xx yy 4 f)
    (ha : H xx yy 6 a) (k : ℕ) (hb : H xx yy (k+9) b) :
    ∃ r s, H xx yy (k+7) r ∧ H xx yy (k+1) s ∧ b = q*r+(f^2+q*a)*s := by
  obtain ⟨p,t,hp,ht,he⟩ := h (k+4) b hb
  obtain ⟨r,s,hr,hs,ht'⟩ := h k t ht
  exact ⟨_,_,(hp.plus (hf.times hr)).minus (ha.times hs),hs,by rw [he,ht']; ring⟩

end

/- The degree (2,4) Sylvester determinant polynomial. The six identities below use
   its cofactors, in descending order of the first variable. Only the displayed
   polynomial identities, checked by normalization, are needed. -/
private def res4 {R : Type} [CommRing R] (a b c d e f g h : R) : R :=
  a^4*h^2 - a^3*b*g*h - 2*a^3*c*f*h + a^3*c*g^2 + a^2*b^2*f*h + 3*a^2*b*c*e*h - a^2*b*c*f*g + 2*a^2*c^2*d*h - 2*a^2*c^2*e*g + a^2*c^2*f^2 - a*b^3*e*h - 4*a*b^2*c*d*h + a*b^2*c*e*g + 3*a*b*c^2*d*g - a*b*c^2*e*f - 2*a*c^3*d*f + a*c^3*e^2 + b^4*d*h - b^3*c*d*g + b^2*c^2*d*f - b*c^3*d*e + c^4*d^2

private def bil2 {R : Type} [CommRing R] (a b c x y : R) := a*x^2+b*x*y+c*y^2
private def bil4 {R : Type} [CommRing R] (d e f g h x y : R) :=
  d*x^4+e*x^3*y+f*x^2*y^2+g*x*y^3+h*y^4

private def b2 (a b c : B) (x y : Binary) := bil2 (cc a) (cc b) (cc c) x y
private def b4 (d e f g h : B) (x y : Binary) := bil4 (cc d) (cc e) (cc f) (cc g) (cc h) x y

private theorem b2h (a b c : B) {x y : Binary} (u : H xx yy 1 x) (v : H xx yy 1 y) :
    H xx yy 2 (b2 a b c x y) :=
  (((u.power 2).scale a).plus ((u.scale b).times v)).plus ((v.power 2).scale c)

private theorem b4h (a b c d e : B) {x y : Binary} (u : H xx yy 1 x) (v : H xx yy 1 y) :
    H xx yy 4 (b4 a b c d e x y) :=
  (((((u.power 4).scale a).plus (((u.power 3).scale b).times v)).plus
    (((u.power 2).scale c).times (v.power 2))).plus ((u.scale d).times (v.power 3))).plus
      ((v.power 4).scale e)

set_option maxHeartbeats 3000000 in
private theorem bz0 (a b c d e f g h : B) (x y : Binary)
    (u : H xx yy 1 x) (v : H xx yy 1 y) (hr : res4 a b c d e f g h = 1) :
    Split (b2 a b c x y) (b4 d e f g h x y) 1 (x^5*y^0) := by
  refine ⟨_,_,((((u.power 3).scale (a^3*h^2 - a^2*b*g*h - 2*a^2*c*f*h + a^2*c*g^2 + a*b^2*f*h + 3*a*b*c*e*h - a*b*c*f*g + a*c^2*d*h - 2*a*c^2*e*g + a*c^2*f^2 - b^3*e*h - b^2*c*d*h + b^2*c*e*g + b*c^2*d*g - b*c^2*e*f - c^3*d*f + c^3*e^2)).plus
    (((u.power 2).scale (-a^2*b*h^2 + a*b^2*g*h + 2*a*b*c*f*h - a*b*c*g^2 - a*c^2*e*h - b^3*f*h + b^2*c*f*g + b*c^2*d*h - b*c^2*f^2 - c^3*d*g + c^3*e*f)).times v)).plus
    ((u.scale (-a^2*c*h^2 + a*b^2*h^2 + a*b*c*g*h + a*c^2*f*h - a*c^2*g^2 - b^3*g*h + b^2*c*g^2 - b*c^2*f*g - c^3*d*h + c^3*e*g)).times (v.power 2))).plus
    ((v.power 3).scale (2*a*b*c*h^2 - a*c^2*g*h - b^3*h^2 + b^2*c*g*h - b*c^2*f*h + c^3*e*h)), (u.scale (a^2*c^2*h - 3*a*b^2*c*h + 2*a*b*c^2*g - a*c^3*f + b^4*h - b^3*c*g + b^2*c^2*f - b*c^3*e + c^4*d)).plus (v.scale (-2*a*b*c^2*h + a*c^3*g + b^3*c*h - b^2*c^2*g + b*c^3*f - c^4*e)), ?_⟩
  have he := congrArg cc hr
  simp only [res4, map_add, map_mul, map_sub, map_pow, map_ofNat, map_one] at he
  simp only [b2,b4,bil2,bil4,map_add,map_mul,map_sub,map_pow,map_neg,map_ofNat]
  linear_combination -(x^5*y^0) * he

set_option maxHeartbeats 3000000 in
private theorem bz1 (a b c d e f g h : B) (x y : Binary)
    (u : H xx yy 1 x) (v : H xx yy 1 y) (hr : res4 a b c d e f g h = 1) :
    Split (b2 a b c x y) (b4 d e f g h x y) 1 (x^4*y^1) := by
  refine ⟨_,_,((((u.power 3).scale (-2*a*b*c*d*h + a*c^2*d*g + b^3*d*h - b^2*c*d*g + b*c^2*d*f - c^3*d*e)).plus
    (((u.power 2).scale (a^3*h^2 - a^2*b*g*h - 2*a^2*c*f*h + a^2*c*g^2 + a*b^2*f*h + a*b*c*e*h - a*b*c*f*g + a*c^2*d*h - a*c^2*e*g + a*c^2*f^2 - b^2*c*d*h + b*c^2*d*g - c^3*d*f)).times v)).plus
    ((u.scale (-a^2*b*h^2 + a*b^2*g*h - a*b*c*g^2 - a*c^2*e*h + a*c^2*f*g + b*c^2*d*h - c^3*d*g)).times (v.power 2))).plus
    ((v.power 3).scale (-a^2*c*h^2 + a*b^2*h^2 - a*b*c*g*h + a*c^2*f*h - c^3*d*h)), (u.scale (2*a^2*b*c*h - a^2*c^2*g - a*b^3*h + a*b^2*c*g - a*b*c^2*f + a*c^3*e)).plus (v.scale (a^2*c^2*h - a*b^2*c*h + a*b*c^2*g - a*c^3*f + c^4*d)), ?_⟩
  have he := congrArg cc hr
  simp only [res4, map_add, map_mul, map_sub, map_pow, map_ofNat, map_one] at he
  simp only [b2,b4,bil2,bil4,map_add,map_mul,map_sub,map_pow,map_neg,map_ofNat]
  linear_combination -(x^4*y^1) * he

set_option maxHeartbeats 3000000 in
private theorem bz2 (a b c d e f g h : B) (x y : Binary)
    (u : H xx yy 1 x) (v : H xx yy 1 y) (hr : res4 a b c d e f g h = 1) :
    Split (b2 a b c x y) (b4 d e f g h x y) 1 (x^3*y^2) := by
  refine ⟨_,_,((((u.power 3).scale (a^2*c*d*h - a*b^2*d*h + a*b*c*d*g - a*c^2*d*f + c^3*d^2)).plus
    (((u.power 2).scale (a^2*c*e*h - a*b^2*e*h - 2*a*b*c*d*h + a*b*c*e*g + a*c^2*d*g - a*c^2*e*f + b^3*d*h - b^2*c*d*g + b*c^2*d*f)).times v)).plus
    ((u.scale (a^3*h^2 - a^2*b*g*h - a^2*c*f*h + a^2*c*g^2 + a*b*c*e*h + a*c^2*d*h - a*c^2*e*g - b^2*c*d*h + b*c^2*d*g)).times (v.power 2))).plus
    ((v.power 3).scale (-a^2*b*h^2 + a^2*c*g*h - a*c^2*e*h + b*c^2*d*h)), (u.scale (-a^3*c*h + a^2*b^2*h - a^2*b*c*g + a^2*c^2*f - a*c^3*d)).plus (v.scale (a^2*b*c*h - a^2*c^2*g + a*c^3*e - b*c^3*d)), ?_⟩
  have he := congrArg cc hr
  simp only [res4, map_add, map_mul, map_sub, map_pow, map_ofNat, map_one] at he
  simp only [b2,b4,bil2,bil4,map_add,map_mul,map_sub,map_pow,map_neg,map_ofNat]
  linear_combination -(x^3*y^2) * he

set_option maxHeartbeats 3000000 in
private theorem bz3 (a b c d e f g h : B) (x y : Binary)
    (u : H xx yy 1 x) (v : H xx yy 1 y) (hr : res4 a b c d e f g h = 1) :
    Split (b2 a b c x y) (b4 d e f g h x y) 1 (x^2*y^3) := by
  refine ⟨_,_,((((u.power 3).scale (a^2*b*d*h - a^2*c*d*g + a*c^2*d*e - b*c^2*d^2)).plus
    (((u.power 2).scale (a^2*b*e*h + a^2*c*d*h - a^2*c*e*g - a*b^2*d*h + a*b*c*d*g - a*c^2*d*f + a*c^2*e^2 - b*c^2*d*e + c^3*d^2)).times v)).plus
    ((u.scale (a^2*b*f*h + a^2*c*e*h - a^2*c*f*g - a*b^2*e*h - 2*a*b*c*d*h + a*b*c*e*g + a*c^2*d*g + b^3*d*h - b^2*c*d*g)).times (v.power 2))).plus
    ((v.power 3).scale (a^3*h^2 - a^2*c*f*h + a*b*c*e*h + a*c^2*d*h - b^2*c*d*h)), (u.scale (-a^3*b*h + a^3*c*g - a^2*c^2*e + a*b*c^2*d)).plus (v.scale (-a^3*c*h + a^2*c^2*f - a*b*c^2*e - a*c^3*d + b^2*c^2*d)), ?_⟩
  have he := congrArg cc hr
  simp only [res4, map_add, map_mul, map_sub, map_pow, map_ofNat, map_one] at he
  simp only [b2,b4,bil2,bil4,map_add,map_mul,map_sub,map_pow,map_neg,map_ofNat]
  linear_combination -(x^2*y^3) * he

set_option maxHeartbeats 3000000 in
private theorem bz4 (a b c d e f g h : B) (x y : Binary)
    (u : H xx yy 1 x) (v : H xx yy 1 y) (hr : res4 a b c d e f g h = 1) :
    Split (b2 a b c x y) (b4 d e f g h x y) 1 (x^1*y^4) := by
  refine ⟨_,_,((((u.power 3).scale (-a^3*d*h + a^2*c*d*f - a*b*c*d*e - a*c^2*d^2 + b^2*c*d^2)).plus
    (((u.power 2).scale (-a^3*e*h + a^2*b*d*h - a^2*c*d*g + a^2*c*e*f - a*b*c*e^2 + b^2*c*d*e - b*c^2*d^2)).times v)).plus
    ((u.scale (-a^3*f*h + a^2*b*e*h + a^2*c*d*h - a^2*c*e*g + a^2*c*f^2 - a*b^2*d*h + a*b*c*d*g - a*b*c*e*f - 2*a*c^2*d*f + a*c^2*e^2 + b^2*c*d*f - b*c^2*d*e + c^3*d^2)).times (v.power 2))).plus
    ((v.power 3).scale (-a^3*g*h + a^2*b*f*h + a^2*c*e*h - a*b^2*e*h - 2*a*b*c*d*h + b^3*d*h)), (u.scale (a^4*h - a^3*c*f + a^2*b*c*e + a^2*c^2*d - a*b^2*c*d)).plus (v.scale (a^3*c*g - a^2*b*c*f - a^2*c^2*e + a*b^2*c*e + 2*a*b*c^2*d - b^3*c*d)), ?_⟩
  have he := congrArg cc hr
  simp only [res4, map_add, map_mul, map_sub, map_pow, map_ofNat, map_one] at he
  simp only [b2,b4,bil2,bil4,map_add,map_mul,map_sub,map_pow,map_neg,map_ofNat]
  linear_combination -(x^1*y^4) * he

set_option maxHeartbeats 3000000 in
private theorem bz5 (a b c d e f g h : B) (x y : Binary)
    (u : H xx yy 1 x) (v : H xx yy 1 y) (hr : res4 a b c d e f g h = 1) :
    Split (b2 a b c x y) (b4 d e f g h x y) 1 (x^0*y^5) := by
  refine ⟨_,_,((((u.power 3).scale (a^3*d*g - a^2*b*d*f - a^2*c*d*e + a*b^2*d*e + 2*a*b*c*d^2 - b^3*d^2)).plus
    (((u.power 2).scale (-a^3*d*h + a^3*e*g - a^2*b*e*f + a^2*c*d*f - a^2*c*e^2 + a*b^2*e^2 + a*b*c*d*e - a*c^2*d^2 - b^3*d*e + b^2*c*d^2)).times v)).plus
    ((u.scale (-a^3*e*h + a^3*f*g + a^2*b*d*h - a^2*b*f^2 - a^2*c*d*g + a*b^2*e*f + 2*a*b*c*d*f - a*b*c*e^2 - b^3*d*f + b^2*c*d*e - b*c^2*d^2)).times (v.power 2))).plus
    ((v.power 3).scale (-a^3*f*h + a^3*g^2 + a^2*b*e*h - a^2*b*f*g + a^2*c*d*h - 2*a^2*c*e*g + a^2*c*f^2 - a*b^2*d*h + a*b^2*e*g + 3*a*b*c*d*g - a*b*c*e*f - 2*a*c^2*d*f + a*c^2*e^2 - b^3*d*g + b^2*c*d*f - b*c^2*d*e + c^3*d^2)), (u.scale (-a^4*g + a^3*b*f + a^3*c*e - a^2*b^2*e - 2*a^2*b*c*d + a*b^3*d)).plus (v.scale (a^4*h - a^3*b*g - a^3*c*f + a^2*b^2*f + 2*a^2*b*c*e + a^2*c^2*d - a*b^3*e - 3*a*b^2*c*d + b^4*d)), ?_⟩
  have he := congrArg cc hr
  simp only [res4, map_add, map_mul, map_sub, map_pow, map_ofNat, map_one] at he
  simp only [b2,b4,bil2,bil4,map_add,map_mul,map_sub,map_pow,map_neg,map_ofNat]
  linear_combination -(x^0*y^5) * he


private theorem cover_res (a b c d e f g h : B) (x y : Binary)
    (u : H xx yy 1 x) (v : H xx yy 1 y) (i : H x y 1 xx) (j : H x y 1 yy)
    (hr : res4 a b c d e f g h = 1) :
    Covers (b2 a b c x y) (b4 d e f g h x y) := by
  refine cover_aux (x:=x) (y:=y) ?_ i j u v
  intro m n hmn
  have hn : n ≤ 5 := by omega
  interval_cases n
  · have hm : m = 5 := by omega
    subst m
    exact bz0 _ _ _ _ _ _ _ _ x y u v hr
  · have hm : m = 4 := by omega
    subst m
    exact bz1 _ _ _ _ _ _ _ _ x y u v hr
  · have hm : m = 3 := by omega
    subst m
    exact bz2 _ _ _ _ _ _ _ _ x y u v hr
  · have hm : m = 2 := by omega
    subst m
    exact bz3 _ _ _ _ _ _ _ _ x y u v hr
  · have hm : m = 1 := by omega
    subst m
    exact bz4 _ _ _ _ _ _ _ _ x y u v hr
  · have hm : m = 0 := by omega
    subst m
    exact bz5 _ _ _ _ _ _ _ _ x y u v hr

/- The five identities compare coefficients of t D² = E H + n F. -/
private def HF (a b c d e f n t : B) :=
  ∃ p q r i j k l o : B,
  t*d^2-a*p = n*i ∧
  t*(4*d*e)-(a*q+2*b*p) = n*j ∧
  t*(2*d*f+4*e^2)-(a*r+2*b*q+c*p) = n*k ∧
  t*(4*e*f)-(2*b*r+c*q) = n*l ∧
  t*f^2-c*r = n*o

private theorem HF.lin {a b c d e f n t s : B} (u v : B)
    (ht : HF a b c d e f n t) (hs : HF a b c d e f n s) :
    HF a b c d e f n (u*t+v*s) := by
  obtain ⟨p,q,r,i,j,k,l,o,h1,h2,h3,h4,h5⟩ := ht
  obtain ⟨P,Q,R,I,J,K,L,O,g1,g2,g3,g4,g5⟩ := hs
  refine ⟨u*p+v*P,u*q+v*Q,u*r+v*R,u*i+v*I,u*j+v*J,u*k+v*K,u*l+v*L,u*o+v*O,?_,?_,?_,?_,?_⟩
  · linear_combination u*h1+v*g1
  · linear_combination u*h2+v*g2
  · linear_combination u*h3+v*g3
  · linear_combination u*h4+v*g4
  · linear_combination u*h5+v*g5

private theorem twoWeights (x y u v : B) :
    ∃ p q, (u*x+v*y)^3 = p*x^2+q*y^2 :=
  ⟨u^2*(u*x+3*v*y),v^2*(3*u*x+v*y),by ring⟩

/- Upgrade the unit ideal generated by three values of E to their squares. -/
private theorem threeWeights (x y z u v w : B) (h : u*x+v*y+w*z=1) :
    ∃ p q r, p*x^2+q*y^2+r*z^2=1 := by
  obtain ⟨p,q,hp⟩ := twoWeights x y u v
  let a := u*x+v*y
  let b := w*z
  have ha : a+b=1 := h
  refine ⟨(a+4*b)*p,(a+4*b)*q,w^2*(6*a^2+4*a*b+b^2),?_⟩
  calc
    _ = (a+4*b)*a^3+b^2*(6*a^2+4*a*b+b^2) := by
      change a^3 = _ at hp
      rw [hp]; dsimp [b]; ring
    _ = (a+b)^4 := by ring
    _ = 1 := by rw [ha,one_pow]

/- Evaluate at (1,0), (0,1), (1,1) in turn. The parameters b and e are half
   the mixed coefficients. The last five witnesses are the coefficients of F. -/
set_option maxHeartbeats 1800000 in
private theorem localHF0 (a b c d e f m n : B)
    (hn : a*f+c*d-2*b*e = n) (hm : a*c-b^2 = -m*n) :
    HF a b c d e f n (a^2) := by
  refine ⟨2*a*d*(d)-4*a*(d*f-e^2)*(0)-d^2*(a),
    2*a*d*(2*e)-4*a*(d*f-e^2)*(0)-d^2*(2*b),
    2*a*d*(f)-4*a*(d*f-e^2)*(1)-d^2*(c),
    (0)*(4*m*d^2+2*a*(d)+2*d*(a)-n*(0)),
    (0)*(4*m*2*d*e+2*a*(2*e)+2*d*(2*b)-n*(0))+(0)*(4*m*d^2+2*a*(d)+2*d*(a)-n*(0)),
    (0)*(4*m*e^2+2*a*(f)+2*d*(c)-n*(1))+(0)*(4*m*2*d*e+2*a*(2*e)+2*d*(2*b)-n*(0))+(1)*(4*m*d^2+2*a*(d)+2*d*(a)-n*(0)),
    (0)*(4*m*e^2+2*a*(f)+2*d*(c)-n*(1))+(1)*(4*m*2*d*e+2*a*(2*e)+2*d*(2*b)-n*(0)),
    (1)*(4*m*e^2+2*a*(f)+2*d*(c)-n*(1)),?_,?_,?_,?_,?_⟩
  all_goals subst n
  · linear_combination (-4*((0)*(d^2))) * hm
  · linear_combination (-4*((0)*(2*d*e)+(0)*(d^2))) * hm
  · linear_combination (-4*((0)*(e^2)+(0)*(2*d*e)+(1)*(d^2))) * hm
  · linear_combination (-4*((0)*(e^2)+(1)*(2*d*e))) * hm
  · linear_combination (-4*((1)*(e^2))) * hm

set_option maxHeartbeats 1800000 in
private theorem localHF1 (a b c d e f m n : B)
    (hn : a*f+c*d-2*b*e = n) (hm : a*c-b^2 = -m*n) :
    HF a b c d e f n (c^2) := by
  refine ⟨2*c*f*(d)-4*c*(d*f-e^2)*(1)-f^2*(a),
    2*c*f*(2*e)-4*c*(d*f-e^2)*(0)-f^2*(2*b),
    2*c*f*(f)-4*c*(d*f-e^2)*(0)-f^2*(c),
    (1)*(4*m*e^2+2*c*(d)+2*f*(a)-n*(1)),
    (1)*(4*m*2*e*f+2*c*(2*e)+2*f*(2*b)-n*(0))+(0)*(4*m*e^2+2*c*(d)+2*f*(a)-n*(1)),
    (1)*(4*m*f^2+2*c*(f)+2*f*(c)-n*(0))+(0)*(4*m*2*e*f+2*c*(2*e)+2*f*(2*b)-n*(0))+(0)*(4*m*e^2+2*c*(d)+2*f*(a)-n*(1)),
    (0)*(4*m*f^2+2*c*(f)+2*f*(c)-n*(0))+(0)*(4*m*2*e*f+2*c*(2*e)+2*f*(2*b)-n*(0)),
    (0)*(4*m*f^2+2*c*(f)+2*f*(c)-n*(0)),?_,?_,?_,?_,?_⟩
  all_goals subst n
  · linear_combination (-4*((1)*(e^2))) * hm
  · linear_combination (-4*((1)*(2*e*f)+(0)*(e^2))) * hm
  · linear_combination (-4*((1)*(f^2)+(0)*(2*e*f)+(0)*(e^2))) * hm
  · linear_combination (-4*((0)*(f^2)+(0)*(2*e*f))) * hm
  · linear_combination (-4*((0)*(f^2))) * hm

set_option maxHeartbeats 1800000 in
private theorem localHF2 (a b c d e f m n : B)
    (hn : a*f+c*d-2*b*e = n) (hm : a*c-b^2 = -m*n) :
    HF a b c d e f n ((a+2*b+c)^2) := by
  refine ⟨2*(a+2*b+c)*(d+2*e+f)*(d)-4*(a+2*b+c)*(d*f-e^2)*(1)-(d+2*e+f)^2*(a),
    2*(a+2*b+c)*(d+2*e+f)*(2*e)-4*(a+2*b+c)*(d*f-e^2)*(-2)-(d+2*e+f)^2*(2*b),
    2*(a+2*b+c)*(d+2*e+f)*(f)-4*(a+2*b+c)*(d*f-e^2)*(1)-(d+2*e+f)^2*(c),
    (1)*(4*m*(d+e)^2+2*(a+2*b+c)*(d)+2*(d+2*e+f)*(a)-n*(1)),
    (1)*(4*m*2*(d+e)*(e+f)+2*(a+2*b+c)*(2*e)+2*(d+2*e+f)*(2*b)-n*(-2))+(-2)*(4*m*(d+e)^2+2*(a+2*b+c)*(d)+2*(d+2*e+f)*(a)-n*(1)),
    (1)*(4*m*(e+f)^2+2*(a+2*b+c)*(f)+2*(d+2*e+f)*(c)-n*(1))+(-2)*(4*m*2*(d+e)*(e+f)+2*(a+2*b+c)*(2*e)+2*(d+2*e+f)*(2*b)-n*(-2))+(1)*(4*m*(d+e)^2+2*(a+2*b+c)*(d)+2*(d+2*e+f)*(a)-n*(1)),
    (-2)*(4*m*(e+f)^2+2*(a+2*b+c)*(f)+2*(d+2*e+f)*(c)-n*(1))+(1)*(4*m*2*(d+e)*(e+f)+2*(a+2*b+c)*(2*e)+2*(d+2*e+f)*(2*b)-n*(-2)),
    (1)*(4*m*(e+f)^2+2*(a+2*b+c)*(f)+2*(d+2*e+f)*(c)-n*(1)),?_,?_,?_,?_,?_⟩
  all_goals subst n
  · linear_combination (-4*((1)*((d+e)^2))) * hm
  · linear_combination (-4*((1)*(2*(d+e)*(e+f))+(-2)*((d+e)^2))) * hm
  · linear_combination (-4*((1)*((e+f)^2)+(-2)*(2*(d+e)*(e+f))+(1)*((d+e)^2))) * hm
  · linear_combination (-4*((-2)*((e+f)^2)+(1)*(2*(d+e)*(e+f)))) * hm
  · linear_combination (-4*((1)*((e+f)^2))) * hm

private theorem globalHF (a b c d e f m n u v w : B)
    (hn : a*f+c*d-2*b*e = n) (hm : a*c-b^2 = -m*n)
    (hw : u*a+v*c+w*(a+2*b+c)=1) : HF a b c d e f n 1 := by
  obtain ⟨p,q,r,h⟩ := threeWeights _ _ _ _ _ _ hw
  rw [← h]
  have H := HF.lin 1 r (HF.lin p q (localHF0 _ _ _ _ _ _ _ _ hn hm)
    (localHF1 _ _ _ _ _ _ _ _ hn hm)) (localHF2 _ _ _ _ _ _ _ _ hn hm)
  rwa [one_mul] at H

set_option maxHeartbeats 4000000 in
private theorem rsquare (a b c d e f p q r : B) :
    res4 a (2*b) c (d^2-a*p) (4*d*e-(a*q+2*b*p))
      (2*d*f+4*e^2-(a*r+2*b*q+c*p)) (4*e*f-(2*b*r+c*q)) (f^2-c*r) =
      ((a*f+c*d-2*b*e)^2 - 4*(a*c-b^2)*(d*f-e^2))^2 := by
  unfold res4
  ring

private theorem rscale (a b c i j k l o n : B) :
    res4 a b c (n*i) (n*j) (n*k) (n*l) (n*o) = n^2*res4 a b c i j k l o := by
  unfold res4
  ring

/- Cancel the nonzero factor n² in B before specializing any parameters.
   The scalar resultant identity yields splitting over B in every linear basis. -/
private theorem qpair (a b c d e f m n u v w : B)
    (hn : a*f+c*d-2*b*e = n) (hm : a*c-b^2 = -m*n)
    (hw : u*a+v*c+w*(a+2*b+c)=1)
    (hp : n=1-4*m*(d*f-e^2)) (h0 : n ≠ 0)
    (x y : Binary) (hx1 : H xx yy 1 x) (hy1 : H xx yy 1 y)
    (hi : H x y 1 xx) (hj : H x y 1 yy) :
    ∃ F T : Binary, H xx yy 4 F ∧ H xx yy 2 T ∧ Covers (b2 a (2*b) c x y) F ∧
      (b2 d (2*e) f x y)^2 = b2 a (2*b) c x y*T+cc n*F := by
  obtain ⟨p,q,r,i,j,k,l,o,h1,h2,h3,h4,h5⟩ := globalHF _ _ _ _ _ _ _ _ _ _ _ hn hm hw
  simp only [one_mul] at h1 h2 h3 h4 h5
  have hs := rsquare a b c d e f p q r
  have hn' : n^2-4*(-m*n)*(d*f-e^2)=n := by linear_combination n*hp
  rw [h1,h2,h3,h4,h5,rscale,hn,hm,hn'] at hs
  have hr : res4 a (2*b) c i j k l o = 1 :=
    mul_left_cancel₀ (pow_ne_zero 2 h0) (hs.trans (mul_one _).symm)
  refine ⟨_,_,b4h i j k l o hx1 hy1,b2h p q r hx1 hy1,
    cover_res _ _ _ _ _ _ _ _ _ _ hx1 hy1 hi hj hr,?_⟩
  have e1 := congrArg cc h1
  have e2 := congrArg cc h2
  have e3 := congrArg cc h3
  have e4 := congrArg cc h4
  have e5 := congrArg cc h5
  simp only [b2,b4,bil2,bil4,map_add,map_sub,map_pow,map_mul,map_ofNat] at e1 e2 e3 e4 e5 ⊢
  linear_combination x^4*e1+x^3*y*e2+x^2*y^2*e3+x*y^3*e4+y^4*e5
private def halfB : B := MvPolynomial.C (2⁻¹ : ℂ)
private theorem half_ok : 2 * halfB = 1 := by
  have h : (2:ℂ) * 2⁻¹ = 1 := by norm_num
  simpa only [halfB,map_mul,map_one,map_ofNat] using congrArg (MvPolynomial.C (σ:=Fin 4)) h

section
variable {R T : Type} [CommRing R] [CommRing T]
private def wedge (p q : R × R) := p.1*q.2-p.2*q.1
private def tw (p : R × R) (f : R) (v : R × R) : R × R :=
  (v.1+f*wedge p v*p.1,v.2+f*wedge p v*p.2)

/- Use three transvections to lift an odd direction via its even multiples. -/
private def sh (k d e : R) (p q : R × R) (f : R) (v : R × R) :=
  tw p ((1-k*d)*f) (tw q ((e-k*d)*f) (tw (p+q) (k*d*f) v))

private def mp (g : R →+* T) (p : R × R) := (g p.1,g p.2)
private theorem mp_add (g : R →+* T) (p q : R × R) :
    mp g (p+q) = mp g p+mp g q := by simp [mp,Prod.mk_add_mk]
private theorem mp_tw (g : R →+* T) (p : R × R) (f : R) (v : R × R) :
    mp g (tw p f v) = tw (mp g p) (g f) (mp g v) := by simp [mp,tw,wedge]
private theorem mp_sh (g : R →+* T) (k d e : R) (p q : R × R) (f : R) (v : R × R) :
    mp g (sh k d e p q f v) = sh (g k) (g d) (g e) (mp g p) (mp g q) (g f) (mp g v) := by
  simp only [sh,mp_tw,mp_add,map_sub,map_one,map_mul]

private theorem tw_det (p : R × R) (f : R) (v w : R × R) :
    wedge (tw p f v) (tw p f w) = wedge v w := by
  simp only [tw,wedge]
  ring
private theorem sh_det (k d e : R) (p q : R × R) (f : R) (v w : R × R) :
    wedge (sh k d e p q f v) (sh k d e p q f w) = wedge v w := by
  simp only [sh,tw_det]

private theorem wedge_tw (p q v : R × R) (f : R) (h : wedge p q = 0) :
    wedge p (tw q f v) = wedge p v := by
  simp only [tw,wedge] at *
  linear_combination f*(q.1*v.2-q.2*v.1)*h

private theorem sh_par (k d e : R) (p q v : R × R) (f : R) (h : wedge p q = 0) :
    sh k d e p q f v =
      (v.1+f*(wedge p v*p.1+e*wedge q v*q.1+k*d*(wedge p v*q.1+wedge q v*p.1)),
       v.2+f*(wedge p v*p.2+e*wedge q v*q.2+k*d*(wedge p v*q.2+wedge q v*p.2))) := by
  have hp : wedge p (p+q) = 0 := by simp [wedge] at *; linear_combination h
  have hq : wedge q (p+q) = 0 := by simp [wedge] at *; linear_combination -h
  unfold sh
  rw [tw, wedge_tw _ _ _ _ h,wedge_tw _ _ _ _ hp]
  rw [tw,wedge_tw _ _ _ _ hq]
  apply Prod.ext <;> simp only [tw,wedge,Prod.fst_add,Prod.snd_add] <;> ring

private theorem sh_odd (k d e s r : R) (p v : R × R) (f : R)
    (hk : 2*k=1) (hn : s^2+d*s*r+e*r^2=1) :
    sh k d e (s*p.1,s*p.2) (r*p.1,r*p.2) f v = tw p f v := by
  rw [sh_par _ _ _ _ _ _ _ (by unfold wedge; ring)]
  have he : s^2+2*k*d*s*r+e*r^2=1 := by rw [hk,one_mul,hn]
  apply Prod.ext <;> simp only [tw,wedge]
  · linear_combination f*(p.1*v.2-p.2*v.1)*p.1*he
  · linear_combination f*(p.1*v.2-p.2*v.1)*p.2*he

private theorem frame_entry (k d e a b c P Q u v : R)
    (hk : 2*k=1) (hn : c+b*d+a*e=1) (h1 : c*Q=b*P) (h2 : a*P=b*Q) :
    (c*u+b*v)*P+e*(b*u+a*v)*Q+k*d*((c*u+b*v)*Q+(b*u+a*v)*P)=u*P+v*Q := by
  linear_combination (u*P+v*Q)*hn + (k*d*u-v)*h1 + (k*d*v-e*u)*h2 + d*b*(u*P+v*Q)*hk

private theorem sh_frame (k d e a b c : R) (p q z : R × R) (f u v : R)
    (hk : 2*k=1) (hn : c+b*d+a*e=1)
    (hp : wedge p q=0) (h1 : c*q.1=b*p.1) (h2 : a*p.1=b*q.1)
    (h3 : c*q.2=b*p.2) (h4 : a*p.2=b*q.2)
    (h5 : wedge p z=c*u+b*v) (h6 : wedge q z=b*u+a*v) :
    sh k d e p q f z = (z.1+f*(u*p.1+v*q.1),z.2+f*(u*p.2+v*q.2)) := by
  rw [sh_par _ _ _ _ _ _ _ hp,h5,h6,frame_entry _ _ _ _ _ _ _ _ _ _ hk hn h1 h2,
      frame_entry _ _ _ _ _ _ _ _ _ _ hk hn h3 h4]

/- Modulo ca = b² this represents the four even columns corresponding to
   multiplying each column of the orthogonal change by s and by r. -/
private def fr (a b c d e x y z w : R) : R × R :=
  (c*x+b*y+(c*d+b*e)*z+(b*d+a*e)*w,b*x+a*y-c*z-b*w)

private theorem up (k d e a b c t x y z w : R)
    (hk : 2*k=1) (hn : c+b*d+a*e=1) (hm : c*a=b^2) :
    sh k d e (c,b) (b,a) (-t) (fr a b c d e x y z w) =
      fr a b c d e (x+t*z) (y+t*w) z w := by
  rw [sh_frame k d e a b c _ _ _ _ (-z) (-w) hk hn]
  · apply Prod.ext <;> simp only [fr] <;> ring
  · unfold wedge; linear_combination hm
  · exact mul_comm _ _
  · linear_combination hm
  · linear_combination hm
  · exact mul_comm _ _
  · unfold wedge fr
    linear_combination (y+e*z)*hm - (c*z+b*w)*hn
  · unfold wedge fr
    linear_combination (-x-d*z+w)*hm - (b*z+a*w)*hn

private theorem lo (k d e a b c t x y z w : R)
    (hk : 2*k=1) (hn : c+b*d+a*e=1) (hm : c*a=b^2) :
    sh k d e (c*d+b*e,-c) (b*d+a*e,-b) t (fr a b c d e x y z w) =
      fr a b c d e x y (z+t*x) (w+t*y) := by
  rw [sh_frame k d e a b c _ _ _ _ x y hk hn]
  · apply Prod.ext <;> simp only [fr] <;> ring
  · unfold wedge; linear_combination e*hm
  · linear_combination e*hm
  · linear_combination d*hm
  · ring
  · linear_combination -hm
  · unfold wedge fr
    linear_combination (-e*x+d*y+e*w)*hm + (c*x+b*y)*hn
  · unfold wedge fr
    linear_combination (-e*z-y)*hm + (b*x+a*y)*hn
end
section
variable {R T : Type} [CommRing R] [CommRing T]

/- The two antidiagonal factors are products of three shears each. The final
   transvection is applied before rescaling the second coordinate. -/
private def raw (k d e a b c i : R) (v : R × R) :=
  let U := sh k d e (c,b) (b,a)
  let V := sh k d e (c*d+b*e,-c) (b*d+a*e,-b)
  U d (U (-i) (V i (U (-i) (U 1 (V 1 (U 1 v))))))

private theorem raw_det (k d e a b c i : R) (v w : R × R) :
    wedge (raw k d e a b c i v) (raw k d e a b c i w) = wedge v w := by
  unfold raw
  simp only [sh_det]

private theorem mp_raw (g : R →+* T) (k d e a b c i : R) (v : R × R) :
    mp g (raw k d e a b c i v) =
    raw (g k) (g d) (g e) (g a) (g b) (g c) (g i) (mp g v) := by
  simp only [raw,mp_sh,map_neg,map_one]
  simp only [mp,map_add,map_mul,map_neg]

set_option maxHeartbeats 900000 in
private theorem raw_mod (k d e a b c i : R)
    (hk : 2*k=1) (hn : c+b*d+a*e=1) (hm : c*a=b^2) (hi : i^2 = -1) :
    raw k d e a b c i (1,0) = (i*(c-a*e),i*(2*b+a*d)) := by
  have hs : (1,0) = fr a b c d e 1 0 0 1 := by
    apply Prod.ext <;> simp only [fr]
    · linear_combination -hn
    · ring
  have U := fun t x y z w => up k d e a b c t x y z w hk hn hm
  have V := fun t x y z w => lo k d e a b c t x y z w hk hn hm
  rw [hs]
  unfold raw
  try dsimp only
  have U1 := U (-1)
  rw [neg_neg] at U1
  have Ud := U (-d)
  rw [neg_neg] at Ud
  rw [U1,V,U1,U,V,U,Ud]
  apply Prod.ext <;> simp only [fr]
  · linear_combination (c*i-b+b*e)*hi
  · linear_combination (b*i-b*d-a-c)*hi
end

private theorem raw_basis (a b c d e m : B) (hn : c+b*d+a*e=1) (hm : c*a-b^2=m) :
    ∃ v t y z : B, y*v+z*t=1 ∧ m ∣ v-(c-a*e) ∧ m ∣ t-(2*b+a*d) := by
  let i : B := MvPolynomial.C Complex.I
  have hi : i^2 = -1 := by
    simpa only [i,map_pow,map_neg,map_one] using
      congrArg (MvPolynomial.C (σ:=Fin 4)) Complex.I_sq
  let r := raw halfB d e a b c i (1,0)
  let s := raw halfB d e a b c i (0,1)
  have hr : r.1*s.2-r.2*s.1=1 := by
    change wedge r s = 1
    rw [show wedge r s = _ from raw_det _ _ _ _ _ _ _ _ _]
    simp [wedge]
  refine ⟨-i*r.1,-i*r.2,i*s.2,-i*s.1,?_,?_⟩
  · linear_combination -i^2*hr-hi
  let I := Ideal.span ({m} : Set B)
  let g := Ideal.Quotient.mk I
  have hk' := congrArg g half_ok
  have hn' := congrArg g hn
  have hm' := congrArg g hm
  have hi' := congrArg g hi
  have h0 : g m = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  simp only [map_mul,map_add,map_sub,map_pow,map_one,map_ofNat,map_neg,h0,sub_eq_zero]
    at hk' hn' hm' hi'
  have h : mp g r = (g i*(g c-g a*g e),g i*(2*g b+g a*g d)) := by
    dsimp only [r]
    rw [mp_raw,show mp g (1,0) = (1,0) by simp [mp]]
    exact raw_mod _ _ _ _ _ _ _ hk' hn' hm' hi'
  constructor <;> apply Ideal.mem_span_singleton.mp <;> apply (Ideal.Quotient.eq (I:=I)).mp
  · change g (-i*r.1) = g (c-a*e)
    rw [map_mul,map_neg,map_sub,map_mul,show g r.1 = _ from congrArg Prod.fst h]
    linear_combination -(g c-g a*g e)*hi'
  · change g (-i*r.2) = g (2*b+a*d)
    rw [map_mul,map_neg,map_add,map_mul,map_mul,map_ofNat,show g r.2 = _ from congrArg Prod.snd h]
    linear_combination -(2*g b+g a*g d)*hi'

/- Write E = C - 2mD. The quotients dv and dt are taken in B, where
   vanishing in the principal quotient gives actual divisibility. -/
private theorem orth (a b c d e m : B) (hn : c+b*d+a*e=1) (hm : c*a-b^2=m)
    (hm0 : m ≠ 0) :
    ∃ D L F y z w : B, a*D+c*F-2*b*L=1 ∧
      y*(c-2*m*D)+z*(a-2*m*F)+w*((c-2*m*D)+2*(b-2*m*L)+(a-2*m*F))=1 := by
  obtain ⟨v,t,u,j,hu,⟨dv,hv⟩,⟨dt,ht⟩⟩ := raw_basis _ _ _ _ _ _ hn hm
  let k := halfB
  have hk : 2*k=1 := half_ok
  let r := a*v-b*t
  let g := 2+a*dv-b*dt
  have hr : r+a=m*g := by
    dsimp only [r,g]
    linear_combination a*hv-b*ht+2*hm-a*hn
  let D := k*(e*g-dv)
  let L := k*k*(-d*g-dt)
  let F := k*g
  have hD : c-2*m*D=v-e*r := by
    dsimp only [D]
    linear_combination -hv+e*hr-m*(e*g-dv)*hk
  have hL : 2*(b-2*m*L)=t+d*r := by
    dsimp only [L]
    linear_combination -ht-d*hr-m*(-d*g-dt)*(2*k+1)*hk
  have hF : a-2*m*F= -r := by
    dsimp only [F]
    linear_combination hr-m*g*hk
  refine ⟨D,L,F,u-j,-e*u+(d-1)*j,j,?_,?_⟩
  · have hh : a*(c-2*m*D)+c*(a-2*m*F)-b*(2*(b-2*m*L))=0 := by
      rw [hD,hF,hL]
      have he : a*v-b*t=r := rfl
      linear_combination he-r*hn
    apply mul_left_cancel₀ (show 2*m ≠ 0 from mul_ne_zero (by norm_num) hm0)
    linear_combination 2*hm-hh
  · rw [hD,hL,hF]
    linear_combination hu

/- Keep specialization valid over arbitrary commutative rings, including the
   rings with nilpotents used in the last exact division. -/
private def Spec3 {R : Type} [CommRing R] (g : B →+* R) (a b d e : B) (s r h : R) :=
  g a=r^2 ∧ g b=s*r ∧ g d=s*h ∧ g e=h^2

private theorem w_eq {R : Type} [CommRing R] (g : B →+* R) {a b d e : B} {s r h : R}
    (hs : Spec3 g a b d e s r h) (hn : s^2+r*h=1) :
    g (b*d+a*e)=r*h ∧ g (1-(b*d+a*e))=s^2 := by
  obtain ⟨i,j,k,l⟩ := hs
  have hh : g (b*d+a*e) = r*h := by
    rw [map_add,map_mul,map_mul,i,j,k,l]
    linear_combination r*h*hn
  refine ⟨hh,?_⟩
  rw [map_sub,map_one,hh]
  linear_combination -hn

private theorem rhoAux (w : B) :
    let p := halfB+(halfB^2+halfB^3)*w
    ∃ A D : B,
    1-(1-w)*(2*p-w*(1-w)*p^2)^2=w^2*A ∧
    1-(1-w*(1-w)*p)*(2*p-w*(1-w)*p^2)=w^2*D := by
  let k := halfB
  have hk : 2*k=1 := half_ok
  let m := k^2+k^3
  let p := k+m*w
  let u := p^2-m*(p+k)
  let v := p-m
  have hd : 2*p-w*(1-w)*p^2=1+k*w+w^2*u := by
    dsimp only [p,u,m]
    linear_combination (1+w*(k^2+k))*hk
  have hs : 1-w*(1-w)*p=1-k*w+w^2*v := by dsimp only [v,p]; ring
  refine ⟨2*k-(1-w)*(2*u+(k+w*u)^2),-u-v-(-k+w*v)*(k+w*u),?_,?_⟩
  · rw [hd]
    linear_combination -w*hk
  · rw [hd,hs]
    ring

/- Require the parameter substitution to fix the quadric and to map the
   hyperplane of last coordinate zero to a normalized point of the quadric. -/
private def GoodRho (a b d e l : B) : Prop :=
  (∀ {R : Type} [CommRing R] (g : B →+* R) (s r h : R), s^2+r*h=1 →
     Spec3 g (z0 0) (z0 1) (z0 2) (z0 3) s r h → Spec3 g a b d e s r h) ∧
  (∀ {R : Type} [CommRing R] (g : B →+* R), g (z0 3)=0 →
    ∃ s r h : R, s^2+r*h=1 ∧ Spec3 g a b d e s r h ∧ s+g l*h=1)

private theorem rho_build :
    ∃ a b d e l : B, GoodRho a b d e l ∧ (1-(b*d+a*e))*a-b^2 ≠ 0 := by
  let a := z0 0
  let b := z0 1
  let d := z0 2
  let e := z0 3
  let w := b*d+a*e
  let p := halfB+(halfB^2+halfB^3)*w
  obtain ⟨A,D,hA,hD⟩ := rhoAux w
  change 1-(1-w)*(2*p-w*(1-w)*p^2)^2=w^2*A at hA
  change 1-(1-w*(1-w)*p)*(2*p-w*(1-w)*p^2)=w^2*D at hD
  let l := b*p
  let S' := 1-l*d
  let T := 2*l-l^2*d
  refine ⟨T^2+e*(a^2*A),S'*T+e*(a*b*D),S'*d+e*(b*(1-w)*p),d^2+e*w,l,⟨?_,?_⟩,?_⟩
  · intro R inst g s r h hn hg
    have hw : g w=r*h := (w_eq g hg hn).1
    have hw' : 1-g w=s^2 := by rw [hw]; linear_combination -hn
    obtain ⟨ha,hb,hd,he⟩ := hg
    change g a = _ at ha
    change g b = _ at hb
    change g d = _ at hd
    change g e = _ at he
    have hbd : g b*g d=g w*(1-g w) := by rw [hw',hw,hb,hd]; ring
    have hsq : g b^2=g a*(1-g w) := by rw [hw',hb,ha]; ring
    have hwa : g a*g e=g w^2 := by rw [hw,ha,he]; ring
    have hs : g S'=1-g w*(1-g w)*g p := by
      rw [← hbd]
      dsimp only [S',l]
      simp only [map_sub,map_one,map_mul]
      ring
    have ht : g T=g b*(2*g p-g w*(1-g w)*g p^2) := by
      rw [← hbd]
      dsimp only [T,l]
      simp only [map_sub,map_mul,map_pow,map_ofNat]
      ring
    have h1 := congrArg g hA
    have h2 := congrArg g hD
    simp only [map_sub,map_pow,map_mul,map_one,map_ofNat] at h1 h2
    unfold Spec3
    rw [← ha,← hb,← hd,← he]
    simp only [map_add,map_pow,map_mul,ht,hs,map_sub,map_one]
    refine ⟨?_,?_,?_,?_⟩
    · rw [mul_pow,hsq]
      linear_combination -g a*h1+g a*g A*hwa
    · linear_combination -g b*h2+g b*g D*hwa
    · rw [hw, hb,hd,he]
      ring
    · rw [hw,hd,he]
      linear_combination h^2*hn
  · intro R inst g hg
    change g e=0 at hg
    refine ⟨g S',g T,g d,?_,?_,?_⟩
    · unfold S' T
      simp only [map_sub,map_one,map_ofNat,map_mul,map_pow]
      ring
    · simp [Spec3,hg]
    · simp [S']
  · let g : B →+* ℂ := MvPolynomial.eval ![0,1,1,1]
    have ha : g a=0 := by simp [g,a,z0]
    have hb : g b=1 := by simp [g,b,z0]
    have hd : g d=1 := by simp [g,d,z0]
    have he : g e=1 := by simp [g,e,z0]
    have hw : g w=1 := by simp [w,ha,hb,hd,he]
    have hk : g halfB=2⁻¹ := MvPolynomial.eval_C _
    intro eq
    have h' := congrArg g eq
    norm_num [map_ofNat,T,S',l,p,hk,ha,hb,hd,he,hw] at h'

private def BasisB (v : Binary × Binary) :=
  H xx yy 1 v.1 ∧ H xx yy 1 v.2 ∧ H v.1 v.2 1 xx ∧ H v.1 v.2 1 yy

private theorem tw_h {x y : Binary} (a b f : B) (v : Binary × Binary)
    (hx' : H x y 1 v.1) (hy' : H x y 1 v.2) :
    H x y 1 (tw (cc a,cc b) (cc f) v).1 ∧ H x y 1 (tw (cc a,cc b) (cc f) v).2 := by
  have h := ((hy'.scale a).minus (hx'.scale b)).scale f
  unfold tw wedge
  constructor
  · convert hx'.plus (h.scale a) using 1
    ring
  · convert hy'.plus (h.scale b) using 1
    ring

private theorem tw_inv {R : Type} [CommRing R] (p v : R × R) (f : R) :
    tw p (-f) (tw p f v) = v := by
  apply Prod.ext <;> simp only [tw,wedge] <;> ring

private theorem BasisB.twist {v : Binary × Binary} (hv : BasisB v) (p : B × B) (f : B) :
    BasisB (tw (mp cc p) (cc f) v) := by
  let w := tw (mp cc p) (cc f) v
  obtain ⟨h1,h2,h3,h4⟩ := hv
  have he := tw_h p.1 p.2 f v h1 h2
  have hf := tw_h (x:=w.1) (y:=w.2) p.1 p.2 (-f) w hx hy
  change H w.1 w.2 1 (tw (mp cc p) (cc (-f)) w).1 ∧
    H w.1 w.2 1 (tw (mp cc p) (cc (-f)) w).2 at hf
  have hw : tw (mp cc p) (cc (-f)) w = v := by rw [map_neg]; exact tw_inv _ _ _
  rw [hw] at hf
  exact ⟨he.1,he.2,h3.swapBase hf.1 hf.2,h4.swapBase hf.1 hf.2⟩

private theorem BasisB.shear {v : Binary × Binary} (hv : BasisB v) (d e : B) (p q : B × B) (f : B) :
    BasisB (sh (cc halfB) (cc d) (cc e) (mp cc p) (mp cc q) (cc f) v) := by
  have h := ((hv.twist (p+q) (halfB*d*f)).twist q ((e-halfB*d)*f)).twist p ((1-halfB*d)*f)
  simpa only [mp_add,map_mul,map_sub,map_one,sh] using h

/- The first change applied sends alpha to alpha + l beta. The other one
   removes the mixed term in the fourth power on the quadric. -/
private def chg {R : Type} [CommRing R] (k a b d e L l : R) (v : R × R) :=
  let w := b*d+a*e
  let c := 1-w
  sh k d e (b,-c) (a,-b) (-L) (sh k d e (c,d) (b,w) (-l) v)

private theorem chg_h (a b d e L l : B) :
    BasisB (chg (cc halfB) (cc a) (cc b) (cc d) (cc e) (cc L) (cc l) (xx,yy)) := by
  have h : BasisB (xx,yy) := ⟨hx,hy,hx,hy⟩
  let w := b*d+a*e
  let c := 1-w
  have h' := (h.shear d e (c,d) (b,w) (-l)).shear d e (b,-c) (a,-b) (-L)
  simpa only [mp,map_neg,c,w,map_add,map_sub,map_one,map_mul,chg] using h'

private theorem mp_chg {R T : Type} [CommRing R] [CommRing T] (g : R →+* T)
    (k a b d e L l : R) (v : R × R) :
    mp g (chg k a b d e L l v) =
      chg (g k) (g a) (g b) (g d) (g e) (g L) (g l) (mp g v) := by
  simp only [chg,mp_sh]
  simp only [mp,map_neg,map_add,map_sub,map_one,map_mul]

private theorem chg_spec {R : Type} [CommRing R] (k s r h L l x y : R) (hk : 2*k=1)
    (hn : s^2+r*h=1) :
    let v := chg k (r^2) (s*r) (s*h) (h^2) L l (x,y)
    s*v.1+r*v.2 = s*x+r*y+l*(h*x-s*y) ∧
    h*v.1-s*v.2+L*(s*v.1+r*v.2) = h*x-s*y := by
  have h0 : s^2+s*h*s*r+h^2*r^2=1 := by linear_combination (1+r*h)*hn
  have h1 : s*r*(s*h)+r^2*h^2=r*h := by linear_combination r*h*hn
  have h2 : 1-r*h=s^2 := by linear_combination -hn
  have j (u : R × R) :
      sh k (s*h) (h^2) (s*r,-s^2) (r^2,-(s*r)) (-L) u = tw (r,-s) (-L) u := by
    convert sh_odd _ _ _ _ _ (r,-s) u (-L) hk h0 using 2 <;> apply Prod.ext <;> simp <;> ring
  have i (u : R × R) :
      sh k (s*h) (h^2) (s^2,s*h) (s*r,r*h) (-l) u = tw (s,h) (-l) u := by
    convert sh_odd _ _ _ _ _ (s,h) u (-l) hk h0 using 2 <;> apply Prod.ext <;> simp <;> ring
  have hj (u : R × R) : s*(tw (r,-s) (-L) u).1+r*(tw (r,-s) (-L) u).2 =
      s*u.1+r*u.2 ∧ h*(tw (r,-s) (-L) u).1-s*(tw (r,-s) (-L) u).2+
      L*(s*u.1+r*u.2) = h*u.1-s*u.2 := by
    simp only [tw,wedge]
    constructor
    · ring
    · linear_combination -L*(r*u.2+s*u.1)*hn
  simp only [chg,h1,h2,i,j,(hj _).1,(hj _).2]
  simp only [tw,wedge]
  constructor
  · linear_combination l*(h*x-s*y)*hn
  · ring

private theorem diagHelp {R : Type} [CommRing R] (s r h D M F x y : R)
    (hn : s^2+r*h=1) (hd : r^2*D+s^2*F-2*(s*r)*M=1) :
    let A := s*x+r*y
    let U := h*x-s*y
    let L := s*r*D+(r*h-s^2)*M-s*h*F
    let p := s^2*D+2*(s*h)*M+h^2*F
    bil2 D (2*M) F x y = U^2+2*L*A*U+p*A^2 := by
  let A := s*x+r*y
  let U := h*x-s*y
  have hx' : s*A+r*U=x := by dsimp [A,U]; linear_combination x*hn
  have hy' : h*A-s*U=y := by dsimp [A,U]; linear_combination y*hn
  dsimp only
  calc
    _ = bil2 D (2*M) F (s*A+r*U) (h*A-s*U) := by rw [hx',hy']
    _ = _ := by
      unfold bil2
      change D*(s*A+r*U)^2+2*M*(s*A+r*U)*(h*A-s*U)+F*(h*A-s*U)^2 =
        U^2+2*(s*r*D+(r*h-s^2)*M-s*h*F)*A*U+(s^2*D+2*(s*h)*M+h^2*F)*A^2
      linear_combination U^2*hd

/- The correction J satisfies D² - E J = (beta + L alpha)⁴ on the quadric. -/
private def corr (a b c d e w L p : B) (x y : Binary) :=
  cc (2*p-2*L^2)*b2 e (-2*d) c x y +
    cc (4*L*p-4*L^3)*b2 d (w-c) (-b) x y + cc (p^2-L^4)*b2 c (2*b) a x y

private theorem corr_h (a b c d e w L p : B) {x y : Binary}
    (i : H xx yy 1 x) (j : H xx yy 1 y) : H xx yy 2 (corr a b c d e w L p x y) :=
  (((b2h _ _ _ i j).scale _).plus ((b2h _ _ _ i j).scale _)).plus ((b2h _ _ _ i j).scale _)

private theorem diagId {R : Type} [CommRing R] (s r h x y p L D M F : R)
    (hn : s^2+r*h=1) (hd : r^2*D+s^2*F-2*(s*r)*M=1)
    (hl : L=s*r*D+(r*h-s^2)*M-s*h*F) (hp : p=s^2*D+2*(s*h)*M+h^2*F) :
    bil2 D (2*M) F x y ^ 2 - bil2 (s^2) (2*(s*r)) (r^2) x y *
    ((2*p-2*L^2)*bil2 (h^2) (-2*(s*h)) (s^2) x y +
     (4*L*p-4*L^3)*bil2 (s*h) (r*h-s^2) (-(s*r)) x y+
     (p^2-L^4)*bil2 (s^2) (2*(s*r)) (r^2) x y) =
    (h*x-s*y+L*(s*x+r*y))^4 := by
  have hh := diagHelp s r h D M F x y hn hd
  dsimp only at hh
  rw [← hl,← hp] at hh
  rw [hh,show bil2 (s^2) (2*(s*r)) (r^2) x y=(s*x+r*y)^2 by unfold bil2; ring,
    show bil2 (h^2) (-2*(s*h)) (s^2) x y=(h*x-s*y)^2 by unfold bil2; ring,
    show bil2 (s*h) (r*h-s^2) (-(s*r)) x y=(s*x+r*y)*(h*x-s*y) by unfold bil2; ring]
  generalize s*x+r*y = A
  generalize h*x-s*y = U
  ring

private def OnQ (a b d e l : B) (Q F : Binary) :=
  ∀ {R : Type} [CommRing R] (f : Binary →+* R) (s r h : R), s^2+r*h=1 →
    Spec3 (f.comp cc) a b d e s r h →
    f Q=(s*f xx+r*f yy+f (cc l)*(h*f xx-s*f yy))^2 ∧ f F=(h*f xx-s*f yy)^4

set_option maxHeartbeats 2000000 in
private theorem diagEval (a b c d e w l m D M F L p n : B)
    (hw : w=b*d+a*e) (hc : c=1-w) (hm : m=c*a-b^2)
    (hd : a*D+c*F-2*b*M=1) (hl : L=b*D+(w-c)*M-d*F) (hp : p=c*D+2*d*M+e*F)
    (hn : n=1-4*m*(D*F-M^2))
    (x y : Binary) (hxy : (x,y) = chg (cc halfB) (cc a) (cc b) (cc d) (cc e)
      (cc L) (cc l) (xx,yy))
    (Q T V : Binary)
    (hq : Q = b2 (c-2*m*D) (2*(b-2*m*M)) (a-2*m*F) x y)
    (hv : b2 D (2*M) F x y ^ 2 = Q*T+cc n*V) :
    OnQ a b d e l Q (V+Q*(T-corr a b c d e w L p x y)) := by
  intro R inst f s r h hnorm hs
  let g := f.comp cc
  have hk : 2*g halfB=1 := by simpa only [map_mul,map_one,map_ofNat] using congrArg g half_ok
  have hh := w_eq g hs hnorm
  have hw' : g w=r*h := hw.symm ▸ hh.1
  have hc' : g c=s^2 := by rw [hc,hw,hh.2]
  obtain ⟨ha,hb,hd',he⟩ := hs
  change g a=_ at ha
  change g b=_ at hb
  change g d=_ at hd'
  change g e=_ at he
  have hm' : g m=0 := by rw [hm,map_sub,map_mul,map_pow,ha,hb,hc']; ring
  have hn' : g n=1 := by simp [hn,map_ofNat,hm']
  have HL := congrArg g hl
  have HP := congrArg g hp
  have HD := congrArg g hd
  simp only [map_add,map_sub,map_mul,map_one,map_ofNat,hw',hc',ha,hb,hd',he] at HL HP HD
  have ht := congrArg (mp f) hxy
  rw [mp_chg] at ht
  change (f x,f y) = chg (g halfB) (g a) (g b) (g d) (g e) (g L) (g l) (f xx,f yy) at ht
  rw [ha,hb,hd',he] at ht
  have hch := chg_spec (g halfB) s r h (g L) (g l) (f xx) (f yy) hk hnorm
  rw [← ht] at hch
  dsimp only at hch
  have hcc (j : B) : f (cc j) = g j := rfl
  have hQ : f Q=bil2 (s^2) (2*(s*r)) (r^2) (f x) (f y) := by
    rw [hq]
    simp only [b2,bil2,map_add,map_sub,map_mul,map_pow,map_ofNat,hcc,ha,hb,hc',hm',
      mul_zero,zero_mul,sub_zero]
  constructor
  · rw [hQ,hcc,← hch.1]
    unfold bil2
    ring
  · have hV := congrArg f hv
    simp only [b2,bil2,map_add,map_mul,map_pow,map_ofNat,hcc,hn',one_mul] at hV
    rw [map_add,map_mul,map_sub,← hch.2]
    calc
      _ = f (b2 D (2*M) F x y)^2-f Q*f (corr a b c d e w L p x y) := by
        simp only [b2,bil2,map_add,map_mul,map_pow,map_ofNat,hcc,hV]
        ring
      _ = _ := by
        have hI := diagId s r h (f x) (f y) (g p) (g L) (g D) (g M) (g F) hnorm HD HL HP
        rw [hQ]
        simp only [corr,b2,bil2,map_add,map_sub,map_neg,map_mul,map_pow,map_ofNat,hcc,
          ha,hb,hd',he,hw',hc']
        exact hI

/- Produce the pair after both changes of variables and the correction by E. -/
set_option maxHeartbeats 1400000 in
private theorem pairBuild :
    ∃ (a b d e l : B) (Q F : Binary), GoodRho a b d e l ∧ H xx yy 2 Q ∧
      H xx yy 4 F ∧ Covers Q F ∧ OnQ a b d e l Q F := by
  obtain ⟨a,b,d,e,l,hρ,h0⟩ := rho_build
  let w := b*d+a*e
  let c := 1-w
  let m := c*a-b^2
  have h1 : c+b*d+a*e=1 := by unfold c w; ring
  obtain ⟨D,M,F,u,v,t,hD,ht⟩ := orth a b c d e m h1 rfl h0
  let n := 1-4*m*(D*F-M^2)
  have hn : (c-2*m*D)*F+(a-2*m*F)*D-2*(b-2*m*M)*M=n := by
    unfold n
    linear_combination hD
  have hm : (c-2*m*D)*(a-2*m*F)-(b-2*m*M)^2= -m*n := by
    have he : c*a-b^2=m := rfl
    unfold n
    linear_combination he-2*m*hD
  have hn0 : n ≠ 0 := by
    let g : B →+* ℂ := MvPolynomial.eval ![0,0,0,0]
    have hh := hρ.1 g 1 0 0 (by norm_num) (by simp [Spec3,g,z0])
    obtain ⟨ha,hb,_,_⟩ := hh
    have hm0 : g m=0 := by simp [m,ha,hb]
    intro hn'
    have hh : g n=1 := by simp [n,hm0]
    rw [hn',map_zero] at hh
    exact zero_ne_one hh
  let L := b*D+(w-c)*M-d*F
  let p := c*D+2*d*M+e*F
  let v' := chg (cc halfB) (cc a) (cc b) (cc d) (cc e) (cc L) (cc l) (xx,yy)
  let x := v'.1
  let y := v'.2
  have hv : BasisB (x,y) := chg_h a b d e L l
  obtain ⟨hx',hy',hi,hj⟩ := hv
  obtain ⟨V,T,hV,hT,hc',he⟩ := qpair _ _ _ _ _ _ _ _ u v t hn hm ht rfl hn0 x y hx' hy' hi hj
  let Q := b2 (c-2*m*D) (2*(b-2*m*M)) (a-2*m*F) x y
  have hq : H xx yy 2 Q := b2h _ _ _ hx' hy'
  have hJ := hT.minus (corr_h a b c d e w L p hx' hy')
  exact ⟨a,b,d,e,l,Q,_,hρ,hq,hV.plus (hq.times hJ),hc'.modify hJ,
    diagEval a b c d e w l m D M F L p n rfl rfl rfl hD rfl rfl rfl x y rfl Q T V rfl he⟩

/- Combine approximate square roots modulo two comaximal factors. -/
private theorem rootMix (q g h A B' a b r p : B)
    (hA : A^2-q=g*a) (hB : B'^2-q=h*b) (he : g*p+h*r=1) :
    (A+g*p*(B'-A))^2-q=g*h*(r*a+p*b-r*p*(A-B')^2) := by
  calc
    _ = h*r*(A^2-q)+g*p*(B'^2-q)-g*p*h*r*(A-B')^2 := by
      linear_combination (q-A^2+g*p*(A-B')^2)*he
    _ = _ := by rw [hA,hB]; ring

/- Third order expansion at q = 1, expressed with the quotient t. -/
private theorem rootAux (e t q : B) (ht : 1-q=e*t) :
    ∃ a b : B, (1+e*a)^2-q=e^4*b := by
  let x := q-1
  let k := halfB
  have hk : 2*k=1 := half_ok
  have hx : e*t= -x := by dsimp only [x]; linear_combination -ht
  let u := 8-2*x+x^2
  let v := 20-4*x+x^2
  refine ⟨-t*k^4*u,t^4*k^8*v,?_⟩
  have h1 : 16*k^4=1 := by linear_combination ((2*k)^3+(2*k)^2+2*k+1)*hk
  have h2 : 1+e*(-t*k^4*u) = k^4*(16+x*u) := by
    linear_combination -h1-k^4*u*hx
  have h3 : q=1+x := by dsimp [x]; ring
  rw [h2,show e^4*(t^4*k^8*v)=(e*t)^4*k^8*v by ring,hx,h3]
  have h4 : (16+x*u)^2 = 256*(1+x)+x^4*v := by dsimp [u,v]; ring
  linear_combination k^8*h4+(1+x)*(16*k^4+1)*h1

private theorem rootB (q v h D : B) (hh : h=(1-v)^2-q*v^2) (hd : D=2-(1-q)*v) :
    1-v*D=h ∧ ((1-v)*D)^2-q=h*(D^2-q*(1+v*D)) := by
  rw [hh,hd]
  constructor <;> ring

private theorem mix_eq (e a p B1 : B) :
    1+e*(a+e^3*p*(B1-(1+e*a)))=1+e*a+e^4*p*(B1-(1+e*a)) := by ring

/- K modifies the octic by a multiple of Q. The two other outputs keep the
   square root congruent to 1 modulo e and give its exact squared error. -/
set_option maxHeartbeats 1000000 in
private theorem rootData (e f q t : B) (ht : 1-q=e*t) :
    ∃ K σ J : B, (1+e*σ)^2-q=(f^2+q*K)*J ∧
      ∀ {R : Type} [CommRing R] (g : B →+* R), g f=g e^2 → g K=0 := by
  let z := (f-e^2)*t^3
  let v := -e*z
  let h := (1-v)^2-q*v^2
  let K := -(f-e^2)*(3-3*q+q^2)*(e^2*(1-v)+f)-e^4*v^2
  have hv : e^2*(1-v)-f = -(f-e^2)*q*(3-3*q+q^2) := by
    have he : e^2*v= -(f-e^2)*(1-q)^3 := by rw [ht]; unfold v z; ring
    linear_combination -he
  have hg : f^2+q*K=e^4*h := by
    unfold K h
    linear_combination -(e^2*(1-v)+f)*hv
  obtain ⟨a,b,ha⟩ := rootAux e t q ht
  let D := 2-(1-q)*v
  obtain ⟨hy,hB⟩ := rootB q v h D rfl rfl
  let y := v*D
  let p := (z*D)^4
  let r := 1+y+y^2+y^3
  have hp : e^4*p+h*r=1 := by
    have he : e^4*p=y^4 := by unfold p y v; ring
    rw [he,← hy]
    unfold r y
    ring
  refine ⟨K,a+e^3*p*((1-v)*D-(1+e*a)),r*b+p*(D^2-q*(1+v*D))-r*p*((1+e*a)-(1-v)*D)^2,?_,?_⟩
  · rw [hg,mix_eq]
    exact rootMix _ _ _ _ _ _ _ _ _ ha hB hp
  · intro R inst g hf
    simp [K,v,z,hf]

private theorem lead_map {R : Type} [CommRing R] (g : B →+* R) :
    (g.comp topC).comp cc = g := by
  apply RingHom.ext
  intro a
  change g (topC (cc a)) = _
  rw [show topC (cc a) = a from MvPolynomial.eval_C _]

private theorem lead_x {R : Type} [CommRing R] (g : B →+* R) : (g.comp topC) xx=1 := by
  simp [topC,xx]
private theorem lead_y {R : Type} [CommRing R] (g : B →+* R) : (g.comp topC) yy=0 := by
  simp [topC,yy]

private theorem lead_div {a b d e l : B} {Q F : Binary}
    (hρ : GoodRho a b d e l) (hQ : OnQ a b d e l Q F) : z0 3 ∣ 1-topC Q := by
  let I := Ideal.span ({z0 3} : Set B)
  let g := Ideal.Quotient.mk I
  have hg : g (z0 3) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  obtain ⟨s,r,h,hn,hs,h1⟩ := hρ.2 g hg
  have h2 := (hQ (g.comp topC) s r h hn (by rw [lead_map]; exact hs)).1
  rw [lead_x,lead_y,show (g.comp topC) (cc l) = g l from DFunLike.congr_fun (lead_map g) l,
      mul_one,mul_zero,add_zero,mul_one,mul_zero,sub_zero,h1,one_pow] at h2
  apply Ideal.mem_span_singleton.mp
  apply (Ideal.Quotient.eq (I:=I)).mp
  exact (map_one g).trans h2.symm

/- Remove the top coefficient by adding a multiple of G, divide by the second
   variable, then split in degrees 13, 11 and 9 to recover the middle septic. -/
private theorem solveNorm {Q F P A : Binary} {J : B}
    (hQ : H xx yy 2 Q) (hF : H xx yy 4 F) (hP : H xx yy 7 P) (hA : H xx yy 6 A)
    (hc : Covers Q F) (ht : topC P ^ 2-topC Q ^ 7 = topC (F^2+Q*A)*J) :
    ∃ R D : Binary, H xx yy 7 R ∧ P^2+R*(yy*Q^3)=Q^7+(F^2+Q*A)*D := by
  let G := F^2+Q*A
  have hG : H xx yy 8 G := (hF.power 2).plus (hQ.times hA)
  let U := Q^7-P^2+G*(cc J*xx^6)
  have hu : H xx yy (13+1) U :=
    ((hQ.power 7).minus (hP.power 2)).plus (hG.times ((hx.power 6).scale J))
  have hz : topC U=0 := by
    have hJ : topC (cc J)=J := MvPolynomial.eval_C _
    have hx' : topC xx=1 := by simp [topC,xx]
    change topC P ^ 2-topC Q ^ 7 = topC G*J at ht
    unfold U
    rw [map_add,map_sub,map_pow,map_pow,map_mul,map_mul,hJ,map_pow,hx']
    linear_combination -ht
  obtain ⟨C,hC,he⟩ := hu.leading
  rw [hz,map_zero,zero_mul,zero_add] at he
  obtain ⟨p,r,hp,_,h1⟩ := hc.square hF hA 4 hC
  obtain ⟨q,s,hq,_,h2⟩ := hc.square hF hA 2 hp
  obtain ⟨v,t,hv,_,h3⟩ := hc.square hF hA 0 hq
  refine ⟨v,cc J*xx^6-yy*(r+Q*s+Q^2*t),hv,?_⟩
  unfold U G at he
  linear_combination -he-yy*h1-yy*Q*h2-yy*Q^2*h3

/- On the specified line the middle coordinate is initially known up to the
   factor h a⁷. It will be cancelled before specializing to a point. -/
private def Strong (d : Forms) : Prop :=
  H xx yy 8 d.G ∧ (∀ i, H xx yy 7 (d.F i)) ∧
  (∀ {R : Type} [CommRing R] (f : Binary →+* R) (s r h : R), s^2+r*h=1 →
    Spec3 (f.comp cc) (z0 0) (z0 1) (z0 2) (z0 3) s r h →
    f d.G=(h*f xx-s*f yy)^8 ∧
    (∀ a : R, f xx=s*a → f yy=h*a → f (d.F 0)=s*a^7 ∧ f (d.F 2)=h*a^7 ∧
      h*a^7*(f (d.F 1)-r*a^7)=0)) ∧
  (∀ (f : Binary →+* ℂ), f d.G=0 → norm3 (f ∘ d.F)=0 → f xx=0 ∧ f yy=0)

private theorem noZeros {Q F P R A D : Binary} (hc : Covers Q F)
    (he : P^2+R*(yy*Q^3)=Q^7+(F^2+Q*A)*D) (f : Binary →+* ℂ)
    (hg : f (F^2+Q*A)=0) (hn : f P^2+f R*f (yy*Q^3)=0) : f xx=0 ∧ f yy=0 := by
  have hh := congrArg f he
  rw [map_add,map_pow,map_mul,hn,map_add,map_pow,map_mul,hg,zero_mul,add_zero] at hh
  have hq : f Q=0 := eq_zero_of_pow_eq_zero hh.symm
  rw [map_add,map_pow,map_mul,hq,zero_mul,add_zero] at hg
  have hf : f F=0 := eq_zero_of_pow_eq_zero hg
  have aux (v : Binary) (hv : H xx yy 1 v) : f v=0 := by
    obtain ⟨r,s,_,_,h⟩ := hc 0 (v^5) (hv.power 5)
    apply eq_zero_of_pow_eq_zero (n:=5)
    rw [← map_pow,h,map_add,map_mul,map_mul,hq,hf,zero_mul,zero_mul,zero_add]
  exact ⟨aux _ hx,aux _ hy⟩

private theorem onLine {R : Type} [CommRing R] (s r h a Q P M T : R)
    (hn : s^2+r*h=1) (hq : Q=(s*(s*a)+r*(h*a)+T*(h*(s*a)-s*(h*a)))^2)
    (hp : P=s*a*Q^3) (he : P^2+M*(h*a*Q^3)=Q^7) :
    P=s*a^7 ∧ h*a*Q^3=h*a^7 ∧ h*a^7*(M-r*a^7)=0 := by
  have ha : Q=a^2 := by
    rw [hq]
    congr 1
    linear_combination a*hn
  rw [ha] at hp he ⊢
  rw [hp] at he ⊢
  refine ⟨by ring,by ring,?_⟩
  linear_combination he-a^14*hn

set_option maxHeartbeats 1800000 in
private theorem strongForms : ∃ d : Forms, Strong d := by
  obtain ⟨a,b,d,e,l,Q,F,hρ,hQ,hF,hc,hq⟩ := pairBuild
  obtain ⟨t,ht⟩ := lead_div hρ hq
  obtain ⟨K,σ,J,hj,hk⟩ := rootData (z0 3) (topC F) (topC Q) t ht
  let A := cc K*xx^6
  let P := xx*Q^3+cc (σ*topC Q^3)*(cc (z0 3)*xx-cc (z0 2)*yy)*xx^6
  have hP : H xx yy 7 P := (hx.times (hQ.power 3)).plus
    ((((hx.scale _).minus (hy.scale _)).scale _).times (hx.power 6))
  have hA : H xx yy 6 A := (hx.power 6).scale _
  have hG := (hF.power 2).plus (hQ.times hA)
  have hJ : topC P ^ 2-topC Q ^ 7 = topC (F^2+Q*A)*(J*topC Q^6) := by
    have hi (p : B) : topC (cc p)=p := MvPolynomial.eval_C _
    have hx' : topC xx=1 := by simp [topC,xx]
    have hy' : topC yy=0 := by simp [topC,yy]
    simp only [A,P,map_add,map_pow,map_mul,map_sub,hi,hx',hy']
    linear_combination (topC Q)^6*hj
  obtain ⟨M,N,hM,hN⟩ := solveNorm hQ hF hP hA hc hJ
  let G := F^2+Q*A
  let data : Forms := ⟨G,![P,M,yy*Q^3]⟩
  refine ⟨data,hG,?_,?_,?_⟩
  · intro i
    fin_cases i
    · exact hP
    · exact hM
    · exact hy.times (hQ.power 3)
  · intro R inst f s r h hn hs
    let g := f.comp cc
    have hs' := hρ.1 g s r h hn hs
    obtain ⟨hQ',hF'⟩ := hq f s r h hn hs'
    have hff : g (topC F) = g (z0 3)^2 := by
      have hf := (hq (g.comp topC) s r h hn (by rw [lead_map]; exact hs')).2
      rw [lead_x,lead_y,mul_one,mul_zero,sub_zero] at hf
      change g (topC F) = h^4 at hf
      rw [hf,show g (z0 3)=h^2 from hs.2.2.2]
      ring
    have ha : f (cc K)=0 := hk g hff
    have hg : f G=(h*f xx-s*f yy)^8 := by
      unfold G A
      rw [map_add,map_pow,map_mul,map_mul,ha,zero_mul,mul_zero,add_zero,hF']
      ring
    refine ⟨hg,?_⟩
    intro t hx' hy'
    have h0 : h*f xx-s*f yy=0 := by rw [hx',hy']; ring
    have h1 : f G=0 := by rw [hg,h0]; norm_num
    have h2 : f P=s*t*f Q^3 := by
      unfold P
      simp only [map_add,map_mul,map_sub,map_pow,hx',hy',show f (cc (z0 3))=h^2 from hs.2.2.2,
        show f (cc (z0 2))=s*h from hs.2.2.1]
      ring
    rw [hx',hy'] at hQ'
    have h3 := congrArg f hN
    change f (P^2+M*(yy*Q^3)) = f (Q^7+G*N) at h3
    simp only [map_add,map_pow,map_mul,hy',h1,zero_mul,add_zero] at h3
    change f P=s*t^7 ∧ f (yy*Q^3)=h*t^7 ∧ h*t^7*(f M-r*t^7)=0
    rw [map_mul,map_pow,hy']
    exact onLine _ _ _ _ _ _ _ _ hn hQ' h2 h3
  · intro f hg hn
    exact noZeros hc hN f hg hn

private theorem eval_cc {R : Type} [CommRing R] [Algebra ℂ R] (z : Fin 4 → R) (w : Fin 2 → R)
    (i : Fin 4) : subBin z w (cc (z0 i)) = z i := by
  simp [subBin,cc,z0,MvPolynomial.eval₂Hom_C]

private theorem eval_x {R : Type} [CommRing R] [Algebra ℂ R] (z : Fin 4 → R) (w : Fin 2 → R) :
    subBin z w xx = w 0 := MvPolynomial.eval₂Hom_X' _ _ _
private theorem eval_y {R : Type} [CommRing R] [Algebra ℂ R] (z : Fin 4 → R) (w : Fin 2 → R) :
    subBin z w yy = w 1 := MvPolynomial.eval₂Hom_X' _ _ _

private def lineE : Binary →+* S :=
  subBin (gamma src) ![src 0*sx 7,src 2*sx 7]

/- Each coordinate variable is prime and fails to divide u by evaluation at zero. -/
private theorem sx_cancel (i : Fin 11) (p : S) (h : u ∣ sx i*p) : u ∣ p := by
  have h0 : ¬sx i ∣ u := by
    rintro ⟨w,hw⟩
    have he := congrArg (MvPolynomial.eval (0 : Fin 11 → ℂ)) hw
    norm_num [u,norm3,src,sx] at he
  exact (MvPolynomial.X_prime.left_dvd_or_dvd_right_of_dvd_mul h).resolve_left h0

/- Cancel h and the seventh power in the universal source, then specialize the
   polynomial identity. This includes the case of a point with h = 0. -/
private theorem line_div (d : Forms) (hd : Strong d) :
    u ∣ lineE (d.F 1)-src 1*sx 7^7 := by
  let I := Ideal.span ({u} : Set S)
  let g := Ideal.Quotient.mk I
  have hu : g u = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hn : g (src 0)^2 + g (src 1)*g (src 2)=1 := by
    unfold u norm3 at hu
    rwa [map_sub,map_add,map_pow,map_mul,map_one,sub_eq_zero] at hu
  have hs : Spec3 ((g.comp lineE).comp cc) (z0 0) (z0 1) (z0 2) (z0 3)
      (g (src 0)) (g (src 1)) (g (src 2)) := by
    simp only [Spec3,RingHom.comp_apply,lineE,eval_cc]
    simp [gamma]
  have h := ((hd.2.2.1 (g.comp lineE) _ _ _ hn hs).2 (g (sx 7))
    (by simp [lineE,eval_x]) (by simp [lineE,eval_y])).2.2
  have h1 : u ∣ src 2*(sx 7^7*(lineE (d.F 1)-src 1*sx 7^7)) := by
    apply Ideal.mem_span_singleton.mp
    apply (Ideal.Quotient.eq_zero_iff_mem (I:=I)).mp
    rw [← mul_assoc]
    simpa only [g,map_mul,map_pow,map_sub,RingHom.comp_apply] using h
  have h2 := sx_cancel 2 _ h1
  have aux (n : ℕ) (a : S) (ha : u ∣ sx 7^n*a) : u ∣ a := by
    induction n with
    | zero => simpa only [pow_zero,one_mul] using ha
    | succ n ih =>
      rw [pow_succ',mul_assoc] at ha
      exact ih (sx_cancel _ _ ha)
  exact aux 7 _ h2

private theorem line_value (d : Forms) (hd : Strong d) {R : Type} [CommRing R]
    (f : Binary →+* R) (s r h a : R) (hn : s^2+r*h=1)
    (hs : Spec3 (f.comp cc) (z0 0) (z0 1) (z0 2) (z0 3) s r h)
    (hx' : f xx=s*a) (hy' : f yy=h*a) : f (d.F 1)=r*a^7 := by
  let z : Fin 11 → R := ![s,r,h,0,0,0,0,a,0,0,0]
  let g : S →+* R := MvPolynomial.eval₂Hom ((f.comp cc).comp MvPolynomial.C) z
  have ge (i : Fin 11) : g (sx i)=z i := MvPolynomial.eval₂Hom_X' _ _ _
  have gs : g (src 0)=s := ge 0
  have gr : g (src 1)=r := ge 1
  have gh : g (src 2)=h := ge 2
  have ga : g (sx 7)=a := ge 7
  have hu : g u=0 := by unfold u norm3; rw [map_sub,map_add,map_pow,map_mul,map_one,gs,gr,gh,hn,sub_self]
  have he : g.comp lineE=f := by
    apply MvPolynomial.ringHom_ext'
    · apply MvPolynomial.ringHom_ext
      · intro k
        change g (lineE (cc (MvPolynomial.C k))) = _
        have h : lineE (cc (MvPolynomial.C k)) = MvPolynomial.C k := by
          simp [lineE,subBin,cc,MvPolynomial.eval₂Hom_C,MvPolynomial.algebraMap_eq]
        rw [h]
        exact MvPolynomial.eval₂Hom_C _ _ _
      · intro i
        change g (lineE (cc (z0 i))) = f (cc (z0 i))
        unfold lineE
        rw [eval_cc]
        obtain ⟨h1,h2,h3,h4⟩ := hs
        fin_cases i
        · change g (src 1^2) = _
          rw [map_pow,gr]
          exact h1.symm
        · change g (src 0 * src 1) = _
          rw [map_mul,gs,gr]
          exact h2.symm
        · change g (src 0 * src 2) = _
          rw [map_mul,gs,gh]
          exact h3.symm
        · change g (src 2^2) = _
          rw [map_pow,gh]
          exact h4.symm
    · intro i
      fin_cases i
      · change g (lineE xx)=f xx
        rw [hx']
        change g (subBin _ _ xx)=_
        rw [eval_x]
        exact (map_mul g _ _).trans (by rw [gs,ga])
      · change g (lineE yy)=f yy
        rw [hy']
        change g (subBin _ _ yy)=_
        rw [eval_y]
        exact (map_mul g _ _).trans (by rw [gh,ga])
  obtain ⟨b,hb⟩ := line_div d hd
  have h' := congrArg g hb
  rw [map_sub,map_mul,map_pow,gr,ga,map_mul,hu,zero_mul,sub_eq_zero] at h'
  rw [← he]
  exact h'

private theorem strong_good (d : Forms) (hd : Strong d) : Good d := by
  refine ⟨hd.1.hom,fun i => (hd.2.1 i).hom,?_,?_⟩
  · intro z w hw hg hn
    obtain ⟨h1,h2⟩ := hd.2.2.2 (subBin z w) hg hn
    rw [eval_x] at h1
    rw [eval_y] at h2
    exact hw (by funext i; fin_cases i; exact h1; exact h2)
  · intro v w hn
    let f := subBin (gamma v) w
    have hs : Spec3 (f.comp cc) (z0 0) (z0 1) (z0 2) (z0 3) (v 0) (v 1) (v 2) := by
      simp only [Spec3,f,RingHom.comp_apply,eval_cc]
      simp [gamma]
    have hp := hd.2.2.1 f _ _ _ hn hs
    refine ⟨?_,?_⟩
    · simpa only [f,eval_x,eval_y,beta] using hp.1
    intro hb
    let a := v 0*w 0+v 1*w 1
    unfold norm3 at hn
    unfold beta at hb
    have h1 : f xx=v 0*a := by
      rw [show f xx=w 0 from eval_x _ _]
      unfold a
      linear_combination -w 0*hn+v 1*hb
    have h2 : f yy=v 2*a := by
      rw [show f yy=w 1 from eval_y _ _]
      unfold a
      linear_combination -w 1*hn-v 0*hb
    obtain ⟨i,j,_⟩ := hp.2 a h1 h2
    have k := line_value d hd f _ _ _ _ hn hs h1 h2
    refine ⟨a^7,?_⟩
    intro t
    rw [mul_comm]
    fin_cases t
    · exact i
    · exact k
    · exact j

/- Matrix identities for the correction in tau. A zero value of u already
   gives the desired projector and the correction fixes it. -/
private abbrev Mat3 (R : Type) := Matrix (Fin 3) (Fin 3) R
private abbrev Vec3 (R : Type) := Fin 3 → R
private def adjP : Mat3 S := correct (correct (correct (proj3 zv)))

section
variable {R T : Type} [CommRing R] [CommRing T]

private theorem map_v (f : R →+* T) (X : Mat3 R) (v : Vec3 R) :
    f ∘ (X.mulVec v)=(f.mapMatrix X).mulVec (f ∘ v) := by
  funext i
  simp [Matrix.mulVec,dotProduct,RingHom.mapMatrix_apply]

private theorem map_vv (f : R →+* T) (v : Vec3 R) :
    f.mapMatrix (vecMulVec v v)=vecMulVec (f ∘ v) (f ∘ v) := by
  apply Matrix.ext
  intro i j
  simp [RingHom.mapMatrix_apply,vecMulVec_apply]

private theorem map_norm (f : R →+* T) (v : Vec3 R) : f (norm3 v) = norm3 (f ∘ v) := by
  simp [norm3]

private theorem gram_v (v : Vec3 R) (h : norm3 v=1) :
    gram (gamma v) = vecMulVec v v := by
  have hw : gamma v 1 * gamma v 2 + gamma v 0 * gamma v 3 = v 1 * v 2 := by
    change v 0*v 1*(v 0*v 2)+v 1^2*v 2^2 = v 1*v 2
    unfold norm3 at h
    linear_combination (v 1*v 2)*h
  have hc : 1-v 1*v 2=v 0^2 := by unfold norm3 at h; linear_combination -h
  apply Matrix.ext
  intro i j
  simp only [gram,hw,hc]
  fin_cases i <;> fin_cases j <;> simp [gamma,vecMulVec_apply] <;> ring

private theorem bil_half : 2*(MvPolynomial.C (σ:=Fin 11) (2⁻¹ : ℂ))=1 := by
  have h : (2:ℂ)*2⁻¹=1 := by norm_num
  simpa only [map_mul,map_ofNat,map_one] using congrArg (MvPolynomial.C (σ:=Fin 11)) h

private theorem bil_bilInv : bil*bilInv=1 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [bil,bilInv,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    linear_combination bil_half

private theorem bil_v (f : S →+* R) (v : Vec3 R) :
    (((vecMulVec v v)*f.mapMatrix bil).mulVec v)=norm3 v • v := by
  let k := MvPolynomial.C (σ:=Fin 11) (2⁻¹ : ℂ)
  have h : 2*f k=1 := by
    simpa only [map_mul,map_ofNat,map_one] using congrArg f bil_half
  rw [← mulVec_mulVec]
  funext i
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,bil,RingHom.mapMatrix_apply,norm3,vecMulVec_apply]
  linear_combination v i * v 1 * v 2 * h

private theorem vv_idem (f : S →+* R) (v : Vec3 R) (hv : norm3 v=1) :
    let P := vecMulVec v v*f.mapMatrix bil
    P*P=P := by
  dsimp only
  rw [← mul_assoc _ (vecMulVec v v),mul_vecMulVec,bil_v,hv,one_smul]

private theorem norm_src (f : S →+* R) (hu : f u=0) : norm3 (f ∘ src)=1 := by
  unfold u at hu
  rwa [map_sub,map_norm,map_one,sub_eq_zero] at hu

private theorem zv_src (f : S →+* R) (hu : f u=0) : f ∘ zv=gamma (f ∘ src) := by
  funext i
  change f (gamma src i+u*![sx 3,sx 4,sx 5,sx 6] i) = _
  rw [map_add,map_mul,hu,zero_mul,add_zero]
  fin_cases i <;> simp [gamma]

private theorem proj_src (f : S →+* R) (hu : f u=0) :
    f.mapMatrix (proj3 zv)=vecMulVec (f ∘ src) (f ∘ src)*f.mapMatrix bil := by
  unfold proj3
  rw [map_mul,← gram_v _ (norm_src f hu),← zv_src f hu]
  congr 1
  apply Matrix.ext
  intro i j
  exact map_gram _ _ _ _

private theorem map_correct (f : S →+* R) (X : Mat3 S)
    (h : f.mapMatrix X*f.mapMatrix X=f.mapMatrix X) :
    f.mapMatrix (correct X)=f.mapMatrix X := by
  unfold correct
  rw [map_sub,map_mul,map_mul,map_pow,map_pow,map_ofNat,map_ofNat,
    pow_succ _ 2,pow_two,h,h]
  noncomm_ring

private theorem adj_src (f : S →+* R) (hu : f u=0) :
    f.mapMatrix adjP=vecMulVec (f ∘ src) (f ∘ src)*f.mapMatrix bil := by
  have h1 := proj_src f hu
  have h := vv_idem f _ (norm_src f hu)
  have h2 := (map_correct f _ (by rw [h1]; exact h)).trans h1
  have h3 := (map_correct f _ (by rw [h2]; exact h)).trans h2
  exact (map_correct f _ (by rw [h3]; exact h)).trans h3

private theorem tau_eq (f : S →+* R) (v : Vec3 R)
    (h : f.mapMatrix adjP=vecMulVec v v*f.mapMatrix bil) :
    f ∘ tau zv=gamma v := by
  have he : f.mapMatrix (adjP*bilInv)=vecMulVec v v := by
    rw [map_mul,h,mul_assoc,← map_mul,bil_bilInv,map_one,mul_one]
  have he' (i j : Fin 3) : f ((adjP*bilInv) i j) = v i*v j :=
    congrArg (fun M : Mat3 R => M i j) he
  funext i
  change f (![ (adjP*bilInv) 1 1, (adjP*bilInv) 0 1,
    (adjP*bilInv) 0 2, (adjP*bilInv) 2 2] i) = _
  fin_cases i <;> simp [gamma,he',pow_two]

private theorem tau_src (f : S →+* R) (hu : f u=0) : f ∘ tau zv=gamma (f ∘ src) :=
  tau_eq f _ (adj_src f hu)

private theorem self_corr (X : Mat3 S) (h : bil*X=X.transpose*bil) :
    bil*correct X=(correct X).transpose*bil := by
  have hp (n : ℕ) : bil*X^n=X.transpose^n*bil := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,pow_succ,← mul_assoc,ih,mul_assoc,h,mul_assoc]
  have e : correct X = X^2+X^2+X^2-(X^3+X^3) := by unfold correct; noncomm_ring
  rw [e]
  simp only [mul_sub,mul_add,hp,transpose_sub,transpose_add,transpose_pow,sub_mul,add_mul]

private theorem self_adj : bil*adjP=adjP.transpose*bil := by
  apply self_corr
  apply self_corr
  apply self_corr
  have hb : bil.transpose=bil := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hg : (gram zv).transpose=gram zv := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [proj3,transpose_mul,hb,hg,mul_assoc]

private theorem self_map (f : S →+* R) :
    f.mapMatrix bil*f.mapMatrix adjP=(f.mapMatrix adjP).transpose*f.mapMatrix bil := by
  rw [← map_mul,self_adj,map_mul]
  rfl
end

private theorem corr_sq (X : Mat3 S) :
    correct X * correct X - correct X =
    (X*X-X)*(X*X-X)*(4*X^2-4*X-3) := by
  unfold correct
  noncomm_ring

private theorem double_step {X : Mat3 S} {a : S} (h : ∃ D, X*X-X=a • D) :
    ∃ D, correct X*correct X-correct X=(a*a) • D := by
  obtain ⟨D,hD⟩ := h
  refine ⟨D*D*(4*X^2-4*X-3),?_⟩
  rw [corr_sq,hD,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,smul_smul]

section
variable {R T : Type} [CommRing R] [CommRing T]

private theorem factorM (g : R →+* T) (a : R) (hg : ∀ x, g x=0 → a ∣ x)
    (X : Mat3 R) (h : g.mapMatrix X=0) : ∃ D : Mat3 R, X=a • D := by
  have he (i j : Fin 3) : a ∣ X i j := hg _ (congrArg (fun M : Mat3 T => M i j) h)
  choose d hd using he
  exact ⟨Matrix.of d,Matrix.ext hd⟩

private theorem idem_zero (g : R →+* T) (a : R) (hg : ∀ x, g x=0 → a ∣ x)
    (ha : a^8=0) (X : Mat3 R) (h : g.mapMatrix X=0) (hx : X*X=X) : X=0 := by
  obtain ⟨D,hD⟩ := factorM g a hg X h
  have step (b : R) (hb : ∃ D : Mat3 R, X=b • D) : ∃ D : Mat3 R, X=(b*b) • D := by
    obtain ⟨D,hD⟩ := hb
    exact ⟨D*D,by rw [← hx,hD,Matrix.smul_mul,Matrix.mul_smul,smul_smul]⟩
  obtain ⟨M,hM⟩ := step _ (step _ (step a ⟨D,hD⟩))
  rw [show a*a*(a*a)*(a*a*(a*a))=a^8 by ring,ha,zero_smul] at hM
  exact hM

private theorem norm_scale (v : Vec3 R) (a : R) : norm3 (a • v)=a^2*norm3 v := by
  simp only [norm3,Pi.smul_apply,smul_eq_mul]
  ring

/- One inverse square root iteration preserves the image of X and squares
   the order of the norm error. -/
private theorem norm_step (g : R →+* T) (k : R) (hk : 2*k=1)
    (X : Mat3 R) (v : Vec3 T) (hn : norm3 v=1) (a : R)
    (hh : ∃ w : Vec3 R, X.mulVec w=w ∧ g ∘ w=v ∧ a ∣ norm3 w-1) :
    ∃ w : Vec3 R, X.mulVec w=w ∧ g ∘ w=v ∧ a*a ∣ norm3 w-1 := by
  obtain ⟨w,hx,hw,r,hr⟩ := hh
  refine ⟨(1-k*(norm3 w-1)) • w,by rw [mulVec_smul,hx],?_,?_⟩
  · funext i
    change g ((1-k*(norm3 w-1))*w i) = _
    rw [map_mul,map_sub,map_one,map_mul,map_sub,map_norm,map_one,hw,hn,sub_self,mul_zero,
      sub_zero,one_mul]
    exact congrFun hw i
  · rw [norm_scale]
    refine ⟨r^2*(k^2*norm3 w-2*k),?_⟩
    calc
      _ = (norm3 w-1)^2*(k^2*norm3 w-2*k) := by
        linear_combination -(norm3 w-1)*hk
      _ = _ := by rw [hr]; ring

private theorem adj_idem (f : S →+* R) (hf : f u^8=0) :
    f.mapMatrix adjP*f.mapMatrix adjP=f.mapMatrix adjP := by
  let I := Ideal.span ({u} : Set S)
  let g := Ideal.Quotient.mk I
  have hg : g u=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  let X := proj3 zv
  have he : g.mapMatrix (X*X-X)=0 := by
    rw [map_sub,map_mul,proj_src g hg,vv_idem g _ (norm_src g hg),sub_self]
  have hd := factorM g u (fun _ h => Ideal.mem_span_singleton.mp
    (Ideal.Quotient.eq_zero_iff_mem.mp h)) (X*X-X) he
  obtain ⟨D,hD⟩ := double_step (double_step (double_step hd))
  change adjP*adjP-adjP=_ at hD
  rw [show u*u*(u*u)*(u*u*(u*u))=u^8 by ring] at hD
  rw [← map_mul,← sub_eq_zero,← map_sub,hD]
  apply Matrix.ext
  intro i j
  change f (u^8*D i j)=0
  rw [map_mul,map_pow,hf,zero_mul]

/- Normalize the projection of the original vector. Self-adjointness gives
   absorption on both sides. The difference of the two projectors is then
   idempotent and divisible by a nilpotent, hence zero. -/
private theorem rankLift (f : S →+* R) (g : R →+* T)
    (hf : f u^8=0) (hu : g (f u)=0) (hg : ∀ x, g x=0 → f u ∣ x) :
    ∃ b : Vec3 R, norm3 b=1 ∧ g ∘ b=(g.comp f) ∘ src ∧ f ∘ tau zv=gamma b := by
  let X := f.mapMatrix adjP
  let t := f ∘ src
  let v := (g.comp f) ∘ src
  have xx' : X*X=X := adj_idem f hf
  have hv : norm3 v=1 := norm_src (g.comp f) hu
  have hx' : g.mapMatrix X=vecMulVec v v*(g.comp f).mapMatrix bil := adj_src (g.comp f) hu
  have hw : g ∘ X.mulVec t=v := by
    rw [map_v,hx']
    change (vecMulVec v v*(g.comp f).mapMatrix bil).mulVec v = v
    rw [bil_v,hv,one_smul]
  have hi : ∃ w, X.mulVec w=w ∧ g ∘ w=v ∧ f u ∣ norm3 w-1 :=
    ⟨X.mulVec t,by rw [mulVec_mulVec,xx'],hw,hg _ (by rw [map_sub,map_norm,hw,hv,map_one,sub_self])⟩
  let k := f (MvPolynomial.C (2⁻¹:ℂ))
  have hk : 2*k=1 := by simpa only [map_mul,map_ofNat,map_one] using congrArg f bil_half
  have step := norm_step g k hk X v hv
  obtain ⟨b,hb,gb,hn⟩ := step _ (step _ (step _ hi))
  rw [show f u*f u*(f u*f u)*(f u*f u*(f u*f u))=f u^8 by ring,hf,zero_dvd_iff,sub_eq_zero] at hn
  refine ⟨b,hn,gb,tau_eq _ _ ?_⟩
  let P := vecMulVec b b*f.mapMatrix bil
  have hp : P*P=P := vv_idem _ _ hn
  have hp1 : X*P=P := by unfold P; rw [← mul_assoc,mul_vecMulVec,hb]
  have hp2 : P*X=P := by
    have hs : f.mapMatrix bil*X=X.transpose*f.mapMatrix bil := self_map f
    unfold P
    rw [mul_assoc,hs,← mul_assoc,vecMulVec_mul,vecMul_transpose,hb]
  have hg' : g.mapMatrix (X-P)=0 := by
    unfold P
    rw [map_sub,hx',map_mul,map_vv,gb]
    exact sub_self _
  apply sub_eq_zero.mp
  apply idem_zero g (f u) hg hf _ hg'
  change (X-P)*(X-P)=X-P
  rw [sub_mul,mul_sub,mul_sub,xx',hp1,hp2,hp,sub_self,sub_zero]
end

section
variable {R : Type} [CommRing R]
private theorem src_spec (f : S →+* R) (v : Vec3 R) (he : f ∘ tau zv=gamma v) :
    Spec3 ((f.comp subSrc).comp cc) (z0 0) (z0 1) (z0 2) (z0 3) (v 0) (v 1) (v 2) := by
  have h (i : Fin 4) : f (tau zv i)=gamma v i := congrFun he i
  simp only [Spec3,RingHom.comp_apply,subSrc,eval_cc,h]
  simp [gamma]

private theorem src_w (f : S →+* R) (hu : f u=0) :
    (f.comp subSrc) xx=f (src 0)*f (sx 7) ∧ (f.comp subSrc) yy=f (src 2)*f (sx 7) := by
  simp only [RingHom.comp_apply,subSrc,eval_x,eval_y]
  simp [wv,src,hu]

private theorem div_ell_map (d : Forms) (hd : Strong d) (f : S →+* R) (hu : f u=0) :
    f ∘ (1-proj3 zv).mulVec (ell d) = 0 := by
  let v := f ∘ src
  let g := f.comp subSrc
  let t := f (sx 7)
  have hv : norm3 v=1 := norm_src f hu
  have hs := src_spec f _ (tau_src f hu)
  have hh := src_w f hu
  have h1 := (hd.2.2.1 g _ _ _ hv hs).2 t hh.1 hh.2
  have h2 := line_value d hd g _ _ _ t hv hs hh.1 hh.2
  have hc : g ∘ d.F=t^7 • v := by
    funext i
    change g (d.F i)=t^7*v i
    rw [mul_comm]
    fin_cases i
    · exact h1.1
    · exact h2
    · exact h1.2.1
  have he : f ∘ ell d=(1-t^7) • v := by
    rw [sub_smul,one_smul,← hc]
    funext i
    exact map_sub f _ _
  rw [map_v,map_sub,map_one,proj_src f hu,he,Matrix.mulVec_smul,sub_mulVec,
    one_mulVec,bil_v,hv,one_smul,sub_self,smul_zero]

private theorem div_G_map (d : Forms) (hd : Strong d) {T : Type} [CommRing T]
    (f : S →+* R) (g : R →+* T) (hf : f u^8=0) (hu : g (f u)=0)
    (hg : ∀ x, g x=0 → f u ∣ x) : f (subSrc d.G)=0 := by
  obtain ⟨v,hv,h1,h2⟩ := rankLift f g hf hu hg
  have he := (hd.2.2.1 (f.comp subSrc) _ _ _ hv (src_spec f v h2)).1
  change (f.comp subSrc) d.G=0
  rw [he]
  have hw := src_w (g.comp f) hu
  have hz : g (v 2*(f.comp subSrc) xx-v 0*(f.comp subSrc) yy)=0 := by
    rw [map_sub,map_mul,map_mul,show g (v 2)=_ from congrFun h1 2,show g (v 0)=_ from congrFun h1 0]
    change (g.comp f) (src 2)*((g.comp f).comp subSrc) xx -
      (g.comp f) (src 0)*((g.comp f).comp subSrc) yy=0
    rw [hw.1,hw.2]
    ring
  obtain ⟨p,hp⟩ := hg _ hz
  rw [hp,mul_pow,hf,zero_mul]
end

/- The quotient maps here are S to S modulo u⁸ and then to S modulo u.
   The identities give witnesses for the very quotients used in the skeleton. -/
private theorem strong_exact (d : Forms) (hd : Strong d) : ExactDiv d := by
  let I := Ideal.span ({u} : Set S)
  let J := Ideal.span ({u^8} : Set S)
  let f := Ideal.Quotient.mk J
  let p := Ideal.Quotient.mk I
  have hu : p u=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hf : f u^8=0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have h : J ≤ I := Ideal.span_singleton_le_span_singleton.mpr (dvd_pow_self _ (by decide))
  let g := Ideal.Quotient.factor h
  have hg (x) (hx : g x=0) : f u ∣ x := by
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective x
    have hb : u ∣ b := Ideal.mem_span_singleton.mp
      ((Ideal.Quotient.eq_zero_iff_mem (I:=I)).mp hx)
    exact map_dvd f hb
  refine ⟨quotient_ok ?_,?_,minor_exact⟩
  · apply Ideal.mem_span_singleton.mp
    apply (Ideal.Quotient.eq_zero_iff_mem (I:=J)).mp
    exact div_G_map d hd f g hf hu hg
  · intro i
    apply quotient_ok
    apply Ideal.mem_span_singleton.mp
    apply (Ideal.Quotient.eq_zero_iff_mem (I:=I)).mp
    exact congrFun (div_ell_map d hd p hu) i

end MkF

theorem makeForms : ∃ d : Forms, Good d ∧ ExactDiv d := by
  obtain ⟨d,hd⟩ := MkF.strongForms
  exact ⟨d,MkF.strong_good d hd,MkF.strong_exact d hd⟩

section

variable {R T : Type} [CommRing R] [CommRing T] [Algebra ℂ R] [Algebra ℂ T]

private def fpBeta (v : Fin 3 → R) (w : Fin 2 → R) : R := v 2 * w 0 - v 0 * w 1

private theorem fpBinMap (f : R →ₐ[ℂ] T) (z : Fin 4 → R) (w : Fin 2 → R) (p : Binary) :
    f (subBin z w p) = subBin (f ∘ z) (f ∘ w) p := by
  have ha : f.comp (MvPolynomial.aeval z) = MvPolynomial.aeval (f ∘ z) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp
  have hb : f.toRingHom.comp (subBin z w) = subBin (f ∘ z) (f ∘ w) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, subBin, MvPolynomial.eval₂Hom_C]
      exact DFunLike.congr_fun ha a
    · intro i
      simp [subBin, MvPolynomial.eval₂Hom_X']
  exact DFunLike.congr_fun hb p

private theorem fpScale (z : Fin 4 → R) (w : Fin 2 → R) (c : R) {p : Binary} {n : ℕ}
    (h : p.IsHomogeneous n) :
    subBin z (fun i => c * w i) p = c ^ n * subBin z w p := by
  change MvPolynomial.eval₂ _ _ _ = _ * MvPolynomial.eval₂ _ _ _
  rw [MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hd : ∑ i ∈ m.support, m i = n := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using h (MvPolynomial.mem_support_iff.mp hm)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd]
  ring

private theorem fpNormMap (f : R →ₐ[ℂ] T) (v : Fin 3 → R) :
    f (norm3 v) = norm3 (f ∘ v) := by simp [norm3]

private theorem fpGammaMap (f : R →ₐ[ℂ] T) (v : Fin 3 → R) :
    f ∘ gamma v = gamma (f ∘ v) := by
  funext i
  fin_cases i <;> simp [gamma]

private theorem fpBetaMap (f : R →ₐ[ℂ] T) (v : Fin 3 → R) (w : Fin 2 → R) :
    f (fpBeta v w) = fpBeta (f ∘ v) (f ∘ w) := by simp [fpBeta]

variable [IsDomain R]

/- Complex point tests for polynomial identities with side conditions. -/
private theorem fpTransfer {ι : Type} [Finite ι] (f : MvPolynomial ι ℂ →ₐ[ℂ] R)
    (p q : MvPolynomial ι ℂ)
    (h : ∀ g : MvPolynomial ι ℂ →ₐ[ℂ] ℂ, (∀ a b, f a = f b → g a = g b) → g p = g q) :
    f p = f q := by
  have hs : p - q ∈ (RingHom.ker f).radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ),
        MvPolynomial.mem_vanishingIdeal_iff]
    intro x hx
    rw [map_sub, sub_eq_zero]
    apply h
    intro a b hab
    rw [← sub_eq_zero, ← map_sub]
    exact MvPolynomial.mem_zeroLocus_iff.mp hx _ (RingHom.mem_ker.mpr (by rw [map_sub, hab, sub_self]))
  obtain ⟨n, hn⟩ := hs
  have he := RingHom.mem_ker.mp hn
  rw [map_pow, map_sub] at he
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero he)

private theorem fpNoZero {d : Forms} (h : Good d)
    (z : Fin 4 → R) (w : Fin 2 → R) (hg : subBin z w d.G = 0)
    (hf : norm3 (fun i => subBin z w (d.F i)) = 0) : w = 0 := by
  let f : MvPolynomial (Fin 4 ⊕ Fin 2) ℂ →ₐ[ℂ] R := MvPolynomial.aeval (Sum.elim z w)
  let Z : Fin 4 → MvPolynomial (Fin 4 ⊕ Fin 2) ℂ := fun i => MvPolynomial.X (.inl i)
  let W : Fin 2 → MvPolynomial (Fin 4 ⊕ Fin 2) ℂ := fun i => MvPolynomial.X (.inr i)
  have hz : f ∘ Z = z := by funext i; simp [f, Z]
  have hw : f ∘ W = w := by funext i; simp [f, W]
  have hn : f (norm3 (fun i => subBin Z W (d.F i))) = f 0 := by
    rw [fpNormMap]
    simpa only [Function.comp_def, fpBinMap, hz, hw, map_zero] using
      (show norm3 (fun i => subBin (f ∘ Z) (f ∘ W) (d.F i)) = 0 by rw [hz, hw, hf])
  funext j
  change w j = 0
  rw [← hw, Function.comp_apply, ← map_zero f]
  apply fpTransfer
  intro g he
  have h1 := he (subBin Z W d.G) 0 (by rw [fpBinMap, hz, hw, hg, map_zero])
  rw [fpBinMap, map_zero] at h1
  have h2 := he _ _ hn
  rw [fpNormMap, map_zero] at h2
  have hn' : norm3 (fun i => subBin (g ∘ Z) (g ∘ W) (d.F i)) = 0 := by
    simpa only [Function.comp_def, fpBinMap] using h2
  rw [map_zero]
  by_contra hb
  exact h.2.2.1 _ _ (fun e => hb (congrFun e j)) h1 hn'

private theorem fpOnLine {d : Forms} (h : Good d)
    (v : Fin 3 → R) (w : Fin 2 → R) (hv : norm3 v = 1) :
    subBin (gamma v) w d.G = fpBeta v w ^ 8 ∧
    (fpBeta v w = 0 → ∃ a, ∀ i, subBin (gamma v) w (d.F i) = a * v i) := by
  let f : MvPolynomial (Fin 3 ⊕ Fin 2) ℂ →ₐ[ℂ] R := MvPolynomial.aeval (Sum.elim v w)
  let V : Fin 3 → MvPolynomial (Fin 3 ⊕ Fin 2) ℂ := fun i => MvPolynomial.X (.inl i)
  let W : Fin 2 → MvPolynomial (Fin 3 ⊕ Fin 2) ℂ := fun i => MvPolynomial.X (.inr i)
  have hV : f ∘ V = v := by funext i; simp [f, V]
  have hw : f ∘ W = w := by funext i; simp [f, W]
  have hn : f (norm3 V) = f 1 := by rw [fpNormMap, hV, hv, map_one]
  constructor
  · suffices f (subBin (gamma V) W d.G) = f (fpBeta V W ^ 8) by
      rwa [fpBinMap, fpGammaMap, map_pow, fpBetaMap, hV, hw] at this
    apply fpTransfer
    intro g he
    have hg := he _ _ hn
    rw [fpNormMap, map_one] at hg
    rw [fpBinMap, fpGammaMap, map_pow, fpBetaMap]
    exact (h.2.2.2 _ _ hg).1
  · intro hb
    let F := fun i => subBin (gamma V) W (d.F i)
    let a := V 0 * F 0 + V 1 * F 2
    refine ⟨f a, fun i => ?_⟩
    suffices f (subBin (gamma V) W (d.F i)) = f (a * V i) by
      rw [fpBinMap, fpGammaMap, hV, hw, map_mul] at this
      exact this.trans (congrArg (f a * ·) (congrFun hV i))
    apply fpTransfer
    intro g he
    have hg := he _ _ hn
    have hbg := he (fpBeta V W) 0 (by rw [fpBetaMap, hV, hw, hb, map_zero])
    rw [fpNormMap, map_one] at hg
    rw [fpBetaMap, map_zero] at hbg
    obtain ⟨b, hbb⟩ := (h.2.2.2 _ _ hg).2 hbg
    have ha : g a = b := by
      simp only [a, F, map_add, map_mul, fpBinMap, fpGammaMap, hbb]
      simp only [norm3, Function.comp_apply] at hg ⊢
      linear_combination b * hg
    rw [fpBinMap, fpGammaMap, map_mul, ha]
    exact hbb i

end

section
variable {R K : Type} [CommRing R] [Algebra ℂ R] [Field K] [Algebra ℂ K]

omit [Algebra ℂ R] in
private theorem fpNormScale (t : Fin 3 → R) (c : R) :
    norm3 (fun i => c * t i) = c ^ 2 * norm3 t := by unfold norm3; ring

/- A putative pole, scaled by its inverse, gives a forbidden residue point. -/
private theorem fpNoPole [IsLocalRing R] {d : Forms} (h : Good d)
    (f : R →ₐ[ℂ] K) (hf : Function.Injective f)
    (Z : Fin 4 → R) (L : Fin 3 → R) (U j : R) (w : Fin 2 → K)
    (hg : subBin (f ∘ Z) w d.G = f U ^ 8 * f j)
    (hn : norm3 (fun i => f (L i) + subBin (f ∘ Z) w (d.F i)) = 1 + f U)
    (c : R) (hc : ¬ IsUnit c) (W : Fin 2 → R)
    (he : f ∘ W = fun i => f c * w i) (k : Fin 2) (hk : W k = 1) : False := by
  let Y := fun i => c ^ 7 * L i + subBin Z W (d.F i)
  have h1 : subBin Z W d.G = c ^ 8 * (U ^ 8 * j) := by
    apply hf
    rw [fpBinMap, he, fpScale _ _ _ h.1, hg, map_mul, map_pow, map_mul, map_pow]
  have h2 : norm3 Y = (c ^ 7) ^ 2 * (1 + U) := by
    apply hf
    have hy : f ∘ Y = fun i => f c ^ 7 * (f (L i) + subBin (f ∘ Z) w (d.F i)) := by
      funext i
      simp only [Function.comp_apply, Y, map_add, map_mul, map_pow, fpBinMap, he,
        fpScale _ _ _ (h.2.1 i), mul_add]
    rw [fpNormMap, hy, fpNormScale, hn, map_mul, map_pow, map_pow, map_add, map_one]
  let g := Ideal.Quotient.mkₐ ℂ (IsLocalRing.maximalIdeal R)
  have h0 : g c = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact hc
  have h3 := congrArg g h1
  have h4 := congrArg g h2
  rw [fpBinMap, map_mul, map_pow, h0, zero_pow (by decide : 8 ≠ 0), zero_mul] at h3
  have hy : g ∘ Y = fun i => subBin (g ∘ Z) (g ∘ W) (d.F i) := by
    funext i
    simp only [Function.comp_apply, Y, map_add, map_mul, map_pow, fpBinMap, h0,
      zero_pow (by decide : 7 ≠ 0), zero_mul, zero_add]
  rw [fpNormMap, hy, map_mul, map_pow, map_pow, h0, zero_pow (by decide : 7 ≠ 0),
    zero_pow (by decide : 2 ≠ 0), zero_mul] at h4
  have hb := congrFun (fpNoZero h _ _ h3 h4) k
  change g (W k) = 0 at hb
  rw [hk, map_one] at hb
  exact one_ne_zero hb

private theorem fpBound (V : ValuationSubring K) [Algebra ℂ V]
    {d : Forms} (h : Good d) (f : V →ₐ[ℂ] K) (hf : ∀ a, f a = ↑a)
    (Z : Fin 4 → V) (L : Fin 3 → V) (U j : V) (w : Fin 2 → K)
    (hg : subBin (f ∘ Z) w d.G = f U ^ 8 * f j)
    (hn : norm3 (fun i => f (L i) + subBin (f ∘ Z) w (d.F i)) = 1 + f U) :
    ∃ W : Fin 2 → V, f ∘ W = w := by
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ (fun i => V.valuation (w i))
    Finset.univ_nonempty
  have hm (i) := hk i (Finset.mem_univ i)
  by_cases ha : w k ∈ V
  · have hw (i) := V.mem_of_valuation_le_one (w i)
      ((hm i).trans ((V.valuation_le_one_iff _).mpr ha))
    exact ⟨fun i => ⟨w i, hw i⟩, funext (fun i => hf _)⟩
  have hnz : w k ≠ 0 := fun e => ha (e.symm ▸ V.zero_mem)
  let c : V := ⟨(w k)⁻¹, (V.mem_or_inv_mem _).resolve_left ha⟩
  have hc : ¬ IsUnit c := by
    rintro ⟨b, hb⟩
    have he : f (↑(b⁻¹) : V) * (w k)⁻¹ = 1 := by
      change _ * (c : K) = _
      rw [← hf, ← hb, ← map_mul, Units.inv_mul, map_one]
    have hh : f (↑(b⁻¹) : V) = w k := (mul_inv_eq_one₀ hnz).mp he
    apply ha
    rw [← hh, hf]
    exact Subtype.property _
  have hi : Function.Injective f := by
    intro a b e
    apply Subtype.ext
    rwa [← hf, ← hf]
  choose W hW using fun i => (V.valuation_le_iff _ _).mp (hm i)
  have he : f ∘ W = fun i => f c * w i := by
    funext i
    rw [Function.comp_apply, hf, hf]
    change _ = (w k)⁻¹ * w i
    rw [← hW i, ← mul_assoc, mul_comm _ (W i : K), mul_assoc, inv_mul_cancel₀ hnz, mul_one]
  have he1 : W k = 1 := by
    apply hi
    change (f ∘ W) k = _
    rw [he, hf, map_one]
    exact inv_mul_cancel₀ hnz
  exact (fpNoPole h f hi Z L U j w hg hn c hc W he k he1).elim

end

/- The corrected Gram matrix over a general complex algebra. -/
private abbrev fpM (R : Type) := Matrix (Fin 3) (Fin 3) R

private def fpHalf (R : Type) [CommRing R] [Algebra ℂ R] : R :=
  algebraMap ℂ R (2⁻¹ : ℂ)

private def fpJ (R : Type) [CommRing R] [Algebra ℂ R] : fpM R :=
  !![1, 0, 0; 0, 0, fpHalf R; 0, fpHalf R, 0]

private def fpI (R : Type) [CommRing R] : fpM R := !![1,0,0; 0,0,2; 0,2,0]

section
variable {R T : Type} [CommRing R] [CommRing T]

private def fpC (x : fpM R) := 3 * x ^ 2 - 2 * x ^ 3

private def fpPick (D : fpM R) : Fin 4 → R := ![D 1 1, D 0 1, D 0 2, D 2 2]

private theorem fpPickOuter (v : Fin 3 → R) :
    fpPick (vecMulVec v v) = gamma v := by
  funext i
  fin_cases i <;> simp [fpPick, gamma, vecMulVec, pow_two]

private theorem fpPickGram (z : Fin 4 → R) : fpPick (gram z) = z := by
  funext i
  fin_cases i <;> rfl

private theorem fpSymm (z : Fin 4 → R) : (gram z)ᵀ = gram z := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem fpTrace (z : Fin 4 → R) : gram z 0 0 + gram z 1 2 = 1 := by
  simp [gram]

private theorem fpRank (z : Fin 4 → R) (hm : ∀ i j k l, minorAt z i j k l = 0)
    (i j k l : Fin 3) : gram z i k * gram z j l = gram z i l * gram z j k :=
  sub_eq_zero.mp (hm i j k l)

private theorem fpColNorm (z : Fin 4 → R) (hm : ∀ i j k l, minorAt z i j k l = 0)
    (k : Fin 3) : norm3 ((gram z).col k) = gram z k k := by
  have hs (i j) : gram z i j = gram z j i := congrFun (congrFun (fpSymm z) j) i
  simp only [norm3, col_apply, pow_two]
  calc
    _ = (gram z 0 0 + gram z 1 2) * gram z k k := by
      rw [add_mul, fpRank z hm 0 k 0 k, fpRank z hm 1 k 2 k, hs k 0, hs k 2]
    _ = _ := by rw [fpTrace, one_mul]

private theorem fpRankCol (z : Fin 4 → R) (hm : ∀ i j k l, minorAt z i j k l = 0)
    (k : Fin 3) (c : R) (hc : norm3 (c • (gram z).col k) = 1) :
    gram z = vecMulVec (c • (gram z).col k) (c • (gram z).col k) := by
  change norm3 (fun i => c * (gram z).col k i) = 1 at hc
  rw [fpNormScale, fpColNorm z hm] at hc
  ext i j
  change gram z i j = c * gram z i k * (c * gram z j k)
  have hs : gram z j k = gram z k j := congrFun (congrFun (fpSymm z) k) j
  calc
    _ = (c ^ 2 * gram z k k) * gram z i j := by rw [hc, one_mul]
    _ = _ := by rw [hs, mul_assoc, fpRank z hm k i k j]; ring

private theorem fpCfix (x : fpM R) (hx : x * x = x) : fpC x = x := by
  unfold fpC
  rw [pow_succ _ 2, pow_two, hx, hx]
  noncomm_ring

private theorem fpCself (x A : fpM R) (h : x * A = A * xᵀ) :
    fpC x * A = A * (fpC x)ᵀ := by
  have hp (n : ℕ) : x ^ n * A = A * (x ^ n)ᵀ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih, Matrix.mul_assoc,
        ← Matrix.transpose_mul, ← pow_succ', pow_succ]
  unfold fpC
  rw [sub_mul, Matrix.mul_assoc, hp 2, Matrix.mul_assoc (2 : fpM R), hp 3,
    transpose_sub, transpose_mul, transpose_mul]
  simp only [transpose_ofNat]
  noncomm_ring

variable [Algebra ℂ R] [Algebra ℂ T]

private def fpP (z : Fin 4 → R) := gram z * fpJ R
private def fpH (z : Fin 4 → R) := fpC (fpC (fpC (fpP z)))
private def fpY (z : Fin 4 → R) := fpH z * fpI R
private def fpTau (z : Fin 4 → R) := fpPick (fpY z)

private theorem fpTwo (R : Type) [CommRing R] [Algebra ℂ R] : 2 * fpHalf R = 1 := by
  have h := congrArg (algebraMap ℂ R) (show 2 * (2⁻¹ : ℂ) = 1 by norm_num)
  rw [map_mul, map_ofNat, map_one] at h
  exact h

private theorem fpJI (R : Type) [CommRing R] [Algebra ℂ R] : fpJ R * fpI R = 1 := by
  have hh : fpHalf R * 2 = 1 := by rw [mul_comm, fpTwo]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fpJ, fpI, Matrix.mul_apply, Fin.sum_univ_succ, hh]

private theorem fpJSym (R : Type) [CommRing R] [Algebra ℂ R] : (fpJ R)ᵀ = fpJ R := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem fpIJ (R : Type) [CommRing R] [Algebra ℂ R] : fpI R * fpJ R = 1 := by
  have hs : (fpI R)ᵀ = fpI R := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  simpa only [transpose_mul, hs, fpJSym, transpose_one] using congrArg Matrix.transpose (fpJI R)

private theorem fpYSym (z : Fin 4 → R) : (fpY z)ᵀ = fpY z := by
  have hs : (fpI R)ᵀ = fpI R := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hp : fpP z * fpI R = fpI R * (fpP z)ᵀ := by
    rw [fpP, transpose_mul, fpSymm, fpJSym, Matrix.mul_assoc, fpJI, ← Matrix.mul_assoc,
      fpIJ, Matrix.one_mul, Matrix.mul_one]
  rw [fpY, transpose_mul, hs]
  exact (fpCself _ _ (fpCself _ _ (fpCself _ _ hp))).symm

private theorem fpYJ (z : Fin 4 → R) : fpY z * fpJ R = fpH z := by
  rw [fpY, Matrix.mul_assoc, fpIJ, Matrix.mul_one]

private theorem fpGramId (z : Fin 4 → R) (hm : ∀ i j k l, minorAt z i j k l = 0) :
    gram z * fpJ R * gram z = gram z := by
  ext i j
  simp [Matrix.mul_apply, fpJ, Fin.sum_univ_succ]
  calc
    _ = gram z i j * (gram z 0 0 + (2 * fpHalf R) * gram z 1 2) := by
      have hs : gram z 2 1 = gram z 1 2 := congrFun (congrFun (fpSymm z) 1) 2
      linear_combination fpRank z hm i 0 0 j +
        fpHalf R * fpRank z hm i 2 1 j + fpHalf R * fpRank z hm i 1 2 j +
        (gram z i j * fpHalf R) * hs
    _ = _ := by rw [fpTwo, one_mul, fpTrace, mul_one]

private theorem fpPid (z : Fin 4 → R) (hm : ∀ i j k l, minorAt z i j k l = 0) :
    fpP z * fpP z = fpP z := by
  rw [fpP, ← Matrix.mul_assoc, fpGramId z hm]

private theorem fpYgram (z : Fin 4 → R) (hm : ∀ i j k l, minorAt z i j k l = 0) :
    fpY z = gram z := by
  rw [fpY, fpH, fpCfix _ (fpPid z hm), fpCfix _ (fpPid z hm), fpCfix _ (fpPid z hm),
    fpP, Matrix.mul_assoc, fpJI, Matrix.mul_one]

private def fpMap (f : R →ₐ[ℂ] T) : fpM R →+* fpM T := f.toRingHom.mapMatrix

private theorem fpMapVal (f : R →ₐ[ℂ] T) (M : fpM R) (i j : Fin 3) :
    fpMap f M i j = f (M i j) := rfl

private theorem fpMapGram (f : R →ₐ[ℂ] T) (z : Fin 4 → R) :
    fpMap f (gram z) = gram (f ∘ z) := by
  ext i j
  exact map_gram f.toRingHom z i j

private theorem fpMapJ (f : R →ₐ[ℂ] T) : fpMap f (fpJ R) = fpJ T := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [fpMapVal, fpJ, fpHalf]

private theorem fpMapI (f : R →ₐ[ℂ] T) : fpMap f (fpI R) = fpI T := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [fpMapVal, fpI, map_ofNat]

private theorem fpMapP (f : R →ₐ[ℂ] T) (z : Fin 4 → R) :
    fpMap f (fpP z) = fpP (f ∘ z) := by
  rw [fpP, map_mul, fpMapGram, fpMapJ, fpP]

private theorem fpMapY (f : R →ₐ[ℂ] T) (z : Fin 4 → R) :
    fpMap f (fpY z) = fpY (f ∘ z) := by
  simp only [fpY, fpH, fpC, map_mul, map_sub, map_pow, map_ofNat, fpMapP, fpMapI]

private theorem fpMapPick (f : R →ₐ[ℂ] T) (M : fpM R) :
    f ∘ fpPick M = fpPick (fpMap f M) := by
  funext i
  fin_cases i <;> rfl

private theorem fpMapTau (f : R →ₐ[ℂ] T) (z : Fin 4 → R) :
    f ∘ fpTau z = fpTau (f ∘ z) := by rw [fpTau, fpMapPick, fpMapY, fpTau]

private theorem fpMapOuter (f : R →ₐ[ℂ] T) (v : Fin 3 → R) :
    fpMap f (vecMulVec v v) = vecMulVec (f ∘ v) (f ∘ v) := by
  ext i j
  exact map_mul f _ _

private theorem fpMapVec (f : R →ₐ[ℂ] T) (M : fpM R) (v : Fin 3 → R) :
    f ∘ (M *ᵥ v) = fpMap f M *ᵥ (f ∘ v) := by
  funext i
  simp [mulVec, dotProduct, map_sum, fpMapVal]

private theorem fpMapSmul (f : R →ₐ[ℂ] T) (c : R) (M : fpM R) :
    fpMap f (c • M) = f c • fpMap f M := by
  ext i j
  exact map_mul f _ _

private theorem fpMapCol (f : R →ₐ[ℂ] T) (c : R) (M : fpM R) (k : Fin 3) :
    f ∘ (c • M.col k) = f c • (fpMap f M).col k := by
  funext i
  exact map_mul f _ _

private def fpQ (a : R) := Ideal.Quotient.mkₐ ℂ (Ideal.span ({a} : Set R))

private theorem fpZero (a b : R) : fpQ a b = 0 ↔ a ∣ b :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

private theorem fpEq (a b c : R) : fpQ a b = fpQ a c ↔ a ∣ b - c :=
  Ideal.Quotient.eq.trans Ideal.mem_span_singleton

private theorem fpQself (a : R) : fpQ a a = 0 := (fpZero a a).mpr dvd_rfl

private theorem fpMatDiv (a : R) (M : fpM R) (h : fpMap (fpQ a) M = 0) :
    ∃ E : fpM R, M = a • E := by
  have hd (i j) : a ∣ M i j := (fpZero _ _).mp (congrFun (congrFun h i) j)
  choose E hE using hd
  exact ⟨Matrix.of E, Matrix.ext hE⟩

private theorem fpMinors {a : R} {z : Fin 4 → R}
    (hm : ∀ i j k l, a ∣ minorAt z i j k l)
    (f : R →ₐ[ℂ] T) (ha : f a = 0) :
    ∀ i j k l, minorAt (f ∘ z) i j k l = 0 := by
  intro i j k l
  obtain ⟨b,hb⟩ := hm i j k l
  have he := congrArg f hb
  rw [map_mul, ha, zero_mul] at he
  exact (map_minor f.toRingHom z i j k l).symm.trans he

omit [Algebra ℂ R] in
private theorem fpImprove (a : R) (x : fpM R)
    (hx : ∃ E : fpM R, x * x - x = a • E) :
    ∃ E : fpM R, fpC x * fpC x - fpC x = (a ^ 2) • E := by
  obtain ⟨E,hE⟩ := hx
  have h : fpC x * fpC x - fpC x = (x * x - x) * (x * x - x) *
      (4 * x ^ 2 - 4 * x - 3) := by unfold fpC; noncomm_ring
  rw [h, hE, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_mul, pow_two a]
  exact ⟨_, rfl⟩

private theorem fpYmod (a : R) (z : Fin 4 → R)
    (hm : ∀ i j k l, a ∣ minorAt z i j k l) :
    let g := fpQ (a ^ 8)
    fpMap g (fpY z) * fpJ _ * fpMap g (fpY z) = fpMap g (fpY z) := by
  have he : fpMap (fpQ a) (fpP z * fpP z - fpP z) = 0 := by
    rw [map_sub, map_mul, fpMapP, fpPid _ (fpMinors hm _ (fpQself _)), sub_self]
  have hi := fpImprove _ _ (fpImprove _ _ (fpImprove _ _ (fpMatDiv _ _ he)))
  obtain ⟨E,hE⟩ := hi
  rw [← pow_mul, ← pow_mul] at hE
  change fpH z * fpH z - fpH z = (a ^ 8) • E at hE
  let g := fpQ (a ^ 8)
  have hi := congrArg (fpMap g) hE
  rw [map_sub, map_mul, fpMapSmul, show g (a ^ 8) = 0 from fpQself _, zero_smul,
    sub_eq_zero] at hi
  change fpMap g (fpY z) * fpJ _ * fpMap g (fpY z) = fpMap g (fpY z)
  rw [← fpMapJ g, ← map_mul, fpYJ, fpY, map_mul, ← Matrix.mul_assoc, hi]

omit [Algebra ℂ R] in
private theorem fpDouble (D J : fpM R) (h : D * J * D = D) (a : R)
    (hd : ∃ E : fpM R, D = a • E) : ∃ E : fpM R, D = (a ^ 2) • E := by
  obtain ⟨E,hE⟩ := hd
  refine ⟨E * J * E, ?_⟩
  calc
    _ = D * J * D := h.symm
    _ = _ := by rw [hE, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_two]

private theorem fpKill (a : R) (D : fpM R) (h1 : fpMap (fpQ a) D = 0)
    (h8 : let d := fpMap (fpQ (a ^ 8)) D
          d * fpJ _ * d = d) : fpMap (fpQ (a ^ 8)) D = 0 := by
  let g := fpQ (a ^ 8)
  obtain ⟨E,hE⟩ := fpMatDiv a D h1
  have hd : ∃ B : fpM _, fpMap g D = g a • B :=
    ⟨fpMap g E, by rw [hE, fpMapSmul]⟩
  obtain ⟨B,hB⟩ := fpDouble _ _ h8 _ (fpDouble _ _ h8 _ (fpDouble _ _ h8 _ hd))
  rw [← pow_mul, ← pow_mul] at hB
  change fpMap g D = (g a ^ 8) • B at hB
  rw [← map_pow, show g (a ^ 8) = 0 from fpQself _, zero_smul] at hB
  exact hB

private theorem fpOuterVec (v t : Fin 3 → R) :
    (vecMulVec v v * fpJ R) *ᵥ t = (v ⬝ᵥ (fpJ R *ᵥ t)) • v := by
  rw [← Matrix.mulVec_mulVec, Matrix.vecMulVec_mulVec]
  funext i
  exact mul_comm _ _

private theorem fpOuterId (v : Fin 3 → R) (hv : norm3 v = 1) :
    vecMulVec v v * fpJ R * vecMulVec v v = vecMulVec v v := by
  have hd : v ⬝ᵥ (fpJ R *ᵥ v) = norm3 v := by
    simp [dotProduct, mulVec, fpJ, Fin.sum_univ_succ, norm3]
    linear_combination v 1 * v 2 * fpTwo R
  rw [Matrix.mul_vecMulVec, fpOuterVec, hd, hv, one_smul]

private theorem fpDiff (Y : fpM R) (hs : Yᵀ = Y) (hy : Y * fpJ R * Y = Y)
    (k : Fin 3) (c : R) (v : Fin 3 → R) (he : v = c • Y.col k) (hv : norm3 v = 1) :
    let D := Y - vecMulVec v v
    D * fpJ R * D = D := by
  have hl : Y * fpJ R * vecMulVec v v = vecMulVec v v := by
    rw [Matrix.mul_vecMulVec, he, Matrix.mulVec_smul, ← Matrix.mulVec_single_one,
      Matrix.mulVec_mulVec, hy]
  have hr := congrArg Matrix.transpose hl
  rw [transpose_mul, transpose_mul, transpose_vecMulVec, hs, fpJSym,
    ← Matrix.mul_assoc] at hr
  dsimp only
  rw [sub_mul, mul_sub, sub_mul, sub_mul, hy, hl, hr, fpOuterId _ hv, sub_self,
    sub_zero]

variable [IsLocalRing R]

private theorem fpUnitCol (a : R) (ha : ¬ IsUnit a) (z : Fin 4 → R)
    (hm : ∀ i j k l, a ∣ minorAt z i j k l) :
    ∃ k, IsUnit (norm3 ((fpY z).col k)) := by
  let g := Ideal.Quotient.mkₐ ℂ (IsLocalRing.maximalIdeal R)
  have ha0 : g a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
  have hm' := fpMinors hm g ha0
  let Z := g ∘ z
  have ht : ∃ k, gram Z k k ≠ 0 := by
    by_contra! he
    have h1 := fpRank Z hm' 1 2 1 2
    have hs : gram Z 2 1 = gram Z 1 2 := congrFun (congrFun (fpSymm Z) 1) 2
    have h2 := fpTrace Z
    rw [he, zero_add] at h2
    rw [he, zero_mul, hs, h2, one_mul] at h1
    exact zero_ne_one h1
  obtain ⟨k,hk⟩ := ht
  refine ⟨k, (IsLocalRing.residue_ne_zero_iff_isUnit _).mp ?_⟩
  change g (norm3 ((fpY z).col k)) ≠ 0
  rw [fpNormMap]
  change norm3 ((fpMap g (fpY z)).col k) ≠ 0
  rw [fpMapY, fpYgram _ hm', fpColNorm _ hm']
  exact hk

/- Normalize a column of the corrected matrix. Its complementary idempotent
   vanishes first modulo a, then modulo a^8 by squaring three times. -/
private theorem fpLift (sq : ∀ b : R, ∃ c, c ^ 2 = b) (a : R) (ha : ¬ IsUnit a)
    (z : Fin 4 → R) (hm : ∀ i j k l, a ∣ minorAt z i j k l) :
    ∃ v : Fin 3 → R, norm3 v = 1 ∧
      gram (fpQ a ∘ z) = vecMulVec (fpQ a ∘ v) (fpQ a ∘ v) ∧
      fpQ a ∘ fpTau z = gamma (fpQ a ∘ v) ∧
      fpQ (a ^ 8) ∘ fpTau z = gamma (fpQ (a ^ 8) ∘ v) := by
  obtain ⟨k,hk⟩ := fpUnitCol a ha z hm
  obtain ⟨b,hb⟩ := hk.exists_left_inv
  obtain ⟨c,hc⟩ := sq b
  let v := c • (fpY z).col k
  have hv : norm3 v = 1 := by
    change norm3 (fun i => c * (fpY z).col k i) = 1
    rw [fpNormScale, hc, hb]
  let q := fpQ a
  let g := fpQ (a ^ 8)
  have hm' := fpMinors hm q (fpQself _)
  have hy : fpMap q (fpY z) = gram (q ∘ z) := by rw [fpMapY, fpYgram _ hm']
  have hvq : q ∘ v = q c • (gram (q ∘ z)).col k := by rw [← hy]; exact fpMapCol q c _ _
  have hr : gram (q ∘ z) = vecMulVec (q ∘ v) (q ∘ v) := by
    rw [hvq]
    apply fpRankCol _ hm'
    rw [← hvq, ← fpNormMap, hv, map_one]
  refine ⟨v, hv, hr, ?_, ?_⟩
  · rw [fpTau, fpMapPick, hy, hr, fpPickOuter]
  · have h1 : fpMap q (fpY z - vecMulVec v v) = 0 := by
      rw [map_sub, hy, hr, fpMapOuter, sub_self]
    have hs : (fpMap g (fpY z))ᵀ = fpMap g (fpY z) := by rw [fpMapY, fpYSym]
    have hn' : norm3 (g ∘ v) = 1 := by rw [← fpNormMap, hv, map_one]
    have h8 := fpDiff _ hs (fpYmod a z hm) k (g c) (g ∘ v) (fpMapCol g c _ _) hn'
    have h0 := fpKill a _ h1 (by
      dsimp only
      rw [map_sub, fpMapOuter]
      exact h8)
    rw [map_sub, fpMapOuter, sub_eq_zero] at h0
    rw [fpTau, fpMapPick, h0, fpPickOuter]

end

section
variable {R : Type} [CommRing R]

private theorem fpRetract (v : Fin 3 → R) (W : Fin 2 → R)
    (hv : norm3 v = 1) (hb : fpBeta v W = 0) :
    W = ![v 0 * (v 0 * W 0 + v 1 * W 1), v 2 * (v 0 * W 0 + v 1 * W 1)] := by
  unfold norm3 at hv
  unfold fpBeta at hb
  funext i
  fin_cases i <;> simp
  · linear_combination -W 0 * hv + v 1 * hb
  · linear_combination -W 1 * hv - v 0 * hb

private theorem fpParallel (v t : Fin 3 → R) (W : Fin 2 → R) (b : R)
    (hv : norm3 v = 1) (ht : norm3 t = 1) (hb : fpBeta v W = 0) (he : t = b • v) :
    gamma t = gamma v ∧ fpBeta t W = 0 := by
  subst t
  change norm3 (fun i => b * v i) = 1 at ht
  rw [fpNormScale, hv, mul_one] at ht
  constructor
  · rw [← fpPickOuter, ← fpPickOuter]
    apply congrArg fpPick
    ext i j
    change b * v i * (b * v j) = v i * v j
    linear_combination v i * v j * ht
  · change b * v 2 * W 0 - b * v 0 * W 1 = 0
    unfold fpBeta at hb
    linear_combination b * hb

variable [Algebra ℂ R]

private theorem fpLineL (a : R) (z : Fin 4 → R) (L v : Fin 3 → R)
    (hr : gram (fpQ a ∘ z) = vecMulVec (fpQ a ∘ v) (fpQ a ∘ v))
    (hl : ∀ i, a ∣ ((1 - fpP z) *ᵥ L) i) :
    ∃ b : R ⧸ Ideal.span ({a} : Set R), fpQ a ∘ L = b • (fpQ a ∘ v) := by
  have he : fpQ a ∘ ((1 - fpP z) *ᵥ L) = 0 := funext fun i => (fpZero _ _).mpr (hl i)
  rw [fpMapVec, map_sub, map_one, fpMapP, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero,
    fpP, hr, fpOuterVec] at he
  exact ⟨_, he⟩

variable [IsDomain R]

private theorem fpLineF {d : Forms} (h : Good d) (a : R) (z : Fin 4 → R)
    (W : Fin 2 → R) (v : Fin 3 → R) (hv : norm3 v = 1)
    (hz : fpQ a ∘ fpTau z = gamma (fpQ a ∘ v))
    (hb : fpBeta (fpQ a ∘ v) (fpQ a ∘ W) = 0) :
    ∃ b : R ⧸ Ideal.span ({a} : Set R), fpQ a ∘ (fun i => subBin (fpTau z) W (d.F i)) = b • (fpQ a ∘ v) := by
  let r := v 0 * W 0 + v 1 * W 1
  let W' : Fin 2 → R := ![v 0 * r, v 2 * r]
  have hb' : fpBeta v W' = 0 := by simp [fpBeta, W']; ring
  have hv' : norm3 (fpQ a ∘ v) = 1 := by rw [← fpNormMap, hv, map_one]
  have hw : fpQ a ∘ W = fpQ a ∘ W' := by
    rw [fpRetract _ _ hv' hb]
    funext i
    fin_cases i <;> simp [W', r]
  obtain ⟨b,hb⟩ := (fpOnLine h v W' hv).2 hb'
  refine ⟨fpQ a b, ?_⟩
  funext i
  change fpQ a (subBin (fpTau z) W (d.F i)) = fpQ a b * fpQ a (v i)
  rw [fpBinMap, hz, hw, ← fpGammaMap, ← fpBinMap, hb, map_mul]

private theorem fpDivBeta {d : Forms} (h : Good d) (a : R) (z : Fin 4 → R)
    (W : Fin 2 → R) (v : Fin 3 → R) (hv : norm3 v = 1)
    (hz : fpQ (a ^ 8) ∘ fpTau z = gamma (fpQ (a ^ 8) ∘ v))
    (hg : a ^ 8 ∣ subBin (fpTau z) W d.G)
    (hp : ∀ b : R, a ^ 8 ∣ b ^ 8 → a ∣ b) :
    fpBeta (fpQ a ∘ v) (fpQ a ∘ W) = 0 := by
  rw [← fpBetaMap, fpZero]
  apply hp
  rw [← (fpOnLine h v W hv).1, ← fpZero, fpBinMap, fpGammaMap, ← hz, ← fpBinMap, fpZero]
  exact hg

/-- The required quotients are regular in the valuation ring. -/
private theorem fpClosed [IsLocalRing R] {d : Forms} (h : Good d)
    (sq : ∀ b : R, ∃ c, c ^ 2 = b) (a : R) (z : Fin 4 → R)
    (W : Fin 2 → R) (L t : Fin 3 → R)
    (hp : ∀ b : R, a ^ 8 ∣ b ^ 8 → a ∣ b)
    (hm : ∀ i j k l, a ∣ minorAt z i j k l)
    (hl : ∀ i, a ∣ ((1 - fpP z) *ᵥ L) i)
    (hg : a ^ 8 ∣ subBin (fpTau z) W d.G)
    (ht : t = L + fun i => subBin (fpTau z) W (d.F i))
    (hn : norm3 t = 1 + a) :
    (∀ i, a ∣ z i - gamma t i) ∧ a ∣ fpBeta t W := by
  by_cases ha : IsUnit a
  · exact ⟨fun _ => ha.dvd, ha.dvd⟩
  obtain ⟨v, hv, hr, hz, hz8⟩ := fpLift sq a ha z hm
  have hb := fpDivBeta h a z W v hv hz8 hg hp
  obtain ⟨b,hb'⟩ := fpLineL a z L v hr hl
  obtain ⟨c,hc⟩ := fpLineF h a z W v hv hz hb
  have he : fpQ a ∘ t = (b + c) • (fpQ a ∘ v) := by
    rw [add_smul, ← hb', ← hc, ht]
    funext i
    exact map_add (fpQ a) _ _
  have hv' : norm3 (fpQ a ∘ v) = 1 := by rw [← fpNormMap, hv, map_one]
  have ht' : norm3 (fpQ a ∘ t) = 1 := by rw [← fpNormMap, hn, map_add, map_one, fpQself, add_zero]
  obtain ⟨he1,he2⟩ := fpParallel _ _ _ _ hv' ht' hb he
  have he3 : fpQ a ∘ z = fpQ a ∘ gamma t := by
    rw [fpGammaMap, he1, ← fpPickOuter, ← hr, fpPickGram]
  exact ⟨fun i => (fpEq _ _ _).mp (congrFun he3 i),
    (fpZero _ _).mp (by rw [fpBetaMap]; exact he2)⟩

end

/- Inverse formulas for the four last source coordinates. -/
private theorem fpInvX :
    (sx 7 = src 0 * wv 0 + src 1 * wv 1 - u * eta 0) ∧
    (fpBeta src wv = u * (sx 8 + eta 1)) ∧
    (sx 9 = (1 - u) * (src 0 * eta 0 + src 1 * eta 1) + u * wv 0) ∧
    (sx 10 = (1 - u) * (src 2 * eta 0 - src 0 * eta 1) + u * wv 1) := by
  simp [wv, eta, fpBeta, u, norm3, src]
  exact ⟨by ring, by ring, by ring, by ring⟩

section
variable {R K : Type} [CommRing R] [Algebra ℂ R] [Field K] [Algebra ℂ K]

private theorem fpRecover (f : R →ₐ[ℂ] K) (g : S →ₐ[ℂ] K)
    (hu : g u ≠ 0) (a : R) (t : Fin 3 → R) (z : Fin 4 → R) (W E : Fin 2 → R)
    (ha : f a = g u) (ht : f ∘ t = g ∘ src) (hz : f ∘ z = g ∘ zv)
    (hw : f ∘ W = g ∘ wv) (he : f ∘ E = g ∘ eta)
    (hv : ∀ i, a ∣ z i - gamma t i) (hb : a ∣ fpBeta t W) :
    ∀ i : Fin 11, ∃ b, f b = g (sx i) := by
  have ht' (i) : f (t i) = g (src i) := congrFun ht i
  have hw' (i) : f (W i) = g (wv i) := congrFun hw i
  have he' (i) : f (E i) = g (eta i) := congrFun he i
  have hv' (i : Fin 4) : ∃ b, f b = g (![sx 3, sx 4, sx 5, sx 6] i) := by
    obtain ⟨b,hb⟩ := hv i
    refine ⟨b, mul_left_cancel₀ hu ?_⟩
    have hγ : f (gamma t i) = g (gamma src i) := by
      change (f ∘ gamma t) i = (g ∘ gamma src) i
      rw [fpGammaMap, fpGammaMap, ht]
    have hzi : f (z i) = g (zv i) := congrFun hz i
    have h := congrArg f hb
    rw [map_sub, map_mul, ha, hγ, hzi] at h
    change g (gamma src i + u * ![sx 3, sx 4, sx 5, sx 6] i) - _ = _ at h
    rw [map_add, map_mul, add_sub_cancel_left] at h
    exact h.symm
  obtain ⟨h7,h8,h9,h10⟩ := fpInvX
  intro i
  fin_cases i
  · exact ⟨t 0, ht' 0⟩
  · exact ⟨t 1, ht' 1⟩
  · exact ⟨t 2, ht' 2⟩
  · exact hv' 0
  · exact hv' 1
  · exact hv' 2
  · exact hv' 3
  · refine ⟨t 0 * W 0 + t 1 * W 1 - a * E 0, ?_⟩
    change _ = g (sx 7)
    rw [h7]
    simp only [map_sub, map_add, map_mul, ht', hw', he', ha]
  · obtain ⟨b, hb'⟩ := hb
    refine ⟨b - E 1, ?_⟩
    have h := congrArg f hb'
    rw [fpBetaMap, ht, hw, ← fpBetaMap, h8, map_mul, map_mul, ha] at h
    rw [map_sub, ← mul_left_cancel₀ hu h, map_add, he', add_sub_cancel_right]
    rfl
  · refine ⟨(1 - a) * (t 0 * E 0 + t 1 * E 1) + a * W 0, ?_⟩
    change _ = g (sx 9)
    rw [h9]
    simp only [map_sub, map_add, map_mul, map_one, ht', hw', he', ha]
  · refine ⟨(1 - a) * (t 2 * E 0 - t 0 * E 1) + a * W 1, ?_⟩
    change _ = g (sx 10)
    rw [h10]
    simp only [map_sub, map_add, map_mul, map_one, ht', hw', he', ha]

end

section
variable {R K : Type} [CommRing R] [Algebra ℂ R] [Field K] [Algebra ℂ K]

private theorem fpSource (d : Forms) (hd : ExactDiv d)
    (f : R →ₐ[ℂ] K) (g : S →ₐ[ℂ] K)
    (a j : R) (z : Fin 4 → R) (L : Fin 3 → R)
    (ha : f a = g u) (hj : f j = g (jj d))
    (hz : f ∘ z = g ∘ zv) (hl : f ∘ L = g ∘ ell d) :
    subBin (f ∘ fpTau z) (g ∘ wv) d.G = f a ^ 8 * f j ∧
    (fun i => f (L i) + subBin (f ∘ fpTau z) (g ∘ wv) (d.F i)) = g ∘ src ∧
    norm3 (g ∘ src) = 1 + f a := by
  have ht : f ∘ fpTau z = g ∘ tau zv := by
    change f ∘ fpTau z = g ∘ fpTau zv
    rw [fpMapTau, fpMapTau, hz]
  refine ⟨?_, ?_, ?_⟩
  · rw [ht, ← fpBinMap, ha, hj, ← map_pow, ← map_mul]
    exact congrArg g hd.1
  · funext i
    have he : f (L i) = g (ell d i) := congrFun hl i
    rw [ht, he, ← fpBinMap, ← map_add]
    exact congrArg g (sub_add_cancel (src i) (subSrc (d.F i)))
  · rw [← fpNormMap, ha, u, map_sub, map_one]
    abel

private theorem fpPullDiv (d : Forms) (hd : ExactDiv d)
    (f : R →ₐ[ℂ] K) (hf : Function.Injective f) (g : S →ₐ[ℂ] K)
    (ha0 : ∀ x ∈ A d, ∃ b, f b = g x)
    (a : R) (z : Fin 4 → R) (L : Fin 3 → R)
    (ha : f a = g u) (hz : f ∘ z = g ∘ zv) (hl : f ∘ L = g ∘ ell d) :
    (∀ i j k l, a ∣ minorAt z i j k l) ∧
    (∀ i, a ∣ ((1 - fpP z) *ᵥ L) i) := by
  constructor
  · intro i j k l
    obtain ⟨b,hb⟩ := ha0 (quotientIf u (minorAt zv i j k l))
      (Algebra.subset_adjoin (.inr ⟨i,j,k,l,rfl⟩))
    refine ⟨b, hf ?_⟩
    have he : f (minorAt z i j k l) = minorAt (f ∘ z) i j k l :=
      map_minor f.toRingHom z i j k l
    rw [he, hz, map_mul, hb, ha, ← map_mul, ← hd.2.2 i j k l]
    exact (map_minor g.toRingHom zv i j k l).symm
  · intro i
    obtain ⟨b,hb⟩ := ha0 (divided d i)
      (Algebra.subset_adjoin (.inl (.inr ⟨i,rfl⟩)))
    have he : f ∘ ((1 - fpP z) *ᵥ L) = g ∘ ((1 - fpP zv) *ᵥ ell d) := by
      simp only [fpMapVec, map_sub, map_one, fpMapP, hz, hl]
    refine ⟨b, hf ?_⟩
    rw [map_mul, ha, hb, ← map_mul, ← hd.2.1 i]
    exact congrFun he i

end

section
variable {K : Type} [Field K] [IsAlgClosed K]

private theorem fpSq (V : ValuationSubring K) (b : V) : ∃ c : V, c ^ 2 = b := by
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap V K b) (by decide : 0 < 2)
  have hi : IsIntegral V x := IsIntegral.of_pow (by decide : 0 < 2) (by rw [hx]; exact isIntegral_algebraMap)
  obtain ⟨c,hc⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  refine ⟨c, IsFractionRing.injective V K ?_⟩
  rw [map_pow, hc, hx]

end

section
variable {K : Type} [Field K] [Algebra ℂ K] [IsAlgClosed K]

private theorem fpAtVal (d : Forms) (h : Good d) (hd : ExactDiv d)
    (V : ValuationSubring K) [Algebra ℂ V]
    (f : V →ₐ[ℂ] K) (hf : ∀ b, f b = ↑b)
    (g : S →ₐ[ℂ] K) (hu : g u ≠ 0)
    (ha0 : ∀ x ∈ A d, ∃ b, f b = g x) :
    ∀ i : Fin 11, ∃ b, f b = g (sx i) := by
  have hi : Function.Injective f := by
    intro a b e
    apply Subtype.ext
    rwa [← hf, ← hf]
  choose r hr using fun i => ha0 (ground d i) (Algebra.subset_adjoin (.inl (.inl ⟨i,rfl⟩)))
  let a := r iu
  let j := r ij
  let z := fun i => r (iz i)
  let L := fun i => r (il i)
  let E := fun i => r (ie i)
  have ha : f a = g u := hr iu
  have hj : f j = g (jj d) := hr ij
  have hz : f ∘ z = g ∘ zv := funext fun i => hr (iz i)
  have hl : f ∘ L = g ∘ ell d := funext fun i => hr (il i)
  have he : f ∘ E = g ∘ eta := funext fun i => hr (ie i)
  obtain ⟨hg,hs,hn⟩ := fpSource d hd f g a j z L ha hj hz hl
  obtain ⟨W,hw⟩ := fpBound V h f hf (fpTau z) L a j (g ∘ wv) hg (by rw [hs, hn])
  let t : Fin 3 → V := L + fun i => subBin (fpTau z) W (d.F i)
  have ht : f ∘ t = g ∘ src := by
    rw [← hs]
    funext i
    change f (L i + subBin (fpTau z) W (d.F i)) = _
    rw [map_add, fpBinMap, hw]
  have hn' : norm3 t = 1 + a := by
    apply hi
    rw [fpNormMap, ht, hn, map_add, map_one]
  have hg' : a ^ 8 ∣ subBin (fpTau z) W d.G := by
    refine ⟨j, hi ?_⟩
    rw [fpBinMap, hw, hg, map_mul, map_pow]
  obtain ⟨hm,hl'⟩ := fpPullDiv d hd f hi g ha0 a z L ha hz hl
  have hp (b : V) : a ^ 8 ∣ b ^ 8 → a ∣ b :=
    (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : 8 ≠ 0)).mp
  obtain ⟨hv,hb⟩ := fpClosed h (fpSq V) a z W L t hp hm hl' hg' rfl hn'
  exact fpRecover f g hu a t z W E ha ht hz hw he hv hb

private theorem fpAll (d : Forms) (h : Good d) (hd : ExactDiv d)
    (V : ValuationSubring K) (g : S →ₐ[ℂ] K) (hu : g u ≠ 0)
    (ha : ∀ x ∈ A d, g x ∈ V) (p : S) : g p ∈ V := by
  have hc (c : ℂ) : algebraMap ℂ K c ∈ V := by
    rw [← g.commutes]
    exact ha _ ((A d).algebraMap_mem c)
  let : Algebra ℂ V := ((algebraMap ℂ K).codRestrict V hc).toAlgebra
  let f : V →ₐ[ℂ] K := { V.subtype with commutes' := fun _ => rfl }
  have h0 : ∀ x ∈ A d, ∃ b, f b = g x := fun x hx => ⟨⟨g x, ha x hx⟩, rfl⟩
  have hx (i : Fin 11) : g (MvPolynomial.X i) ∈ V := by
    obtain ⟨b,hb⟩ := fpAtVal d h hd V f (fun _ => rfl) g hu h0 i
    change g (sx i) ∈ V
    rw [← hb]
    exact b.property
  induction p using MvPolynomial.induction_on with
  | C a => exact ha _ ((A d).algebraMap_mem a)
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul]; exact mul_mem hp (hx i)

end

/- Apply the valuative criterion in an algebraically closed overfield. -/
private theorem fpIntegral (d : Forms) (h : Good d) (hd : ExactDiv d) (p : S) :
    IsIntegral (A d) p := by
  let K := AlgebraicClosure (FractionRing S)
  let g := IsScalarTower.toAlgHom ℂ S K
  have hi : Function.Injective (algebraMap S K) := by
    rw [IsScalarTower.algebraMap_eq S (FractionRing S) K]
    exact (algebraMap (FractionRing S) K).injective.comp (IsFractionRing.injective S _)
  have hu : g u ≠ 0 := fun he => u_nz (hi (he.trans (map_zero g).symm))
  apply IsIntegral.tower_bot (B := K) hi
  rw [← mem_integralClosure_iff]
  change g p ∈ (integralClosure (A d) K).toSubring
  by_contra hx
  obtain ⟨V,hV,hn⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hx
  apply hn
  apply fpAll d h hd V g hu
  intro x hxa
  apply hV
  change algebraMap (A d) K (⟨x,hxa⟩ : A d) ∈ integralClosure (A d) K
  exact (integralClosure (A d) K).algebraMap_mem _

theorem finitePart (d : Forms) (h : Good d) (hd : ExactDiv d) :
    Module.Finite (A d) S := by
  let : Algebra.FiniteType (A d) S :=
    Algebra.FiniteType.of_restrictScalars_finiteType ℂ (A d) S
  let : Algebra.IsIntegral (A d) S := Algebra.isIntegral_def.mpr (fpIntegral d h hd)
  exact Algebra.IsIntegral.finite

/- Pass from a bound on the complex fiber to a local generating family. -/

section

private abbrev FB (R : Type) [CommRing R] [Algebra ℂ R] (n : ℕ) : Prop :=
  Module.Finite ℂ R ∧ Module.finrank ℂ R ≤ n

private def fixedAt {R : Type} [CommRing R] [Algebra ℂ R]
    (d : Forms) (q : S →ₐ[ℂ] R) : Prop :=
  ∀ x ∈ A d, q x ∈ (⊥ : Subalgebra ℂ R)

set_option maxHeartbeats 600000 in
private theorem fiber_const (d : Forms) (hf : Module.Finite (A d) S)
    (p : Ideal (A d)) [hp : p.IsMaximal] :
    fixedAt d (Ideal.Quotient.mkₐ ℂ (p.map (algebraMap (A d) S))) := by
  have hle : Ideal.comap (algebraMap (A d) S) ⊥ ≤ p := by
    intro x hx
    change x.val = 0 at hx
    rw [show x = 0 from Subtype.ext hx]
    exact p.zero_mem
  obtain ⟨P,_,hP,e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p ⊥ hle
  obtain ⟨M,hM,hm⟩ := Ideal.exists_le_maximal P hP.ne_top
  have he : p = M.comap (algebraMap (A d) S) :=
    hp.eq_of_le (Ideal.comap_ne_top _ hM.ne_top) (by rw [← e]; exact Ideal.comap_mono hm)
  obtain ⟨t,ht⟩ := MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton.mp hM
  intro x hx
  let a : A d := ⟨x,hx⟩
  let b := MvPolynomial.eval t x
  have h : a - algebraMap ℂ (A d) b ∈ p := by
    rw [he, ht, Ideal.mem_comap, map_sub, ← IsScalarTower.algebraMap_apply]
    change x - MvPolynomial.C b ∈ MvPolynomial.vanishingIdeal ℂ {t}
    simp [MvPolynomial.mem_vanishingIdeal_iff, MvPolynomial.aeval_eq_eval, b]
  rw [Algebra.mem_bot]
  refine ⟨b, Eq.symm (Ideal.Quotient.eq.mpr ?_)⟩
  have hh := Ideal.mem_map_of_mem (algebraMap (A d) S) h
  rw [map_sub, ← IsScalarTower.algebraMap_apply] at hh
  exact hh


set_option maxHeartbeats 600000 in
private theorem lift_span {T S : Type} [CommRing T] [CommRing S] [Algebra ℂ T] [Algebra ℂ S]
    [Algebra T S] [IsScalarTower ℂ T S] [Module.Finite T S]
    (p : Ideal T) [p.IsMaximal] {n : ℕ}
    (h : FB (S ⧸ p.map (algebraMap T S)) n) :
    (⊤ : Submodule (Localization.AtPrime p) (LocalizedModule p.primeCompl S)).spanFinrank ≤ n := by
  classical
  let D := Localization.AtPrime p
  let N := LocalizedModule p.primeCompl S
  let I := p.map (algebraMap T S)
  let Q := S ⧸ I
  have : Module.Finite ℂ Q := h.1
  let q := Ideal.Quotient.mkₐ ℂ I
  let b := Module.finBasis ℂ Q
  choose v hv using fun i => Ideal.Quotient.mkₐ_surjective ℂ I (b i)
  let l := LocalizedModule.mkLinearMap p.primeCompl S
  let U := Submodule.span D (Set.range (l ∘ v))
  let J := IsLocalRing.maximalIdeal D
  let V := U ⊔ J • (⊤ : Submodule D N)
  have hi (x : S) (hx : x ∈ I) : l x ∈ V := by
    have hx' : x ∈ p • (⊤ : Submodule T S) := by
      rw [Ideal.smul_top_eq_map]
      exact hx
    refine Submodule.smul_induction_on (p := fun x => l x ∈ V) hx' ?_ ?_
    · intro r hr y _
      rw [map_smul, ← IsScalarTower.algebraMap_smul D]
      exact (show J • (⊤ : Submodule D N) ≤ V from le_sup_right)
        (Submodule.smul_mem_smul
          ((IsLocalization.AtPrime.to_map_mem_maximal_iff D p r).mpr hr) Submodule.mem_top)
    · intro x y hx hy
      rw [map_add]
      exact V.add_mem hx hy
  have hv' (x : Q) : ∃ y, q y = x ∧ l y ∈ V := by
    have hx : x ∈ Submodule.span ℂ (Set.range b) := by rw [b.span_eq]; trivial
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      exact ⟨v i,hv i,(show U ≤ V from le_sup_left) (Submodule.subset_span ⟨i,rfl⟩)⟩
    | zero => exact ⟨0, map_zero q, by rw [map_zero]; exact V.zero_mem⟩
    | add x y _ _ hx hy =>
      obtain ⟨a,rfl,ha⟩ := hx
      obtain ⟨b,rfl,hb⟩ := hy
      exact ⟨a+b,map_add q _ _,by rw [map_add]; exact V.add_mem ha hb⟩
    | smul a x _ hx =>
      obtain ⟨y,rfl,hy⟩ := hx
      refine ⟨a • y,map_smul q a y,?_⟩
      rw [← IsScalarTower.algebraMap_smul T, map_smul, ← IsScalarTower.algebraMap_smul D]
      exact V.smul_mem _ hy
  have hu : U = ⊤ := by
    apply top_unique
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (R := D) (M := N) (I := J) Module.Finite.fg_top ?_ ?_
    · rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
    intro x _
    obtain ⟨⟨y,s⟩,hy⟩ := IsLocalizedModule.surj p.primeCompl l x
    apply (V.smul_mem_iff_of_isUnit (IsLocalization.map_units D s)).mp
    rw [IsScalarTower.algebraMap_smul, show s.val • x = l y from hy]
    obtain ⟨z,hz,hz'⟩ := hv' (q y)
    have hzy := hi (y-z) (Ideal.Quotient.eq.mp hz.symm)
    rw [map_sub] at hzy
    simpa using V.add_mem hzy hz'
  rw [← hu]
  refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range _)).trans ?_
  rw [← Set.image_univ]
  exact (Set.ncard_image_le).trans (by simpa [Q,I] using h.2)

end

/- The two top forms are relatively prime by the Nullstellensatz. -/

section
private abbrev FP := MvPolynomial (Fin 2) ℂ
private abbrev FH (n : ℕ) := MvPolynomial.homogeneousSubmodule (Fin 2) ℂ n

private theorem rel_forms {g h : FP}
    (hp : ∀ w : Fin 2 → ℂ, w ≠ 0 → MvPolynomial.aeval w g = 0 →
      MvPolynomial.aeval w h ≠ 0) : IsRelPrime g h := by
  intro a ha hb
  have hd (i : Fin 2) : ∃ n : ℕ, a ∣ (MvPolynomial.X i : FP) ^ n := by
    suffices (MvPolynomial.X i : FP) ∈ (Ideal.span ({a} : Set FP)).radical by
      obtain ⟨n,hn⟩ := this
      exact ⟨n,Ideal.mem_span_singleton.mp hn⟩
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    apply MvPolynomial.mem_vanishingIdeal_iff.mpr
    intro w hw
    have h0 := MvPolynomial.mem_zeroLocus_iff.mp hw
    rw [MvPolynomial.aeval_X]
    by_contra hi
    have hn : w ≠ 0 := fun he => hi (by rw [he]; rfl)
    exact hp w hn (h0 _ (Ideal.mem_span_singleton.mpr ha)) (h0 _ (Ideal.mem_span_singleton.mpr hb))
  obtain ⟨m,hm⟩ := hd 0
  obtain ⟨n,hn⟩ := hd 1
  have hh : IsRelPrime (MvPolynomial.X 0 : FP) (MvPolynomial.X 1) := by
    rw [(MvPolynomial.X_prime (R := ℂ) (i := (0 : Fin 2))).irreducible.isRelPrime_iff_not_dvd, MvPolynomial.X_dvd_X]
    decide
  exact hh.pow hm hn


private theorem fh_rank (n : ℕ) : Module.finrank ℂ (FH n) = n+1 := by
  let s := {d : Fin 2 →₀ ℕ | d.degree = n}
  have hs (d : s) : d.val 0 + d.val 1 = n := by
    simpa [Finsupp.degree_eq_sum, Fin.sum_univ_two] using (show d.val.degree = n from d.property)
  let e : s ≃ Fin (n+1) :=
    { toFun := fun d => ⟨d.val 0,by have := hs d; omega⟩
      invFun := fun i => ⟨Finsupp.equivFunOnFinite.symm ![i.val,n-i.val], by
        change Finsupp.degree _ = n
        simp [Finsupp.degree_eq_sum, Fin.sum_univ_two]
        omega⟩
      left_inv := by
        intro d
        apply Subtype.ext
        have := hs d
        ext i
        fin_cases i <;> simp
        omega
      right_inv := by intro i; ext; simp }
  let := Fintype.ofEquiv _ e.symm
  unfold FH
  rw [MvPolynomial.homogeneousSubmodule_eq_finsupp_supported]
  rw [(AddMonoidAlgebra.supportedEquivFinsupp (R := ℂ) (S := ℂ) s).finrank_eq,
    Module.finrank_finsupp_self, Fintype.card_congr e, Fintype.card_fin]

private abbrev shiftH (n k : ℕ) : Submodule ℂ FP := if k ≤ n then FH (n-k) else ⊥

private theorem shift_finite (n k : ℕ) : Module.Finite ℂ (shiftH n k) := by

  by_cases h : k ≤ n
  · rw [show shiftH n k = FH (n-k) from if_pos h]
    exact Module.Finite.of_fg (MvPolynomial.homogeneousSubmodule_fg _ _ _)
  · rw [show shiftH n k = ⊥ from if_neg h]; infer_instance

private theorem shift_rank (n k : ℕ) : Module.finrank ℂ (shiftH n k) = n+1-k := by

  by_cases h : k ≤ n
  · rw [show shiftH n k = FH (n-k) from if_pos h]
    rw [fh_rank]; omega
  · rw [show shiftH n k = ⊥ from if_neg h, show n+1-k = 0 by omega]; simp

private theorem shift_deg (n k : ℕ) (a : shiftH n k) :
    a.val.totalDegree ≤ n-k := by
  obtain ⟨a,ha⟩ := a
  unfold shiftH at ha
  split at ha
  · exact (MvPolynomial.mem_homogeneousSubmodule _ _ |>.mp ha).totalDegree_le
  · change a = 0 at ha; simp [ha]

private theorem no_unit_form {g : FP} {k : ℕ} (hk : 0 < k)
    (hg : g.IsHomogeneous k) : ¬ IsUnit g := by
  intro hu
  obtain ⟨a,ha⟩ := hu.exists_right_inv
  have ht := MvPolynomial.totalDegree_mul_of_isDomain hu.ne_zero
    (show a ≠ 0 from fun he => by simp [he] at ha)
  rw [ha, MvPolynomial.totalDegree_one, hg.totalDegree hu.ne_zero] at ht
  omega


private theorem syz_forms {g h : FP} (hg : g.IsHomogeneous 8) (hh : h.IsHomogeneous 14)
    (hp : IsRelPrime g h) {n : ℕ} (hn : n ≤ 21)
    (a : shiftH n 8) (b : shiftH n 14)
    (he : g * a.val + h * b.val = 0) : a = 0 ∧ b = 0 := by
  have gn : g ≠ 0 := by
    intro hz
    exact no_unit_form (by decide) hh (hp (hz ▸ dvd_zero h) dvd_rfl)
  have hnz : h ≠ 0 := by
    intro hz
    exact no_unit_form (by decide) hg (hp dvd_rfl (hz ▸ dvd_zero g))
  have hd : h ∣ a.val := by
    apply hp.symm.dvd_of_dvd_mul_left
    rw [eq_neg_of_add_eq_zero_left he]
    exact dvd_neg.mpr (dvd_mul_right _ _)
  have hz : a.val = 0 := by
    by_contra ha
    have ht := shift_deg n 8 a
    obtain ⟨c,hc⟩ := hd
    have cn : c ≠ 0 := fun he => ha (by simp [hc,he])
    rw [hc,MvPolynomial.totalDegree_mul_of_isDomain hnz cn,hh.totalDegree hnz] at ht
    omega
  rw [hz, mul_zero, zero_add] at he
  exact ⟨Subtype.ext hz, Subtype.ext ((mul_eq_zero.mp he).resolve_left hnz)⟩

variable {R : Type} [CommRing R] [Algebra ℂ R]

private def evLevel (e : FP →ₐ[ℂ] R) (n : ℕ) :=
  e.toLinearMap.comp (FH n).subtype

private def levels (e : FP →ₐ[ℂ] R) : ℕ → Submodule ℂ R
  | 0 => ⊥
  | n+1 => levels e n ⊔ (evLevel e n).range

private theorem level_finite (e : FP →ₐ[ℂ] R) (n : ℕ) :
    Module.Finite ℂ (levels e n) := by
  induction n with
  | zero => rw [levels]; infer_instance
  | succ n ih =>
    have : Module.Finite ℂ (FH n) := Module.Finite.of_fg (MvPolynomial.homogeneousSubmodule_fg _ _ _)
    rw [levels]
    infer_instance

private theorem le_levels (e : FP →ₐ[ℂ] R) {m n} (h : m ≤ n) :
    levels e m ≤ levels e n := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans le_sup_left

private theorem mem_levels (e : FP →ₐ[ℂ] R) {m n} (h : m < n) {a : FP}
    (ha : a.IsHomogeneous m) : e a ∈ levels e n := by
  apply le_levels e h
  exact Submodule.mem_sup_right ⟨⟨a,ha⟩,rfl⟩


private theorem shift_mul {e : FP →ₐ[ℂ] R} {k n : ℕ}
    {g : FP} (hg : g.IsHomogeneous k)
    (he : ∀ {r} {a : FP}, a.IsHomogeneous r → e (g * a) ∈ levels e (k+r))
    (a : shiftH n k) :
    g * a.val ∈ FH n ∧ e (g * a.val) ∈ levels e n := by
  obtain ⟨a,ha⟩ := a
  unfold shiftH at ha
  split at ha
  · rename_i h
    have hh := (MvPolynomial.mem_homogeneousSubmodule _ _).mp ha
    have h1 := hg.mul hh
    have h2 := he hh
    rw [Nat.add_sub_of_le h] at h1 h2
    exact ⟨h1,h2⟩
  · change a = 0 at ha
    simp [ha]

/- Count the independent relations contributed by the two forms at each degree. -/
private theorem grade_step {e : FP →ₐ[ℂ] R} {g h : FP}
    (hg : g.IsHomogeneous 8) (hh : h.IsHomogeneous 14)
    (hp : IsRelPrime g h) {n : ℕ} (hn : n ≤ 21)
    (eg : ∀ {r} {a : FP}, a.IsHomogeneous r → e (g * a) ∈ levels e (8+r))
    (eh : ∀ {r} {a : FP}, a.IsHomogeneous r → e (h * a) ∈ levels e (14+r)) :
    Module.finrank ℂ (levels e (n+1)) + (n+1-8) + (n+1-14) ≤
      Module.finrank ℂ (levels e n) + (n+1) := by
  have := level_finite e n
  have : Module.Finite ℂ (FH n) := Module.Finite.of_fg (MvPolynomial.homogeneousSubmodule_fg _ _ _)
  have := shift_finite n 8
  have := shift_finite n 14
  let L := (levels e n).subtype.coprod (evLevel e n)
  let f : (shiftH n 8 × shiftH n 14) →ₗ[ℂ] FP :=
    ((LinearMap.mulLeft ℂ g).comp (shiftH n 8).subtype).coprod
      ((LinearMap.mulLeft ℂ h).comp (shiftH n 14).subtype)
  have h1 (x) : f x ∈ FH n :=
    (FH n).add_mem (shift_mul hg eg x.1).1 (shift_mul hh eh x.2).1
  have h2 (x) : e (f x) ∈ levels e n := by
    change e (g * x.1.val + h * x.2.val) ∈ _
    rw [map_add]
    exact (levels e n).add_mem (shift_mul hg eg x.1).2 (shift_mul hh eh x.2).2
  let k := ((-(e.toLinearMap.comp f)).codRestrict (levels e n)
    (fun x => (levels e n).neg_mem (h2 x))).prod (f.codRestrict (FH n) h1)
  have hk : Function.Injective k := by
    refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
    intro x hx
    have hz : f x = 0 := congrArg (fun y => y.2.val) hx
    exact Prod.ext (syz_forms hg hh hp hn x.1 x.2 hz).1 (syz_forms hg hh hp hn x.1 x.2 hz).2
  have hl : k.range ≤ L.ker := by
    rintro _ ⟨x,rfl⟩
    change -e (f x) + e (f x) = 0
    exact neg_add_cancel _
  have hle := Submodule.finrank_mono hl
  rw [LinearMap.finrank_range_of_inj hk, Module.finrank_prod, shift_rank, shift_rank] at hle
  have he := L.finrank_range_add_finrank_ker
  have hr : L.range = levels e (n+1) := by
    unfold L
    rw [levels, LinearMap.range_coprod, Submodule.range_subtype]
  rw [hr,Module.finrank_prod,fh_rank] at he
  omega


private theorem levels_mul (e : FP →ₐ[ℂ] R) (i : Fin 2) (n : ℕ)
    {x : R} (hx : x ∈ levels e n) :
    x * e (MvPolynomial.X i) ∈ levels e (n+1) := by
  induction n generalizing x with
  | zero =>
    change x = 0 at hx
    simp [hx]
  | succ n ih =>
    rw [levels] at hx
    obtain ⟨a,ha,_,⟨b,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hx
    rw [add_mul]
    refine Submodule.add_mem _ (le_levels e (Nat.le_succ _) (ih ha)) ?_
    change e b.val * e _ ∈ _
    rw [← map_mul]
    exact mem_levels e (Nat.lt_succ_self _)
      ((MvPolynomial.mem_homogeneousSubmodule _ _ |>.mp b.property).mul (MvPolynomial.isHomogeneous_X _ _))

/- Equality at the last step gives closure under both variables. -/
private theorem level_bound (e : FP →ₐ[ℂ] R) (hs : Function.Surjective e)
    (hb : ∀ n, n ≤ 21 →
      Module.finrank ℂ (levels e (n+1)) + (n+1-8) + (n+1-14) ≤
      Module.finrank ℂ (levels e n) + (n+1)) : FB R 112 := by
  have ht : ∀ n, n ≤ 21 → Module.finrank ℂ (levels e n) ≤
      ∑ i ∈ Finset.range n, (i+1-(i+1-8)-(i+1-14)) := by
    intro n hn
    induction n with
    | zero =>
      simp [levels]
      exact Submodule.finrank_eq_zero.mpr rfl
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have := hb n (by omega)
      have := ih (by omega)
      omega
  have hi : Module.finrank ℂ (levels e 21) ≤ 112 := (ht 21 le_rfl).trans (by decide)
  have := level_finite e 22
  have he : levels e 21 = levels e 22 := by
    have hl := le_levels e (Nat.le_succ 21)
    have hm := Submodule.finrank_mono hl
    have hl2 := hb 21 le_rfl
    change Module.finrank ℂ (levels e 21) ≤ Module.finrank ℂ (levels e 22) at hm
    change Module.finrank ℂ (levels e 22) + 14 + 8 ≤ Module.finrank ℂ (levels e 21) + 22 at hl2
    exact Submodule.eq_of_le_of_finrank_eq hl (by omega)
  have hall : levels e 21 = ⊤ := by
    apply top_unique
    intro x ht0
    clear ht0
    obtain ⟨p,rfl⟩ := hs x
    induction p using MvPolynomial.induction_on with
    | C c => exact mem_levels e (by decide : 0 < 21) (MvPolynomial.isHomogeneous_C _ c)
    | add p q hp hq =>
      rw [map_add]
      exact (levels e 21).add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul,he]
      exact levels_mul e i 21 hp
  have hf := level_finite e 21
  rw [hall,finrank_top] at hi
  rw [hall] at hf
  exact ⟨Module.Finite.of_surjective (⊤ : Submodule ℂ R).subtype (fun x => ⟨⟨x,trivial⟩,rfl⟩),hi⟩

private theorem binary_bound (e : FP →ₐ[ℂ] R) (hs : Function.Surjective e)
    {g h l : FP} (hg : g.IsHomogeneous 8) (hh : h.IsHomogeneous 14)
    (hl : l.IsHomogeneous 7)
    (hp : ∀ w : Fin 2 → ℂ, w ≠ 0 → MvPolynomial.aeval w g = 0 →
      MvPolynomial.aeval w h ≠ 0)
    (b c : ℂ) (eg : e g = algebraMap ℂ R b) (eh : e h = algebraMap ℂ R c + e l) :
    FB R 112 := by
  refine level_bound e hs (fun n hn => grade_step hg hh (rel_forms hp) hn ?_ ?_)
  · intro r a ha
    rw [map_mul,eg,← Algebra.smul_def]
    exact (levels e _).smul_mem _ (mem_levels e (by omega) ha)
  · intro r a ha
    rw [map_mul,eh,add_mul,← Algebra.smul_def,← map_mul]
    exact (levels e _).add_mem ((levels e _).smul_mem _ (mem_levels e (by omega) ha))
      (mem_levels e (by omega) (hl.mul ha))

end


section

variable {R T : Type} [CommRing R] [CommRing T] [Algebra ℂ R] [Algebra ℂ T]

private abbrev fc (R : Type) [CommRing R] [Algebra ℂ R] := algebraMap ℂ R

private theorem map_subBin (f : R →ₐ[ℂ] T) (z : Fin 4 → R) (w : Fin 2 → R)
    (p : Binary) : f (subBin z w p) = subBin (f ∘ z) (f ∘ w) p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [subBin, MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe]
    change f (MvPolynomial.aeval z c) = MvPolynomial.aeval (f ∘ z) c
    induction c using MvPolynomial.induction_on with
    | C c => simp only [MvPolynomial.aeval_C, AlgHom.commutes]
    | add a b ha hb => simp only [map_add, ha, hb]
    | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X, hp, Function.comp_apply]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X p i hp => rw [map_mul,map_mul,map_mul,hp]; simp only [subBin, MvPolynomial.eval₂Hom_X', Function.comp_apply]

private def spe (z : Fin 4 → ℂ) : Binary →+* FP := MvPolynomial.map (σ := Fin 2) (MvPolynomial.aeval z).toRingHom

private theorem spe_ev (z : Fin 4 → ℂ) (w : Fin 2 → R) (p : Binary) :
    MvPolynomial.aeval w (spe z p) = subBin (fc R ∘ z) w p := by
  rw [MvPolynomial.aeval_eq_eval₂Hom, spe, MvPolynomial.eval₂Hom_map_hom]
  unfold subBin
  apply MvPolynomial.eval₂Hom_congr _ rfl rfl
  ext i <;> simp [fc]

private theorem spe_C (z : Fin 4 → ℂ) (w : Fin 2 → ℂ) (p : Binary) :
    MvPolynomial.aeval w (spe z p) = subBin z w p := by
  rw [spe_ev]
  rfl


private def halfF (R : Type) [CommRing R] [Algebra ℂ R] : R := fc R (2⁻¹ : ℂ)

private theorem halfF_mul : (2:R) * halfF R = 1 := by
  unfold halfF
  rw [← map_ofNat (fc R) 2, ← map_mul]
  norm_num

private def formJ (R : Type) [CommRing R] [Algebra ℂ R] : Matrix (Fin 3) (Fin 3) R :=
  !![1,0,0; 0,0,halfF R; 0,halfF R,0]

private def formI (R : Type) [CommRing R] : Matrix (Fin 3) (Fin 3) R :=
  !![1,0,0; 0,0,2; 0,2,0]

private def fproj (z : Fin 4 → R) := gram z * formJ R
private def fcorr (p : Matrix (Fin 3) (Fin 3) R) := 3 * p^2 - 2 * p^3

private def ftau (z : Fin 4 → R) : Fin 4 → R :=
  let d := fcorr (fcorr (fcorr (fproj z))) * formI R
  ![d 1 1, d 0 1, d 0 2, d 2 2]

private theorem map_fproj (f : R →ₐ[ℂ] T) (z : Fin 4 → R) :
    f.toRingHom.mapMatrix (fproj z) = fproj (f ∘ z) := by
  unfold fproj
  rw [map_mul]
  congr 1
  · exact Matrix.ext (map_gram f.toRingHom z)
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [RingHom.mapMatrix_apply,formJ,halfF,fc]

private theorem map_ftau (f : R →ₐ[ℂ] T) (z : Fin 4 → R) :
    f ∘ ftau z = ftau (f ∘ z) := by
  have hi : f.toRingHom.mapMatrix (formI R) = formI T := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [RingHom.mapMatrix_apply,formI,map_ofNat]
  have hc (p : Matrix (Fin 3) (Fin 3) R) :
      f.toRingHom.mapMatrix (fcorr p) = fcorr (f.toRingHom.mapMatrix p) := by
    simp only [fcorr,map_sub,map_mul,map_pow,map_ofNat]
  have hm := show f.toRingHom.mapMatrix (fcorr (fcorr (fcorr (fproj z))) * formI R) =
      fcorr (fcorr (fcorr (fproj (f ∘ z)))) * formI T by
    rw [map_mul,hc,hc,hc,map_fproj,hi]
  have h (i j : Fin 3) := congrArg (fun p : Matrix (Fin 3) (Fin 3) T => p i j) hm
  funext i
  fin_cases i
  · exact h 1 1
  · exact h 0 1
  · exact h 0 2
  · exact h 2 2

private theorem map_src (q : S →ₐ[ℂ] R) (p : Binary) :
    q (subSrc p) = subBin (ftau (q ∘ zv)) (q ∘ wv) p := by
  change q (subBin (ftau zv) wv p) = _
  rw [map_subBin,map_ftau]

private theorem fixed_ground {d : Forms} {q : S →ₐ[ℂ] R} (hf : fixedAt d q)
    (i : Ix) : q (ground d i) ∈ (⊥ : Subalgebra ℂ R) :=
  hf _ (Algebra.subset_adjoin (.inl (.inl ⟨i,rfl⟩)))

private theorem fixed_lift {m : ℕ} {x : Fin m → R}
    (h : ∀ i, x i ∈ (⊥ : Subalgebra ℂ R)) :
    ∃ y : Fin m → ℂ, x = fc R ∘ y := by
  choose y hy using fun i => Algebra.mem_bot.mp (h i)
  exact ⟨y,funext fun i => (hy i).symm⟩

private theorem gen_range (q : S →ₐ[ℂ] R) (hs : Function.Surjective q)
    (U : Subalgebra ℂ R) (hu : ∀ i, q (sx i) ∈ U) : U = ⊤ := by
  apply top_unique
  intro x hx
  clear hx
  obtain ⟨p,rfl⟩ := hs x
  induction p using MvPolynomial.induction_on with
  | C c =>
    change q (algebraMap ℂ S c) ∈ U
    rw [q.commutes]
    exact U.algebraMap_mem _
  | add p r hp hr =>
    rw [map_add]
    exact U.add_mem hp hr
  | mul_X p i hp =>
    rw [map_mul]
    exact U.mul_mem hp (hu _)

private theorem f_norm (q : S →ₐ[ℂ] R) :
    norm3 (q ∘ src) = 1 + q u := by
  simp only [norm3, Function.comp_apply, u, map_sub, map_add, map_pow, map_mul, map_one]
  ring

end


section
variable {R : Type} [CommRing R] [Algebra ℂ R]

private theorem sx_recover :
    sx 7 = sx 0 * wv 0 + sx 1 * wv 1 - u * eta 0 ∧
    u * sx 8 = sx 2 * wv 0 - sx 0 * wv 1 - u * eta 1 ∧
    sx 9 = u * wv 0 + (1-u) * (sx 0 * eta 0 + sx 1 * eta 1) ∧
    sx 10 = u * wv 1 + (1-u) * (sx 2 * eta 0 - sx 0 * eta 1) := by
  have h : sx 0 ^ 2 + sx 1 * sx 2 = 1 + u := by
    change norm3 src = 1 + (norm3 src - 1)
    ring
  simp only [wv,eta,Matrix.cons_val_zero,Matrix.cons_val_one]
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination -(1-u) * sx 7 * h
  · linear_combination -(1-u) * u * sx 8 * h
  · linear_combination -(1-u) * sx 9 * h
  · linear_combination -(1-u) * sx 10 * h

private theorem open_range {d : Forms} {q : S →ₐ[ℂ] R} (hs : Function.Surjective q)
    (hf : fixedAt d q) (hu : q u ≠ 0) (U : Subalgebra ℂ R)
    (hw : ∀ i, q (wv i) ∈ U) (ht : ∀ i, q (src i) ∈ U) : U = ⊤ := by
  have hz (i) : q (zv i) ∈ U := (bot_le : (⊥ : Subalgebra ℂ R) ≤ U) (fixed_ground hf (iz i))
  have he (i) : q (eta i) ∈ U := (bot_le : (⊥ : Subalgebra ℂ R) ≤ U) (fixed_ground hf (ie i))
  have hp : q u ∈ U := (bot_le : (⊥ : Subalgebra ℂ R) ≤ U) (fixed_ground hf iu)
  have hh (x : S) (hx : q (u*x) ∈ U) : q x ∈ U := by
    obtain ⟨a,ha⟩ := Algebra.mem_bot.mp (show q u ∈ (⊥ : Subalgebra ℂ R) from fixed_ground hf iu)
    have hn : a ≠ 0 := fun h => hu (by rw [← ha,h,map_zero])
    rw [map_mul, ← ha, ← Algebra.smul_def] at hx
    simpa [smul_smul,hn] using U.toSubmodule.smul_mem a⁻¹ hx
  have hv (i : Fin 4) : q (![sx 3,sx 4,sx 5,sx 6] i) ∈ U := by
    apply hh
    have hh := hz i
    change q (gamma src i + u * ![sx 3,sx 4,sx 5,sx 6] i) ∈ U at hh
    rw [map_add] at hh
    have hg : q (gamma src i) ∈ U := by
      fin_cases i
      · exact (map_pow q (src 1) 2).symm ▸ U.pow_mem (ht 1) 2
      · exact (map_mul q (src 0) (src 1)).symm ▸ U.mul_mem (ht 0) (ht 1)
      · exact (map_mul q (src 0) (src 2)).symm ▸ U.mul_mem (ht 0) (ht 2)
      · exact (map_pow q (src 2) 2).symm ▸ U.pow_mem (ht 2) 2
    simpa using U.sub_mem hh hg
  apply gen_range q hs
  intro i
  fin_cases i
  · exact ht 0
  · exact ht 1
  · exact ht 2
  · exact hv 0
  · exact hv 1
  · exact hv 2
  · exact hv 3
  · change q (sx 7) ∈ U
    rw [sx_recover.1,map_sub,map_add,map_mul,map_mul,map_mul]
    exact U.sub_mem (U.add_mem (U.mul_mem (ht 0) (hw 0)) (U.mul_mem (ht 1) (hw 1)))
      (U.mul_mem hp (he 0))
  · apply hh
    change q (u * sx 8) ∈ U
    rw [sx_recover.2.1,map_sub,map_sub,map_mul,map_mul,map_mul]
    exact U.sub_mem (U.sub_mem (U.mul_mem (ht 2) (hw 0)) (U.mul_mem (ht 0) (hw 1)))
      (U.mul_mem hp (he 1))
  · change q (sx 9) ∈ U
    simp only [sx_recover.2.2.1,map_add,map_mul,map_sub,map_one]
    exact U.add_mem (U.mul_mem hp (hw 0)) (U.mul_mem (U.sub_mem U.one_mem hp)
      (U.add_mem (U.mul_mem (ht 0) (he 0)) (U.mul_mem (ht 1) (he 1))))
  · change q (sx 10) ∈ U
    simp only [sx_recover.2.2.2,map_add,map_mul,map_sub,map_one]
    exact U.add_mem (U.mul_mem hp (hw 1)) (U.mul_mem (U.sub_mem U.one_mem hp)
      (U.sub_mem (U.mul_mem (ht 2) (he 0)) (U.mul_mem (ht 0) (he 1))))


/- Away from u = 0 the two entries of W generate the fiber. -/
private theorem openFB {d : Forms} (h : Good d) (hd : ExactDiv d)
    (q : S →ₐ[ℂ] R) (hs : Function.Surjective q) (hf : fixedAt d q)
    (hu : q u ≠ 0) : FB R 112 := by
  obtain ⟨z,hz⟩ := fixed_lift (x := q ∘ zv) (fun i => fixed_ground hf (iz i))
  obtain ⟨l,hl⟩ := fixed_lift (x := q ∘ ell d) (fun i => fixed_ground hf (il i))
  obtain ⟨b,hb⟩ := Algebra.mem_bot.mp (show q u ∈ (⊥ : Subalgebra ℂ R) from fixed_ground hf iu)
  obtain ⟨c,hc⟩ := Algebra.mem_bot.mp (show q (jj d) ∈ (⊥ : Subalgebra ℂ R) from fixed_ground hf ij)
  let w := q ∘ wv
  let e : FP →ₐ[ℂ] R := MvPolynomial.aeval w
  let z' := ftau z
  let f := fun i => spe z' (d.F i)
  have hm (p : Binary) : e (spe z' p) = q (subSrc p) := by
    rw [map_src,hz]
    have ht : ftau (fc R ∘ z) = fc R ∘ ftau z :=
      (map_ftau (Algebra.ofId ℂ R) z).symm
    rw [ht]
    exact spe_ev _ _ _
  have ht (i) : q (src i) = algebraMap ℂ R (l i) + e (f i) := by
    have hi : q (src i - subSrc (d.F i)) = algebraMap ℂ R (l i) := congrFun hl i
    rw [map_sub] at hi
    unfold f
    rw [hm]
    exact sub_eq_iff_eq_add.mp hi
  have he : Function.Surjective e := by
    have hr : e.range = ⊤ := by
      apply open_range hs hf hu
      · intro i
        exact ⟨MvPolynomial.X i,MvPolynomial.aeval_X w i⟩
      · intro i
        rw [ht]
        exact e.range.add_mem (e.range.algebraMap_mem _) ⟨_,rfl⟩
    intro y
    exact (show y ∈ e.range by rw [hr]; trivial)
  let l' := -(MvPolynomial.C (2*l 0) * f 0 + MvPolynomial.C (l 1) * f 2 +
    MvPolynomial.C (l 2) * f 1)
  have hh (i) : (f i).IsHomogeneous 7 := (h.2.1 i).map _
  refine binary_bound e he (g := spe z' d.G) (h := norm3 f) (l := l') (h.1.map _)
    ?_ ?_ ?_ (b^8*c)
    (1+b-norm3 l) ?_ ?_
  · rw [norm3,pow_two]
    exact ((hh 0).mul (hh 0)).add ((hh 1).mul (hh 2))
  · exact ((((MvPolynomial.isHomogeneous_C _ _).mul (hh 0)).add
      ((MvPolynomial.isHomogeneous_C _ _).mul (hh 2))).add
      ((MvPolynomial.isHomogeneous_C _ _).mul (hh 1))).neg
  · intro w hw hw'
    rw [spe_C] at hw'
    simp only [norm3,map_add,map_mul,map_pow,f,spe_C]
    exact h.2.2.1 z' w hw hw'
  · rw [hm,hd.1,map_mul,map_pow,← hb,← hc,map_mul,map_pow]
  · have he := f_norm q
    simp only [norm3, Function.comp_apply,ht,← hb] at he
    simp only [norm3,l',map_add,map_neg,map_pow,map_mul,map_sub,map_ofNat,map_one,
      show ∀ a : ℂ, e (MvPolynomial.C a) = algebraMap ℂ R a from fun a => e.commutes a]
    linear_combination he

end


section
variable {R : Type} [CommRing R] [Algebra ℂ R]

/- At u = 0 use seven powers of x and eight powers of the transverse coordinate. -/
private def boxV (x y : R) := Submodule.span ℂ
  (Set.range fun i : Fin 7 × Fin 8 => x ^ i.1.val * y ^ i.2.val)

private theorem box_mem (x y : R) {i j : ℕ} (hi : i < 7) (hj : j < 8) :
    x ^ i * y ^ j ∈ boxV x y :=
  Submodule.subset_span ⟨(⟨i,hi⟩,⟨j,hj⟩),rfl⟩

private def actsOn (V : Submodule ℂ R) : Subalgebra ℂ R where
  carrier := {a | ∀ b ∈ V, a * b ∈ V}
  add_mem' := by
    intro a b ha hb c hc
    rw [add_mul]
    exact V.add_mem (ha _ hc) (hb _ hc)
  mul_mem' := by
    intro a b ha hb c hc
    rw [mul_assoc]
    exact ha _ (hb _ hc)
  zero_mem' := by intro a ha; simp
  one_mem' := by intro a ha; simpa
  algebraMap_mem' := by
    intro a b hb
    rw [← Algebra.smul_def]
    exact V.smul_mem _ hb

private theorem box_act {a x y : R}
    (h : ∀ i j : ℕ, i < 7 → j < 8 → a * (x ^ i * y ^ j) ∈ boxV x y) :
    a ∈ actsOn (boxV x y) := by
  intro b hb
  induction hb using Submodule.span_induction with
  | mem b hb => obtain ⟨⟨i,j⟩,rfl⟩ := hb; exact h _ _ i.isLt j.isLt
  | zero => simp
  | add b c _ _ hb hc =>
    rw [mul_add]
    exact (boxV x y).add_mem hb hc
  | smul r b _ hb =>
    rw [mul_smul_comm]
    exact (boxV x y).smul_mem _ hb

private theorem box_x {x : R} (y : R) (hx : x ^ 7 ∈ (⊥ : Subalgebra ℂ R)) :
    x ∈ actsOn (boxV x y) := by
  apply box_act
  intro i j hi hj
  rw [← mul_assoc, ← pow_succ']
  by_cases h : i+1 < 7
  · exact box_mem x y h hj
  rw [show i+1 = 7 by omega]
  exact (show x ^ 7 ∈ actsOn (boxV x y) from (bot_le : (⊥ : Subalgebra ℂ R) ≤ _) hx) _ (by
    simpa using box_mem x y (by decide : 0 < 7) hj)

private theorem from_box {x y : R} (hx : x ^ 7 ∈ (⊥ : Subalgebra ℂ R))
    (hy : y ^ 8 ∈ boxV x y)
    (hg : ∀ U : Subalgebra ℂ R, x ∈ U → y ∈ U → U = ⊤) : FB R 56 := by
  have h := box_x y hx
  have h' : y ∈ actsOn (boxV x y) := by
    apply box_act
    intro i j hi hj
    rw [mul_left_comm, ← pow_succ']
    by_cases h0 : j+1 < 8
    · exact box_mem x y hi h0
    rw [show j+1 = 8 by omega]
    exact ((actsOn (boxV x y)).pow_mem h i) _ hy
  have he := hg _ h h'
  have ht : boxV x y = ⊤ := by
    apply top_unique
    intro a ha
    have hm : a ∈ actsOn (boxV x y) := by rw [he]; trivial
    have h1 : (1:R) ∈ boxV x y := by simpa using box_mem x y (by decide : 0 < 7) (by decide : 0 < 8)
    simpa using hm _ h1
  let f := Fintype.linearCombination ℂ (fun i : Fin 7 × Fin 8 => x ^ i.1.val * y ^ i.2.val)
  have hs : Function.Surjective f := by
    rw [← LinearMap.range_eq_top,Fintype.range_linearCombination]
    exact ht
  exact ⟨Module.Finite.of_surjective f hs, (LinearMap.finrank_le_finrank_of_surjective hs).trans
    (by simp)⟩

private theorem fscale (p : FP) {k : ℕ} (hp : p.IsHomogeneous k)
    (w : Fin 2 → ℂ) (x : R) :
    MvPolynomial.aeval (fun i => fc R (w i) * x) p =
      fc R (MvPolynomial.aeval w p) * x ^ k := by
  have hm : p ∈ FH k := hp
  rw [FH,MvPolynomial.homogeneousSubmodule_eq_finsupp_supported] at hm
  rw [p.as_sum, map_sum, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd' : d.degree = k := AddMonoidAlgebra.mem_supported.mp hm hd
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hd'
  rw [MvPolynomial.aeval_monomial,MvPolynomial.aeval_monomial,
    Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp),
    Fin.prod_univ_two,Fin.prod_univ_two,← hd',pow_add]
  simp only [map_mul,map_pow,mul_pow,fc,show ∀ c : ℂ, algebraMap ℂ ℂ c = c from fun _ => rfl]
  ring

private theorem good_bin (d : Forms) (h : Good d) (t : Fin 3 → ℂ) (hn : norm3 t = 1)
    (w : Fin 2 → R) :
    subBin (fc R ∘ gamma t) w d.G =
      (fc R (t 2) * w 0 - fc R (t 0) * w 1)^8 := by
  have hg : spe (gamma t) d.G =
      (MvPolynomial.C (t 2) * MvPolynomial.X 0 - MvPolynomial.C (t 0) * MvPolynomial.X 1)^8 := by
    apply MvPolynomial.funext
    intro x
    rw [← MvPolynomial.aeval_eq_eval, spe_C, (h.2.2.2 _ _ hn).1]
    simp [beta]
  rw [← spe_ev, hg]
  simp [fc]

end


section
variable {R : Type} [CommRing R] [Algebra ℂ R]

private theorem norm_fc (t : Fin 3 → ℂ) :
    norm3 (fc R ∘ t) = fc R (norm3 t) := by
  simp [norm3]

private theorem gamma_fc (t : Fin 3 → ℂ) :
    gamma (fc R ∘ t) = fc R ∘ gamma t := by
  funext i
  fin_cases i <;> simp [gamma]

omit [Algebra ℂ R] in
private theorem gram_g {t : Fin 3 → R} (hn : norm3 t = 1) (i j) :
    gram (gamma t) i j = t i * t j := by
  have hw : gamma t 1 * gamma t 2 + gamma t 0 * gamma t 3 = t 1 * t 2 := by
    change t 0 * t 1 * (t 0 * t 2) + t 1 ^ 2 * t 2 ^ 2 = t 1 * t 2
    unfold norm3 at hn
    linear_combination (t 1 * t 2) * hn
  have hc : 1 - t 1 * t 2 = t 0 ^ 2 := by
    unfold norm3 at hn
    linear_combination -hn
  simp only [gram,hw,hc]
  fin_cases i <;> fin_cases j <;> simp [gamma] <;> ring

private def dualF (t : Fin 3 → R) : Fin 3 → R :=
  ![t 0,halfF R * t 2,halfF R * t 1]

private theorem dual_eq (t : Fin 3 → R) :
    ∑ i, t i * dualF t i = norm3 t := by
  simp [dualF,norm3,Fin.sum_univ_three]
  linear_combination t 1 * t 2 * (halfF_mul (R := R))

private theorem proj_g {t : Fin 3 → R} (hn : norm3 t = 1) (i j) :
    fproj (gamma t) i j = t i * dualF t j := by
  rw [fproj,Matrix.mul_apply]
  fin_cases j <;> simp [dualF,formJ,gram_g hn,Fin.sum_univ_three] <;> ring

private theorem tau_g {t : Fin 3 → R} (hn : norm3 t = 1) :
    ftau (gamma t) = gamma t := by
  let p := fproj (gamma t)
  have he : p * p = p := by
    ext i j
    simp only [p,Matrix.mul_apply,proj_g hn]
    calc
      _ = (t i * dualF t j) * (∑ k, t k * dualF t k) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun k _ => by ring)
      _ = _ := by rw [dual_eq,hn,mul_one]
  have hc : fcorr p = p := by
    rw [fcorr,pow_succ,pow_one,he,pow_succ,pow_succ,pow_one,he,he]
    noncomm_ring
  have hi : p * formI R = gram (gamma t) := by
    have h : formJ R * formI R = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [formJ,formI,Matrix.mul_apply,Fin.sum_univ_three,
          mul_comm (halfF R),halfF_mul]
    exact (Matrix.mul_assoc _ _ _).trans (by rw [h,Matrix.mul_one])
  unfold ftau
  change (let d := fcorr (fcorr (fcorr p)) * formI R; ![d 1 1,d 0 1,d 0 2,d 2 2]) = _
  rw [hc,hc,hc,hi]
  rfl

private theorem zero_data {q : S →ₐ[ℂ] R} (hu : q u = 0) :
    norm3 (q ∘ src) = 1 ∧ q ∘ zv = gamma (q ∘ src) := by
  refine ⟨by rw [f_norm,hu,add_zero],?_⟩
  funext i
  change q (gamma src i + u * ![sx 3,sx 4,sx 5,sx 6] i) = _
  rw [map_add,map_mul,hu,zero_mul,add_zero]
  fin_cases i <;> simp [gamma]

end


section
variable {R : Type} [CommRing R] [Algebra ℂ R]

private theorem fb_triv [Subsingleton R] (n : ℕ) : FB R n := by
  exact ⟨by infer_instance,by rw [Module.finrank_zero_of_subsingleton]; exact Nat.zero_le _⟩

private theorem fb_pair (x : R) (a : ℂ) (ha : a ≠ 0) (hx : x^2 = fc R (a^2))
    (h : ∀ b : ℂ, b ≠ 0 → FB (R ⧸ Ideal.span ({x - fc R b} : Set R)) 56) : FB R 112 := by
  let I (b : ℂ) := Ideal.span ({x - fc R b} : Set R)
  let q (b : ℂ) := Ideal.Quotient.mkₐ ℂ (I b)
  let f := (q a).toLinearMap.prod (q (-a)).toLinearMap
  have hi : Function.Injective f := by
    refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
    intro y hy
    have he (b : ℂ) (hz : q b y = 0) (hb : x^2 = fc R (b^2)) :
        (x + fc R b) * y = 0 := by
      obtain ⟨z,hz'⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz :
        y ∈ Ideal.span ({x - fc R b} : Set R))
      rw [hz', ← mul_assoc, ← sq_sub_sq, hb, map_pow, sub_self, zero_mul]
    have hp := he a (congrArg Prod.fst hy) hx
    have hm := he (-a) (congrArg Prod.snd hy) (by simpa using hx)
    rw [map_neg] at hm
    apply (IsUnit.map (fc R) (isUnit_iff_ne_zero.mpr (show 2*a ≠ 0 by exact mul_ne_zero (by norm_num) ha))).mul_right_cancel
    rw [zero_mul,map_mul,map_ofNat]
    linear_combination hp - hm
  have h1 := h a ha
  have h2 := h (-a) (neg_ne_zero.mpr ha)
  have := h1.1
  have := h2.1
  refine ⟨Module.Finite.of_injective f hi,(LinearMap.finrank_le_finrank_of_injective hi).trans ?_⟩
  rw [Module.finrank_prod]
  exact Nat.add_le_add h1.2 h2.2

private theorem const_mul {x : R} {a : ℂ} (ha : a ≠ 0)
    (hh : fc R a * x ∈ (⊥ : Subalgebra ℂ R)) : x ∈ (⊥ : Subalgebra ℂ R) := by
  have := (⊥ : Subalgebra ℂ R).mul_mem ((⊥ : Subalgebra ℂ R).algebraMap_mem a⁻¹) hh
  simpa only [fc,← mul_assoc,← map_mul,inv_mul_cancel₀ ha,map_one,one_mul] using this

/- Split the two signs by one nonzero diagonal entry of the Gram matrix. -/
private theorem split_fiber {d : Forms}
    (q : S →ₐ[ℂ] R) (hs : Function.Surjective q) (hf : fixedAt d q) (hu : q u = 0)
    (h : ∀ (T : Type) [CommRing T] [Algebra ℂ T] [Nontrivial T]
      (r : S →ₐ[ℂ] T), Function.Surjective r → fixedAt d r → r u = 0 →
      (∀ i, r (src i) ∈ (⊥ : Subalgebra ℂ T)) → FB T 56) : FB R 112 := by
  rcases subsingleton_or_nontrivial R with he|he
  · exact fb_triv _
  obtain ⟨hn,hz⟩ := zero_data hu
  have hg (i j) : q (src i) * q (src j) ∈ (⊥ : Subalgebra ℂ R) := by
    obtain ⟨z,hz'⟩ := fixed_lift (x := q ∘ zv) (fun i => fixed_ground hf (iz i))
    rw [← show gram (gamma (q ∘ src)) i j = q (src i) * q (src j) from gram_g hn _ _,
      ← hz,hz', ← map_gram (fc R)]
    exact (⊥ : Subalgebra ℂ R).algebraMap_mem _
  obtain ⟨i,hi⟩ : ∃ i, q (src i) ^ 2 ≠ 0 := by
    by_contra! he
    have hn' : q (src 0)^2 + q (src 1) * q (src 2) = 1 := hn
    rw [he,zero_add] at hn'
    have he' := congrArg (fun x : R => x^2) hn'
    simp [mul_pow,he] at he'
  obtain ⟨c,hc⟩ := Algebra.mem_bot.mp (hg i i)
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq c (by decide : 0 < 2)
  have hsq : q (src i)^2 = fc R (a^2) := by rw [ha,hc,pow_two]
  have ha' : a ≠ 0 := by intro e; apply hi; rw [hsq,e]; simp
  apply fb_pair (q (src i)) a ha' hsq
  intro b hb
  let I := Ideal.span ({q (src i) - fc R b} : Set R)
  let T := R ⧸ I
  rcases subsingleton_or_nontrivial T with he|he
  · exact fb_triv _
  let f := Ideal.Quotient.mkₐ ℂ I
  have hm {x : R} (hx : x ∈ (⊥ : Subalgebra ℂ R)) :
      f x ∈ (⊥ : Subalgebra ℂ T) := by
    obtain ⟨z,rfl⟩ := Algebra.mem_bot.mp hx
    rw [f.commutes]
    exact (⊥ : Subalgebra ℂ T).algebraMap_mem _
  refine h T (f.comp q) ((Ideal.Quotient.mkₐ_surjective ℂ I).comp hs)
    (fun x hx => hm (hf x hx)) (by simp [hu]) ?_
  intro j
  have hh := hm (hg i j)
  have ht : f (q (src i)) = f (fc R b) :=
    Ideal.Quotient.eq.mpr (Ideal.subset_span (by simp))
  rw [map_mul,ht,show f (fc R b) = fc T b from f.commutes b] at hh
  exact const_mul hb hh

end


section
variable {R : Type} [CommRing R] [Algebra ℂ R]

private def linX (a b : R) : R[X] := C a + X * C b

omit [Algebra ℂ R] in
private theorem cf_zero (p q : R[X]) :
    (p*q).coeff 0 = p.coeff 0 * q.coeff 0 := by
  simp only [coeff_zero_eq_eval_zero,eval_mul]

omit [Algebra ℂ R] in
private theorem cf_one (p q : R[X]) :
    (p*q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  rw [coeff_mul, show Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0,1),(1,0)} by decide]
  simp

omit [Algebra ℂ R] in
private theorem lin_zero (a b : R) : (linX a b).coeff 0 = a := by
  simp [linX]

omit [Algebra ℂ R] in
private theorem lin_one (a b : R) : (linX a b).coeff 1 = b := by
  simp [linX]

private def constantF : R →ₐ[ℂ] R[X] := IsScalarTower.toAlgHom ℂ R R[X]
private def originF : R[X] →ₐ[ℂ] R := (Polynomial.aeval (0 : R)).restrictScalars ℂ

private theorem cf_origin (p : R[X]) : p.coeff 0 = originF p := by
  rw [coeff_zero_eq_eval_zero]
  rfl

private theorem const_eq (a : R) : constantF a = C a := rfl

private theorem cf_scalar (a : ℂ) : fc R[X] a = C (fc R a) :=
  (constantF.commutes a).symm

private def cutI (R : Type) [CommRing R] : Ideal R[X] := Ideal.span {X^9}

private def cut : R[X] →ₐ[ℂ] R[X] ⧸ cutI R := Ideal.Quotient.mkₐ ℂ _

private theorem cut_eq (p q : R[X]) : cut p = cut q ↔ X^9 ∣ p-q :=
  Ideal.Quotient.eq.trans Ideal.mem_span_singleton

private theorem cf_cut {p q : R[X]} (he : cut p = cut q) {k : ℕ} (hk : k < 9) :
    p.coeff k = q.coeff k := by
  have := X_pow_dvd_iff.mp ((cut_eq p q).mp he) _ hk
  rwa [coeff_sub, sub_eq_zero] at this

private theorem cut_solve {u : R[X]} (hu : u.coeff 0 = 0) (hu' : u.coeff 1 = 1)
    (p : R[X]) (hp : p.coeff 0 = 0) :
    ∃ v : R[X], v.coeff 0 = p.coeff 1 ∧ cut (u*v) = cut p := by
  obtain ⟨d,hd⟩ := X_dvd_iff.mpr hu
  obtain ⟨q,hq⟩ := X_dvd_iff.mpr hp
  have hd0 : d.coeff 0 = 1 := by simpa [hd,cf_one] using hu'
  obtain ⟨b,hb⟩ := X_dvd_iff.mpr (show (1-d).coeff 0 = 0 by simp [hd0])
  have hi : cut (1-d)^9 = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr
      (show X^9 ∣ (1-d)^9 by rw [hb,mul_pow]; exact dvd_mul_right _ _))
  let s := ∑ i ∈ Finset.range 9, cut (1-d) ^ i
  have he : cut d * s = 1 := by
    have hh := geom_sum_mul (cut (1-d)) 9
    change s * (cut (1-d) - 1) = _ at hh
    rw [hi,map_sub,map_one] at hh
    linear_combination -hh
  obtain ⟨v,hv⟩ := Ideal.Quotient.mkₐ_surjective ℂ (cutI R) (s * cut q)
  have h : cut (u*v) = cut p := by
    rw [hd,hq,map_mul,map_mul,map_mul,show cut v = _ from hv]
    rw [mul_assoc,← mul_assoc (cut d),he,one_mul]
  refine ⟨v,?_,h⟩
  simpa [cf_one,hu,hu'] using cf_cut h (by decide : 1 < 9)

end


section
variable {R : Type} [CommRing R] [Algebra ℂ R]

private def axis {R : Type} (t : Fin 3 → R) : Fin 2 → R := ![t 0,t 2]
private def transF {R : Type} [Neg R] (t : Fin 3 → R) : Fin 2 → R := ![t 1,-t 0]

private theorem at_axis {d : Forms} (h : Good d)
    {t : Fin 3 → ℂ} (hn : norm3 t = 1) :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ i, subBin (gamma t) (axis t) (d.F i) = a * t i := by
  have hw : axis t ≠ 0 := by
    intro he
    have h0 : t 0 = 0 := congrFun he 0
    have h2 : t 2 = 0 := congrFun he 1
    simp [norm3,h0,h2] at hn
  have hb : beta t (axis t) = 0 := by
    change t 2 * t 0 - t 0 * t 2 = 0
    ring
  obtain ⟨hg,hf⟩ := h.2.2.2 t (axis t) hn
  obtain ⟨a,ha⟩ := hf hb
  refine ⟨a,?_,ha⟩
  intro hz
  apply h.2.2.1 _ _ hw (hg.trans (by simp [hb]))
  simp [norm3,ha,hz]

private theorem pow_x {d : Forms} (h : Good d)
    {q : S →ₐ[ℂ] R} (hf : fixedAt d q) (hu : q u = 0)
    {t : Fin 3 → ℂ} (hn : norm3 t = 1) (ht : q ∘ src = fc R ∘ t) :
    q (sx 7) ^ 7 ∈ (⊥ : Subalgebra ℂ R) := by
  obtain ⟨a,ha,hfa⟩ := at_axis h hn
  have hw : q ∘ wv = fun i => fc R (axis t i) * q (sx 7) := by
    have h0 : q (sx 0) = fc R (t 0) := congrFun ht 0
    have h2 : q (sx 2) = fc R (t 2) := congrFun ht 2
    funext i
    fin_cases i <;> simp [wv,hu,h0,h2,axis]
  obtain ⟨i,hi⟩ : ∃ i, t i ≠ 0 := by
    by_contra! he
    simp [norm3,he] at hn
  apply const_mul (mul_ne_zero ha hi)
  have he : q (subSrc (d.F i)) ∈ (⊥ : Subalgebra ℂ R) := by
    have hi : q (src i) = fc R (t i) := congrFun ht i
    have hf' : q (src i - subSrc (d.F i)) ∈ (⊥ : Subalgebra ℂ R) := fixed_ground hf (il i)
    rw [map_sub,hi] at hf'
    simpa using (⊥ : Subalgebra ℂ R).sub_mem ((⊥ : Subalgebra ℂ R).algebraMap_mem (t i)) hf'
  rw [map_src,(zero_data hu).2,tau_g (zero_data hu).1,ht,gamma_fc,hw,← spe_ev,
      fscale (spe (gamma t) (d.F i)) ((h.2.1 i).map _) (axis t) (q (sx 7)),
      spe_C,hfa] at he
  exact he

end


section
variable {R : Type} [CommRing R] [Algebra ℂ R]

private def polySub (U : Subalgebra ℂ R) : Subalgebra ℂ R[X] where
  carrier := {p | ∀ n, p.coeff n ∈ U}
  add_mem' := by
    intro a b ha hb n
    rw [coeff_add]
    exact U.add_mem (ha n) (hb n)
  mul_mem' := by
    intro a b ha hb n
    rw [coeff_mul]
    exact U.sum_mem fun i _ => U.mul_mem (ha _) (hb _)
  one_mem' := by
    intro n
    rw [coeff_one]
    split <;> simp
  zero_mem' := by intro n; simp
  algebraMap_mem' := by
    intro c n
    rw [show algebraMap ℂ R[X] c = C (fc R c) from cf_scalar c,coeff_C]
    split
    · exact U.algebraMap_mem _
    · exact U.zero_mem

private theorem lin_mem {U : Subalgebra ℂ R} {a b : R} (ha : a ∈ U) (hb : b ∈ U) :
    linX a b ∈ polySub U := by
  intro n
  cases n with
  | zero => rwa [lin_zero]
  | succ n =>
    rw [linX,coeff_add,coeff_X_mul,coeff_C,coeff_C]
    split <;> split <;> simp_all

private theorem tau_mem {U : Subalgebra ℂ R} {z : Fin 4 → R} (hz : ∀ i, z i ∈ U)
    (i : Fin 4) : ftau z i ∈ U := by
  let z' := fun j => (⟨z j,hz j⟩ : U)
  have h : ftau z i = U.val (ftau z' i) := (congrFun (map_ftau U.val z') i).symm
  exact h.symm ▸ (ftau z' i).property

private theorem bin_mem {U : Subalgebra ℂ R} {z : Fin 4 → R} {w : Fin 2 → R}
    (hz : ∀ i, z i ∈ U) (hw : ∀ i, w i ∈ U)
    (p : Binary) : subBin z w p ∈ U := by
  let z' := fun j => (⟨z j,hz j⟩ : U)
  let w' := fun j => (⟨w j,hw j⟩ : U)
  have h : subBin z w p = U.val (subBin z' w' p) := (map_subBin U.val z' w' p).symm
  rw [h]
  exact (subBin z' w' p).property

/- Varying the coefficients costs one power of X. In degree eight this leaves
   at most seven powers of the transverse coordinate. -/
private theorem diff_box {x y : R} (hx : x ^ 7 ∈ (⊥ : Subalgebra ℂ R))
    (z : Fin 4 → R[X]) (hz : ∀ i, z i ∈ polySub (⊥ : Subalgebra ℂ R))
    (w : Fin 2 → R[X])
    (hw : ∀ i, ∃ a b : R, a ∈ (⊥ : Subalgebra ℂ R) ∧ b ∈ (⊥ : Subalgebra ℂ R) ∧
      w i = linX (a*x) (b*y))
    (p : Binary) (k j : ℕ) (hk : k+j ≤ 8) :
    y^j * ((subBin z w p - subBin (constantF ∘ originF ∘ z) w p).coeff k) ∈ boxV x y := by
  let D (p : Binary) := subBin z w p - subBin (constantF ∘ originF ∘ z) w p
  change y^j * (D p).coeff k ∈ _
  induction p using MvPolynomial.induction_on generalizing k j with
  | C c =>
    have hz' : ∀ i, (constantF ∘ originF ∘ z) i ∈ polySub (⊥ : Subalgebra ℂ R) := by
      intro i
      have h : originF (z i) ∈ (⊥ : Subalgebra ℂ R) := by rw [← cf_origin]; exact hz i 0
      simpa [linX,const_eq] using lin_mem h (show (0 : R) ∈ (⊥ : Subalgebra ℂ R) from zero_mem _)
    let w' := fun _ : Fin 2 => (0 : R[X])
    have hw' : ∀ i, w' i ∈ polySub (⊥ : Subalgebra ℂ R) := fun _ => zero_mem _
    have h0 : (D (MvPolynomial.C c)).coeff 0 = 0 := by
      have ho : originF ∘ constantF ∘ originF ∘ z = originF ∘ z := by
        funext i
        simp only [Function.comp_apply, const_eq, ← cf_origin,coeff_C_zero]
      unfold D
      rw [cf_origin,map_sub,map_subBin,map_subBin,ho,sub_self]
    cases k with
    | zero => simp [h0]
    | succ k =>
      have hm : (D (MvPolynomial.C c)).coeff (k+1) ∈ (⊥ : Subalgebra ℂ R) := by
        have hm' := (polySub (⊥ : Subalgebra ℂ R)).sub_mem
          (bin_mem hz hw' (MvPolynomial.C c)) (bin_mem hz' hw' (MvPolynomial.C c))
        simpa only [D,subBin,MvPolynomial.eval₂Hom_C] using hm' (k+1)
      rw [mul_comm]
      exact ((bot_le : (⊥ : Subalgebra ℂ R) ≤ actsOn (boxV x y)) hm) _
        (by simpa using box_mem x y (by decide : 0 < 7) (by omega : j < 8))
  | add p r hp hr =>
    have he : D (p+r) = D p + D r := by unfold D; rw [map_add,map_add]; ring
    rw [he,coeff_add,mul_add]
    exact (boxV x y).add_mem (hp _ _ hk) (hr _ _ hk)
  | mul_X p i hp =>
    obtain ⟨a,b,ha,hb,he⟩ := hw i
    have he' : D (p * MvPolynomial.X i) =
        D p * C (a*x) + X * (D p * C (b*y)) := by
      simp only [D,subBin,map_mul,MvPolynomial.eval₂Hom_X',he,linX]
      ring
    rw [he',coeff_add,mul_add]
    apply (boxV x y).add_mem
    · rw [coeff_mul_C,← mul_assoc,mul_comm _ (a*x)]
      exact ((actsOn (boxV x y)).mul_mem
        ((bot_le : (⊥ : Subalgebra ℂ R) ≤ actsOn (boxV x y)) ha) (box_x y hx)) _ (hp _ _ hk)
    · cases k with
      | zero => simp
      | succ k =>
        rw [coeff_X_mul,coeff_mul_C]
        convert ((bot_le : (⊥ : Subalgebra ℂ R) ≤ actsOn (boxV x y)) hb) _
          (hp k (j+1) (by omega)) using 1
        ring

end


section
variable {R : Type} [CommRing R] [Algebra ℂ R]

private def dNorm (t c : Fin 3 → R) := 2 * t 0 * c 0 + t 1 * c 2 + t 2 * c 1

private def dGam (t c : Fin 3 → R) : Fin 4 → R :=
  ![2*t 1*c 1,t 0*c 1+t 1*c 0,t 0*c 2+t 2*c 0,2*t 2*c 2]

private def liftT (t c : Fin 3 → R) : Fin 3 → R[X] := fun i => linX (t i) (c i)

omit [Algebra ℂ R] in
private theorem cf_norm {t c : Fin 3 → R} (hn : norm3 t = 1) (hc : dNorm t c = 1) :
    (norm3 (liftT t c)-1).coeff 0 = 0 ∧ (norm3 (liftT t c)-1).coeff 1 = 1 := by
  simp only [norm3,liftT,pow_two,coeff_sub,coeff_add,cf_zero,cf_one,lin_zero,lin_one,
    coeff_one]
  unfold dNorm at hc
  unfold norm3 at hn
  constructor
  · simp; linear_combination hn
  · simp; linear_combination hc

omit [Algebra ℂ R] in
private theorem cf_gam (t c : Fin 3 → R) (i : Fin 4) :
    (gamma (liftT t c) i).coeff 0 = gamma t i ∧
    (gamma (liftT t c) i).coeff 1 = dGam t c i := by
  fin_cases i <;> simp [gamma,dGam,liftT,pow_two,cf_one,lin_zero,lin_one] <;> ring

private def zLine (t : Fin 3 → R) (z : Fin 4 → R) : Fin 4 → R[X] :=
  fun i => linX (gamma t i) (z i)

private def wLine (t : Fin 3 → R) (x y : R) : Fin 2 → R[X] :=
  fun i => linX (axis t i * x) (transF t i * y)

private def vsrc : Fin 4 → S := ![sx 3,sx 4,sx 5,sx 6]

private def wDelta (t c : Fin 3 → R) (x y a b : R) : Fin 2 → R :=
  ![c 0*x+t 1*y-t 0*x+a,c 2*x-t 0*y-t 2*x+b]

private def crossF (t : Fin 3 → R) (w : Fin 2 → R) := t 2*w 0-t 0*w 1

private def moveX (t : Fin 3 → R) (w : Fin 2 → R) := -(t 0*w 0+t 1*w 1)

private theorem solve_z {t c : Fin 3 → R} (hn : norm3 t = 1) (hc : dNorm t c = 1)
    (v : Fin 4 → R) :
    ∃ V : Fin 4 → R[X], (∀ i, (V i).coeff 0 = v i) ∧
      ∀ i, cut (gamma (liftT t c) i + (norm3 (liftT t c)-1)*V i) =
        cut (zLine t (dGam t c + v) i) := by
  obtain ⟨h0,h1⟩ := cf_norm hn hc
  choose V hev he using fun i => cut_solve h0 h1
    (zLine t (dGam t c + v) i - gamma (liftT t c) i)
    (by rw [coeff_sub,(cf_gam t c i).1,zLine,lin_zero,sub_self])
  refine ⟨V,fun i => ?_,fun i => ?_⟩
  · rw [hev,coeff_sub,(cf_gam t c i).2,zLine,lin_one,Pi.add_apply,add_sub_cancel_left]
  · rw [map_add,he,map_sub,add_sub_cancel]


private def wStart (t : Fin 3 → R) (u x y : R) : Fin 2 → R :=
  ![(1-u)*(t 0*x+t 1*(u*y)),(1-u)*(t 2*x-t 0*(u*y))]

private theorem solve_w {t c : Fin 3 → R} (hn : norm3 t = 1) (hc : dNorm t c = 1)
    (x y a b : R) :
    let w := wDelta t c x y a b
    let u := norm3 (liftT t c)-1
    ∃ A : Fin 2 → R[X], (∀ i, (A i).coeff 0 = ![a,b] i) ∧
      ∀ i, cut (wStart (liftT t c) u (linX x (moveX t w)) (C y) i + u*A i) =
        cut (wLine t x (crossF t w) i) := by
  intro w u
  let p := wStart (liftT t c) u (linX x (moveX t w)) (C y)
  let l := wLine t x (crossF t w)
  have h0 : u.coeff 0 = 0 := (cf_norm hn hc).1
  have h1 : u.coeff 1 = 1 := (cf_norm hn hc).2
  have he (i) : (l i - p i).coeff 0 = 0 := by
    fin_cases i <;> simp [l,p,wLine,axis,wStart,liftT,lin_zero,h0]
  have he' (i) : (l i - p i).coeff 1 = ![a,b] i := by
    unfold norm3 at hn
    fin_cases i <;>
      simp [l,p,wLine,transF,wStart,liftT,lin_zero,lin_one,cf_one,h0,h1,moveX,crossF,coeff_one]
    · dsimp [w,wDelta]
      linear_combination (c 0*x+t 1*y-t 0*x+a) * hn
    · dsimp [w,wDelta]
      linear_combination (c 2*x-t 0*y-t 2*x+b) * hn
  choose A hA heq using fun i => cut_solve h0 h1 (l i - p i) (he i)
  refine ⟨A,fun i => (hA i).trans (he' i),fun i => ?_⟩
  change cut (p i + u*A i) = cut (l i)
  rw [map_add,heq,map_sub,add_sub_cancel]


private def xiF (q : S →ₐ[ℂ] R) (t c : Fin 3 → R) : R :=
  crossF t (wDelta t c (q (sx 7)) (q (sx 8)) (q (sx 9)) (q (sx 10)))

/- Lift a point of the full fiber to a polynomial path. The prescribed
   coordinates for z and W need only hold modulo X^9. -/
private theorem make_arc (q : S →ₐ[ℂ] R)
    {t c : Fin 3 → R} (ht : q ∘ src = t) (hn : norm3 t = 1) (hc : dNorm t c = 1) :
    ∃ e : S →ₐ[ℂ] R[X],
      (∀ p, (e p).coeff 0 = q p) ∧
      e ∘ src = liftT t c ∧
      (e u).coeff 1 = 1 ∧
      cut ∘ e ∘ zv = cut ∘ zLine t (dGam t c + q ∘ vsrc) ∧
      cut ∘ e ∘ wv = cut ∘ wLine t (q (sx 7)) (xiF q t c) := by
  let x := q (sx 7)
  let y := q (sx 8)
  let a := q (sx 9)
  let b := q (sx 10)
  let w := wDelta t c x y a b
  let r := liftT t c
  let s := linX x (moveX t w)
  obtain ⟨V,hv,hz⟩ := solve_z hn hc (q ∘ vsrc)
  obtain ⟨A,ha,hw⟩ := solve_w hn hc x y a b
  let v : Fin 11 → R[X] :=
    ![r 0,r 1,r 2,V 0,V 1,V 2,V 3,s,C y,A 0,A 1]
  let e : S →ₐ[ℂ] R[X] := MvPolynomial.aeval v
  have ex (i : Fin 11) : e (sx i) = v i := MvPolynomial.aeval_X v i
  have er : e ∘ src = r := by
    funext i
    fin_cases i <;> simp [src,ex,v]
  have ev : e ∘ vsrc = V := by
    funext i
    fin_cases i <;> simp [vsrc,ex,v]
  have es : e u = norm3 r - 1 := by
    rw [← er]
    simp [u,norm3]
  have hγ : e ∘ gamma src = gamma r := by
    rw [← er]
    funext i
    fin_cases i <;> simp [gamma]
  refine ⟨e,?_,er,by rw [es]; exact (cf_norm hn hc).2,?_,?_⟩
  · have h : originF.comp e = q := by
      apply MvPolynomial.algHom_ext
      intro i
      change originF (e (sx i)) = q (sx i)
      rw [← cf_origin,ex]
      fin_cases i
      · exact (lin_zero _ _).trans (congrFun ht 0).symm
      · exact (lin_zero _ _).trans (congrFun ht 1).symm
      · exact (lin_zero _ _).trans (congrFun ht 2).symm
      · exact hv 0
      · exact hv 1
      · exact hv 2
      · exact hv 3
      · exact lin_zero x _
      · exact coeff_C_zero
      · exact ha 0
      · exact ha 1
    intro p
    rw [cf_origin]
    exact DFunLike.congr_fun h p
  · funext i
    change cut (e (gamma src i + u * vsrc i)) = _
    rw [map_add,map_mul,es,show e (vsrc i) = V i from congrFun ev i,
      show e (gamma src i) = gamma r i from congrFun hγ i]
    exact hz i
  · funext i
    fin_cases i
    · change cut (e ((1-u) * (sx 0*sx 7+sx 1*(u*sx 8)) + u*sx 9)) = _
      simp only [map_add e,map_mul e,map_sub e,map_one e,ex,es]
      exact hw 0
    · change cut (e ((1-u) * (sx 2*sx 7-sx 0*(u*sx 8)) + u*sx 10)) = _
      simp only [map_add e,map_mul e,map_sub e,map_one e,ex,es]
      exact hw 1

end


section
variable {R : Type} [CommRing R] [Algebra ℂ R]

private def mdF (t : Fin 3 → R) (D : Fin 3 → Fin 3 → R) (i k j l : Fin 3) : R :=
  D i j * (t k*t l) + t i*t j * D k l - (D i l * (t k*t j) + t i*t l * D k j)

private def colF (t : Fin 3 → R) (D : Fin 3 → Fin 3 → R) (i : Fin 3) : R :=
  t 0 * D i 0 + halfF R * (t 1*D i 2 + t 2*D i 1)

/- Contract the first derivatives of the minors against the norm pairing. -/
private theorem contractF {t : Fin 3 → R} (hn : norm3 t = 1)
    {D : Fin 3 → Fin 3 → R} (hs : ∀ i j, D i j = D j i) (htr : D 0 0 + D 1 2 = 0)
    (hm : ∀ i k j l, mdF t D i k j l ∈ (⊥ : Subalgebra ℂ R)) (i j : Fin 3) :
    D i j - colF t D i*t j - t i*colF t D j ∈ (⊥ : Subalgebra ℂ R) := by
  let U := (⊥ : Subalgebra ℂ R)
  have hh : halfF R ∈ U := U.algebraMap_mem _
  have h := U.add_mem (hm i 0 j 0) (U.mul_mem hh (U.add_mem (hm i 1 j 2) (hm i 2 j 1)))
  convert h using 1
  unfold colF mdF
  rw [hs 2 1, hs 0 j, hs 1 j, hs 2 j]
  unfold norm3 at hn
  linear_combination -D i j * hn - (t i*t j)*htr -
    (D i j * t 1*t 2 + t i*t j*D 1 2) * (halfF_mul (R := R))

private def extractD (D : Fin 3 → Fin 3 → R) : Fin 4 → R :=
  ![D 1 1,D 0 1,D 0 2,D 2 2]

private theorem adjustF {t : Fin 3 → R} (hn : norm3 t = 1)
    (ht : ∀ i, t i ∈ (⊥ : Subalgebra ℂ R)) {v : Fin 4 → R}
    {c : Fin 3 → R} (hc : dNorm t c = 1)
    {D : Fin 3 → Fin 3 → R} (he : extractD D = dGam t c + v)
    (htr : D 0 0 + D 1 2 = 0)
    (b : Fin 3 → R)
    (hb : ∀ i j, D i j - b i*t j - t i*b j ∈ (⊥ : Subalgebra ℂ R)) :
    ∃ r, dNorm t r = 1 ∧ ∀ i, (dGam t r + v) i ∈ (⊥ : Subalgebra ℂ R) := by
  let U := (⊥ : Subalgebra ℂ R)
  let a := halfF R * dNorm t b
  have hb' : dNorm t b ∈ U := by
    convert U.neg_mem (U.add_mem (hb 0 0) (hb 1 2)) using 1
    unfold dNorm
    linear_combination htr
  have ha : a ∈ U := U.mul_mem (U.algebraMap_mem _) hb'
  let r := fun i => c i - b i + a * t i
  refine ⟨r,?_,?_⟩
  · unfold r dNorm
    unfold dNorm at hc
    unfold norm3 at hn
    have h2 : 2*a = dNorm t b := by unfold a; rw [← mul_assoc,halfF_mul,one_mul]
    unfold dNorm at h2
    linear_combination hc + 2*a*hn + h2
  have hd (i j : Fin 3) : D i j - b i*t j - t i*b j + (a+a)*t i*t j ∈ U :=
    U.add_mem (hb i j) (U.mul_mem (U.mul_mem (U.add_mem ha ha) (ht i)) (ht j))
  intro i
  have h0 : D 1 1 = dGam t c 0 + v 0 := congrFun he 0
  have h1 : D 0 1 = dGam t c 1 + v 1 := congrFun he 1
  have h2 : D 0 2 = dGam t c 2 + v 2 := congrFun he 2
  have h3 : D 2 2 = dGam t c 3 + v 3 := congrFun he 3
  fin_cases i
  · convert hd 1 1 using 1
    rw [h0]; simp [dGam,r]; ring
  · convert hd 0 1 using 1
    rw [h1]; simp [dGam,r]; ring
  · convert hd 0 2 using 1
    rw [h2]; simp [dGam,r]; ring
  · convert hd 2 2 using 1
    rw [h3]; simp [dGam,r]; ring


/- Change the tangent vector so the resulting first variation of z is scalar. -/
private theorem chooseC {d : Forms} (hd : ExactDiv d)
    {q : S →ₐ[ℂ] R} (hf : fixedAt d q) (hu : q u = 0)
    {t : Fin 3 → R} (ht : q ∘ src = t) (hn : norm3 t = 1)
    (ht' : ∀ i, t i ∈ (⊥ : Subalgebra ℂ R)) :
    ∃ r, dNorm t r = 1 ∧ ∀ i, (dGam t r + q ∘ vsrc) i ∈ (⊥ : Subalgebra ℂ R) := by
  let c := fun i => halfF R * t i
  have hc : dNorm t c = 1 := by
    unfold c dNorm
    unfold norm3 at hn
    linear_combination 2 * halfF R * hn + (halfF_mul (R := R))
  obtain ⟨e,h0,_,h1,hz,_⟩ := make_arc q ht hn hc
  let z := e ∘ zv
  let D := fun i j => (gram z i j).coeff 1
  have he : extractD D = dGam t c + q ∘ vsrc := by
    have h (i : Fin 4) : (z i).coeff 1 = (dGam t c + q ∘ vsrc) i :=
      (cf_cut (congrFun hz i) (by decide : 1 < 9)).trans (lin_one _ _)
    funext i
    fin_cases i
    · exact h 0
    · exact h 1
    · exact h 2
    · exact h 3
  have hs (i j) : D i j = D j i := by fin_cases i <;> fin_cases j <;> rfl
  have htr : D 0 0 + D 1 2 = 0 := by
    let w := z 1*z 2+z 0*z 3
    change (1-w).coeff 1 + w.coeff 1 = 0
    simp [coeff_one]
  apply adjustF hn ht' hc he htr (colF t D)
  apply contractF hn hs htr
  have hm (i j) : (gram z i j).coeff 0 = t i*t j := by
    have hr : e (gram zv i j) = gram z i j := map_gram e.toRingHom _ _ _
    rw [← hr,h0,show q (gram zv i j) = gram (q ∘ zv) i j from map_gram q.toRingHom _ _ _,
      (zero_data hu).2,ht,gram_g hn]
  intro i k j l
  let p := quotientIf u (minorAt zv i k j l)
  have hp : q p ∈ (⊥ : Subalgebra ℂ R) :=
    hf _ (Algebra.subset_adjoin (.inr ⟨i,k,j,l,rfl⟩))
  have h : minorAt z i k j l = e u * e p :=
    (map_minor e.toRingHom zv i k j l).symm.trans
      ((congrArg e (hd.2.2 i k j l)).trans (map_mul e u p))
  have heq := congrArg (fun p : R[X] => p.coeff 1) h
  simp only [minorAt,coeff_sub,cf_one,h0,h1,hu,hm,zero_mul,one_mul,zero_add] at heq
  rw [← heq] at hp
  convert hp using 1
  unfold mdF D
  ring

end


section
variable {R : Type} [CommRing R] [Algebra ℂ R]

private theorem arc_bin (e : S →ₐ[ℂ] R[X]) {z : Fin 4 → R[X]} {w : Fin 2 → R[X]}
    (hz : cut ∘ e ∘ zv = cut ∘ z) (hw : cut ∘ e ∘ wv = cut ∘ w)
    (p : Binary) : cut (e (subSrc p)) = cut (subBin (ftau z) w p) := by
  rw [map_src,map_subBin,map_subBin,map_ftau,map_ftau,hz,hw]

private theorem arc_pow {e : S →ₐ[ℂ] R[X]} {q : S →ₐ[ℂ] R}
    (h0 : ∀ p, (e p).coeff 0 = q p) (hu : q u = 0) (h1 : (e u).coeff 1 = 1)
    (p : S) (n : ℕ) : (e (u ^ n * p)).coeff n = q p := by
  obtain ⟨r,hr⟩ := X_dvd_iff.mpr ((h0 u).trans hu)
  have hh : r.coeff 0 = 1 := by simpa [hr,cf_one] using h1
  rw [map_mul,map_pow,hr,mul_pow,mul_assoc,coeff_X_pow_mul',if_pos le_rfl,
    Nat.sub_self,cf_zero,h0,cf_origin,map_pow,← cf_origin,hh,one_pow,one_mul]

private theorem arcG {d : Forms} (h : Good d) {t : Fin 3 → ℂ} (hn : norm3 t = 1)
    {x y : R} (hx : x ^ 7 ∈ (⊥ : Subalgebra ℂ R))
    {v : Fin 4 → R} (hv : ∀ i, v i ∈ (⊥ : Subalgebra ℂ R)) :
    let r := fc R ∘ t
    (subBin (ftau (zLine r v)) (wLine r x y) d.G).coeff 8 - y^8 ∈ boxV x y := by
  intro r
  have hr : norm3 r = 1 := by rw [norm_fc,hn,map_one]
  let z := ftau (zLine r v)
  have hm (i) : z i ∈ polySub (⊥ : Subalgebra ℂ R) := by
    apply tau_mem
    intro j
    apply lin_mem _ (hv j)
    rw [gamma_fc]
    exact (⊥ : Subalgebra ℂ R).algebraMap_mem _
  let w := wLine r x y
  have hw (i) : ∃ a b : R, a ∈ (⊥ : Subalgebra ℂ R) ∧ b ∈ (⊥ : Subalgebra ℂ R) ∧
      w i = linX (a*x) (b*y) := by
    refine ⟨axis r i,transF r i,?_,?_,rfl⟩
    · fin_cases i <;> exact (⊥ : Subalgebra ℂ R).algebraMap_mem _
    · fin_cases i
      · exact (⊥ : Subalgebra ℂ R).algebraMap_mem _
      · exact (⊥ : Subalgebra ℂ R).neg_mem ((⊥ : Subalgebra ℂ R).algebraMap_mem _)
  have hz : constantF ∘ originF ∘ z = fc R[X] ∘ gamma t := by
    have he : originF ∘ zLine r v = gamma r := by
      funext i
      simp only [zLine, Function.comp_apply,← cf_origin,lin_zero]
    unfold z
    rw [map_ftau,he,tau_g hr,gamma_fc]
    funext i
    exact constantF.commutes _
  have hb : fc R[X] (t 2) * w 0 - fc R[X] (t 0) * w 1 = X * C y := by
    rw [cf_scalar,cf_scalar]
    change C (r 2) * linX (r 0*x) (r 1*y) - C (r 0) * linX (r 2*x) (-r 0*y) = _
    have ht := congrArg (C : R →+* R[X]) hr
    simp only [norm3,map_add,map_mul,map_pow,map_one] at ht
    simp only [linX,map_mul,map_neg]
    linear_combination X * C y * ht
  have h' := diff_box hx z hm w hw d.G 8 0 (by decide)
  rw [pow_zero,one_mul,hz,good_bin d h t hn,hb,mul_pow,coeff_sub,
    coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self,← map_pow,coeff_C_zero] at h'
  exact h'

private theorem pow_y {d : Forms} (h : Good d) (hd : ExactDiv d)
    {q : S →ₐ[ℂ] R} (hf : fixedAt d q) (hu : q u = 0)
    {t : Fin 3 → ℂ} (hn : norm3 t = 1)
    {e : S →ₐ[ℂ] R[X]} (h0 : ∀ p, (e p).coeff 0 = q p)
    (h1 : (e u).coeff 1 = 1) {v : Fin 4 → R} (hv : ∀ i, v i ∈ (⊥ : Subalgebra ℂ R))
    {y : R} (hz : cut ∘ e ∘ zv = cut ∘ zLine (fc R ∘ t) v)
    (hw : cut ∘ e ∘ wv = cut ∘ wLine (fc R ∘ t) (q (sx 7)) y)
    (hx : q (sx 7) ^ 7 ∈ (⊥ : Subalgebra ℂ R)) : y^8 ∈ boxV (q (sx 7)) y := by
  have h' := arcG h hn (y := y) hx hv
  dsimp only at h'
  have he := cf_cut (arc_bin e hz hw d.G) (by decide : 8 < 9)
  rw [← he,hd.1,arc_pow h0 hu h1] at h'
  have hj : q (jj d) ∈ (⊥ : Subalgebra ℂ R) := fixed_ground hf ij
  let V := boxV (q (sx 7)) y
  have h1 : (1:R) ∈ V := by simpa using box_mem (q (sx 7)) y (by decide : 0 < 7) (by decide : 0 < 8)
  have h2 : q (jj d) ∈ V := by
    simpa using ((bot_le : (⊥ : Subalgebra ℂ R) ≤ actsOn V) hj) _ h1
  simpa using V.sub_mem h2 h'

end


section
variable {R : Type} [CommRing R] [Algebra ℂ R]

private theorem dual_fixed {t : Fin 3 → R} {U : Subalgebra ℂ R} (ht : ∀ i, t i ∈ U)
    (i) : dualF t i ∈ U := by
  have h : halfF R ∈ U := U.algebraMap_mem _
  fin_cases i
  · exact ht 0
  · exact U.mul_mem h (ht 2)
  · exact U.mul_mem h (ht 1)

private theorem map_proj (e : S →ₐ[ℂ] R) (i j) :
    e (proj3 zv i j) = fproj (e ∘ zv) i j :=
  congrArg (fun M : Matrix (Fin 3) (Fin 3) R => M i j) (map_fproj e zv)

private theorem proj_mem {U : Subalgebra ℂ R} {z : Fin 4 → R} (hz : ∀ i, z i ∈ U)
    (i j : Fin 3) : fproj z i j ∈ U := by
  let z' := fun k => (⟨z k,hz k⟩ : U)
  have h : U.val (fproj z' i j) = fproj z i j :=
    congrArg (fun M : Matrix (Fin 3) (Fin 3) R => M i j) (map_fproj U.val z')
  rw [← h]
  exact (fproj z' i j).property

private theorem solve_c {U : Subalgebra ℂ R} {c t : Fin 3 → R}
    (ht : ∀ i, t i ∈ U) (hc : dNorm t c = 1)
    (f l : Fin 3 → R) (hf : ∀ i, f i ∈ U) (hl : ∀ i, l i ∈ U)
    (i : Fin 3) (b : Fin 3 → R) (hb : ∀ j, b j ∈ U)
    (he : c i - f i - ∑ j, (t i * dualF t j * (c j - f j) + b j * l j) ∈ U) :
    c i ∈ U := by
  have h0 : ∑ j, t i * dualF t j * c j = t i * halfF R := by
    simp [dualF,Fin.sum_univ_three]
    unfold dNorm at hc
    linear_combination t i*halfF R*hc - t i*t 0*c 0*(halfF_mul (R := R))
  have h1 : ∑ j, (t i * dualF t j * (c j - f j) + b j*l j) ∈ U := by
    simp only [mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,h0]
    exact U.add_mem (U.sub_mem (U.mul_mem (ht i) (U.algebraMap_mem _))
      (U.sum_mem fun j _ => U.mul_mem (U.mul_mem (ht i) (dual_fixed ht j)) (hf j)))
      (U.sum_mem fun j _ => U.mul_mem (hb j) (hl j))
  simpa using U.add_mem (U.add_mem he h1) (hf i)


/- The divided linear equations determine the transverse part of c.
   The norm equation supplies its component along t. -/
private theorem recover_c {d : Forms} (hd : ExactDiv d)
    {q : S →ₐ[ℂ] R} (hf : fixedAt d q) (hu : q u = 0)
    {t c : Fin 3 → R} (ht : q ∘ src = t) (hc : dNorm t c = 1)
    {e : S →ₐ[ℂ] R[X]} (h0 : ∀ p, (e p).coeff 0 = q p)
    (her : e ∘ src = liftT t c) (h1 : (e u).coeff 1 = 1)
    {z : Fin 4 → R[X]} {w : Fin 2 → R[X]}
    (hz : cut ∘ e ∘ zv = cut ∘ z) (hw : cut ∘ e ∘ wv = cut ∘ w)
    {U : Subalgebra ℂ R} (ht' : ∀ i, t i ∈ U)
    (hz' : ∀ i, z i ∈ polySub U) (hw' : ∀ i, w i ∈ polySub U) (i : Fin 3) :
    c i ∈ U := by
  let f := fun j => (e (subSrc (d.F j))).coeff 1
  have hF (j) : f j ∈ U := by
    unfold f
    rw [cf_cut (arc_bin e hz hw _) (by decide : 1 < 9)]
    exact bin_mem (tau_mem hz') hw' (d.F j) 1
  let b := fun j => (e (proj3 zv i j)).coeff 1
  have hb (j) : b j ∈ U := by
    have hh : cut (fproj (e ∘ zv) i j) = cut (fproj z i j) := by
      have h (v : Fin 4 → R[X]) :
          cut (fproj v i j) = fproj (cut ∘ v) i j :=
        congrArg (fun M : Matrix (Fin 3) (Fin 3) (R[X] ⧸ cutI R) => M i j) (map_fproj cut v)
      rw [h,h,hz]
    unfold b
    rw [map_proj,cf_cut hh (by decide : 1 < 9)]
    exact proj_mem hz' i j 1
  have hl (j) : q (ell d j) ∈ U :=
    (bot_le : (⊥ : Subalgebra ℂ R) ≤ U) (fixed_ground hf (il j))
  refine solve_c ht' hc f (q ∘ ell d) hF hl i b hb ?_
  have he (j) : (e (ell d j)).coeff 1 = c j - f j := by
    rw [ell,map_sub,coeff_sub,show e (src j) = liftT t c j from congrFun her j,
      liftT,lin_one]
  have hp (j) : q (proj3 zv i j) = t i * dualF t j := by
    rw [map_proj,(zero_data hu).2,proj_g (zero_data hu).1,ht]
  have h : q (divided d i) ∈ U :=
    (bot_le : (⊥ : Subalgebra ℂ R) ≤ U) (hf _ (Algebra.subset_adjoin (.inl (.inr ⟨i,rfl⟩))))
  have hx := congrArg (fun p : S => (e p).coeff 1) (hd.2.1 i)
  rw [Matrix.sub_mulVec,Matrix.one_mulVec] at hx
  simp only [Pi.sub_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_three,
    map_mul,map_add,map_sub,coeff_add,coeff_sub,cf_one,h0,h1,hu,zero_mul,zero_add,one_mul,
    he,hp] at hx
  rw [← hx] at h
  rw [Fin.sum_univ_three]
  exact h

end


section
variable {R : Type} [CommRing R] [Algebra ℂ R]

private theorem gam_mem {t : Fin 3 → R} {U : Subalgebra ℂ R} (ht : ∀ i, t i ∈ U)
    (i : Fin 4) : gamma t i ∈ U := by
  fin_cases i
  · exact U.pow_mem (ht 1) 2
  · exact U.mul_mem (ht 0) (ht 1)
  · exact U.mul_mem (ht 0) (ht 2)
  · exact U.pow_mem (ht 2) 2

private theorem dgam_mem {t c : Fin 3 → R} {U : Subalgebra ℂ R} (ht : ∀ i, t i ∈ U)
    (hc : ∀ i, c i ∈ U) (i : Fin 4) : dGam t c i ∈ U := by
  have h : (2 : R) ∈ U := by simp
  fin_cases i
  · exact U.mul_mem (U.mul_mem h (ht 1)) (hc 1)
  · exact U.add_mem (U.mul_mem (ht 0) (hc 1)) (U.mul_mem (ht 1) (hc 0))
  · exact U.add_mem (U.mul_mem (ht 0) (hc 2)) (U.mul_mem (ht 2) (hc 0))
  · exact U.mul_mem (U.mul_mem h (ht 2)) (hc 2)

private theorem recover_all {d : Forms}
    {q : S →ₐ[ℂ] R} (hs : Function.Surjective q) (hf : fixedAt d q) (hu : q u = 0)
    {t c : Fin 3 → R} (ht : q ∘ src = t) (hn : norm3 t = 1)
    {U : Subalgebra ℂ R} (ht' : ∀ i, t i ∈ U) (hc' : ∀ i, c i ∈ U)
    (hz : ∀ i, (dGam t c + q ∘ vsrc) i ∈ U)
    (hx : q (sx 7) ∈ U) (hy : xiF q t c ∈ U) : U = ⊤ := by
  have hv (i) : q (vsrc i) ∈ U := by
    simpa using U.sub_mem (hz i) (dgam_mem ht' hc' i)
  have he (i) : q (eta i) ∈ U :=
    (bot_le : (⊥ : Subalgebra ℂ R) ≤ U) (fixed_ground hf (ie i))
  have h0 : q (sx 0) = t 0 := congrFun ht 0
  have h1 : q (sx 1) = t 1 := congrFun ht 1
  have h2 : q (sx 2) = t 2 := congrFun ht 2
  have ha : q (sx 9) ∈ U := by
    rw [sx_recover.2.2.1]
    simp only [map_add,map_mul,map_sub,map_one,hu,zero_mul,zero_add,sub_zero,one_mul,h0,h1]
    exact U.add_mem (U.mul_mem (ht' 0) (he 0)) (U.mul_mem (ht' 1) (he 1))
  have hb : q (sx 10) ∈ U := by
    rw [sx_recover.2.2.2]
    simp only [map_add,map_mul,map_sub,map_one,hu,zero_mul,zero_add,sub_zero,one_mul,h2,h0]
    exact U.sub_mem (U.mul_mem (ht' 2) (he 0)) (U.mul_mem (ht' 0) (he 1))
  have hi : q (sx 8) ∈ U := by
    have h3 := U.mul_mem (U.sub_mem (U.mul_mem (ht' 2) (hc' 0))
      (U.mul_mem (ht' 0) (hc' 2))) hx
    have h4 := U.sub_mem (U.mul_mem (ht' 2) ha) (U.mul_mem (ht' 0) hb)
    convert U.sub_mem (U.sub_mem hy h3) h4 using 1
    simp [xiF,crossF,wDelta]
    unfold norm3 at hn
    linear_combination -q (sx 8) * hn
  apply gen_range q hs
  intro i
  fin_cases i
  · exact h0.symm ▸ ht' 0
  · exact h1.symm ▸ ht' 1
  · exact h2.symm ▸ ht' 2
  · exact hv 0
  · exact hv 1
  · exact hv 2
  · exact hv 3
  · exact hx
  · exact hi
  · exact ha
  · exact hb

private theorem one_side [Nontrivial R] {d : Forms} (h : Good d) (hd : ExactDiv d)
    (q : S →ₐ[ℂ] R) (hs : Function.Surjective q) (hf : fixedAt d q) (hu : q u = 0)
    (ht : ∀ i, q (src i) ∈ (⊥ : Subalgebra ℂ R)) : FB R 56 := by
  obtain ⟨t,hq⟩ := fixed_lift (x := q ∘ src) ht
  let r := fc R ∘ t
  have hn : norm3 r = 1 := by unfold r; rw [← hq]; exact (zero_data hu).1
  have ht0 : norm3 t = 1 := by
    apply (algebraMap ℂ R).injective
    rw [map_one]
    exact (norm_fc t).symm.trans hn
  have hr (i) : r i ∈ (⊥ : Subalgebra ℂ R) := (⊥ : Subalgebra ℂ R).algebraMap_mem _
  obtain ⟨c,hc,hv⟩ := chooseC hd hf hu hq hn hr
  obtain ⟨e,h0,her,h1,hz,hw⟩ := make_arc q hq hn hc
  have hx := pow_x h hf hu ht0 hq
  have hy := pow_y h hd hf hu ht0 h0 h1 hv hz hw hx
  apply from_box hx hy
  intro U hX hY
  have ht' (i) : r i ∈ U := U.algebraMap_mem _
  have hv' (i) : (dGam r c + q ∘ vsrc) i ∈ U :=
    (bot_le : (⊥ : Subalgebra ℂ R) ≤ U) (hv i)
  have hz' (i) : zLine r (dGam r c + q ∘ vsrc) i ∈ polySub U :=
    lin_mem (gam_mem ht' i) (hv' i)
  have hw' (i) : wLine r (q (sx 7)) (xiF q r c) i ∈ polySub U := by
    apply lin_mem
    · apply U.mul_mem _ hX
      fin_cases i
      · exact ht' 0
      · exact ht' 2
    · apply U.mul_mem _ hY
      fin_cases i
      · exact ht' 1
      · exact U.neg_mem (ht' 0)
  have hc' := recover_c hd hf hu hq hc h0 her h1 hz hw ht' hz' hw'
  exact recover_all hs hf hu hq hn ht' hc' hv' hX hY

end

theorem fiberPart (d : Forms) (h : Good d) (hd : ExactDiv d)
    (hf : Module.Finite (A d) S) : SmallFibers (A d) S 112 := by
  intro p hp
  apply lift_span p
  let I := p.map (algebraMap (A d) S)
  let q := Ideal.Quotient.mkₐ ℂ I
  have hs := Ideal.Quotient.mkₐ_surjective ℂ I
  have hq := fiber_const d hf p
  by_cases hu : q u = 0
  · apply split_fiber q hs hq hu
    intro T _ _ _
    exact one_side h hd
  · exact openFB h hd q hs hq hu

/- Use the degree filtration on the binary polynomial ring.
   For each exponent pair take the leftover monomial after division by 14 and 8,
   and multiply by the corresponding powers of the two equations' values.
   After specialization the lexicographic leading exponent is the original pair. -/
section
open MvPolynomial

private abbrev RD := Fin 2 →₀ ℕ
private abbrev RP (R : Type) [CommRing R] := MvPolynomial (Fin 2) R
private abbrev RI := Fin 14 × Fin 8
private abbrev ro : MonomialOrder (Fin 2) := MonomialOrder.lex

private theorem rd_sum (d : RD) : Finsupp.degree d = d 0 + d 1 := by
  change d.sum (fun _ n => n) = _
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]

variable {R : Type} [CommRing R] [IsDomain R]

private def rColumn (p q : RP R) (d : RD) : RP R :=
  MvPolynomial.X 0 ^ (d 0 % 14) * MvPolynomial.X 1 ^ (d 1 % 8) *
    p ^ (d 0 / 14) * q ^ (d 1 / 8)

private theorem rBound {p q : RP R} (hp : p.totalDegree ≤ 14) (hq : q.totalDegree ≤ 8)
    (d : RD) : (rColumn p q d).totalDegree ≤ Finsupp.degree d := by
  unfold rColumn
  rw [rd_sum]
  refine (totalDegree_mul _ _).trans ((Nat.add_le_add
    ((totalDegree_mul _ _).trans (Nat.add_le_add (totalDegree_mul _ _)
      ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hp))))
    ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hq))).trans ?_)
  rw [totalDegree_X_pow, totalDegree_X_pow]
  omega

private theorem rTop {p q : RP ℂ}
    (hp : ro.degree p = Finsupp.single 0 14) (hq : ro.degree q = Finsupp.single 1 8)
    (d : RD) : rColumn p q d ≠ 0 ∧ ro.degree (rColumn p q d) = d := by
  have pp : p ≠ 0 := by
    intro h
    rw [h, MonomialOrder.degree_zero] at hp
    simpa using congrArg (fun v : RD => v 0) hp
  have qq : q ≠ 0 := by
    intro h
    rw [h, MonomialOrder.degree_zero] at hq
    simpa using congrArg (fun v : RD => v 1) hq
  have a := pow_ne_zero (d 0 % 14) (MvPolynomial.X_ne_zero (R := ℂ) (0 : Fin 2))
  have b := pow_ne_zero (d 1 % 8) (MvPolynomial.X_ne_zero (R := ℂ) (1 : Fin 2))
  have c := pow_ne_zero (d 0 / 14) pp
  have e := pow_ne_zero (d 1 / 8) qq
  refine ⟨mul_ne_zero (mul_ne_zero (mul_ne_zero a b) c) e, ?_⟩
  unfold rColumn
  rw [MonomialOrder.degree_mul (mul_ne_zero (mul_ne_zero a b) c) e,
    MonomialOrder.degree_mul (mul_ne_zero a b) c, MonomialOrder.degree_mul a b]
  simp only [MonomialOrder.degree_pow, MonomialOrder.degree_X, hp, hq]
  apply Finsupp.ext
  intro i
  fin_cases i <;> simp [smul_eq_mul] <;> omega

private def rMat (p q : RP R) (s : Finset RD) : Matrix s s R :=
  fun i j => MvPolynomial.coeff i.val (rColumn p q j.val)

private theorem rTri {I : Type} [de : DecidableEq I] [Fintype I] (t : I → RD)
    (ht : Function.Injective t) (M : Matrix I I ℂ)
    (hu : ∀ i j, ro.toSyn (t j) < ro.toSyn (t i) → M i j = 0)
    (hn : ∀ i, M i i ≠ 0) : M.det ≠ 0 := by
  let ord : LinearOrder I := LinearOrder.lift' (fun i => ro.toSyn (t i))
    (fun _ _ h => ht (ro.toSyn.injective h))
  have h : M.IsUpperTriangular := fun i j h => hu i j h
  rw [@Matrix.det_of_isUpperTriangular I ℂ M _ de _ ord h]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => hn i)

omit [IsDomain R] in
private theorem rDet (p q : RP R) (f : R →+* ℂ)
    (hp : ro.degree (MvPolynomial.map f p) = Finsupp.single 0 14)
    (hq : ro.degree (MvPolynomial.map f q) = Finsupp.single 1 8)
    (s : Finset RD) : (rMat p q s).det ≠ 0 := by
  have hh (i j : s) : f.mapMatrix (rMat p q s) i j =
      MvPolynomial.coeff i.val (rColumn (MvPolynomial.map f p) (MvPolynomial.map f q) j.val) := by
    change f (MvPolynomial.coeff _ _) = _
    rw [← MvPolynomial.coeff_map]
    simp only [rColumn, map_mul, map_pow, MvPolynomial.map_X]
  intro he
  have hs := congrArg f he
  rw [RingHom.map_det, map_zero] at hs
  refine rTri Subtype.val Subtype.val_injective _ ?_ ?_ hs
  · intro i j h
    rw [hh]
    apply MonomialOrder.coeff_eq_zero_of_lt (m := ro)
    rw [(rTop hp hq _).2]
    exact h
  intro i
  rw [hh]
  obtain ⟨hn, hd⟩ := rTop hp hq i.val
  have hc := (MonomialOrder.coeff_degree_ne_zero_iff (m := ro)).mpr hn
  rwa [hd] at hc

private theorem rLI {p q : RP R} (hd : ∀ s, (rMat p q s).det ≠ 0) :
    LinearIndependent R (rColumn p q) := by
  classical
  apply linearIndependent_iff'.mpr
  intro s g h i hi
  have hv : (rMat p q s) *ᵥ (fun j => g j.val) = (rMat p q s) *ᵥ 0 := by
    rw [mulVec_zero]
    funext k
    have he := congrArg (MvPolynomial.coeff k.val) h
    rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_zero] at he
    rw [← Finset.sum_attach] at he
    simpa only [mulVec, dotProduct, rMat, MvPolynomial.coeff_smul, smul_eq_mul,
      mul_comm, Pi.zero_apply, Finset.univ_eq_attach] using he
  exact congrFun (Matrix.mulVec_injective_of_det_ne_zero (hd s) hv) ⟨i,hi⟩

/- In each bounded degree, Cramer's rule clears a nonzero determinant. -/
private theorem rSpan {p q : RP R} (hd : ∀ s, (rMat p q s).det ≠ 0)
    (hp : p.totalDegree ≤ 14) (hq : q.totalDegree ≤ 8) (b : RP R) :
    ∃ (c : R) (s : Finset RD) (v : s → R), c ≠ 0 ∧ c • b = ∑ j : s, v j • rColumn p q j.val := by
  classical
  let s : Finset RD := (Finsupp.finite_of_degree_le (σ := Fin 2) b.totalDegree).toFinset
  have hs (i : RD) : i ∈ s ↔ Finsupp.degree i ≤ b.totalDegree := by simp [s]
  let a : s → R := fun i => MvPolynomial.coeff i.val b
  let v := (rMat p q s).cramer a
  refine ⟨_, s, v, hd s, ?_⟩
  apply MvPolynomial.ext
  intro i
  rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_sum]
  by_cases hi : i ∈ s
  · have he := congrFun (Matrix.mulVec_cramer (rMat p q s) a) ⟨i,hi⟩
    simpa only [v, mulVec, dotProduct, rMat, a, MvPolynomial.coeff_smul,
      Pi.smul_apply, smul_eq_mul, mul_comm] using he.symm
  · have ht := lt_of_not_ge (mt (hs i).mpr hi)
    rw [MvPolynomial.coeff_eq_zero_of_totalDegree_lt ht, smul_zero]
    symm
    apply Finset.sum_eq_zero
    intro j _
    have hj := lt_of_le_of_lt ((rBound hp hq j.val).trans ((hs _).mp j.property)) ht
    rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_eq_zero_of_totalDegree_lt hj, smul_zero]

end

section
/- Group columns by the leftover exponents. The remaining indices are the
   monomials in a polynomial coefficient in the two equation values. -/
private def rKey (a : Σ _ : RI, RD) : RD :=
  Finsupp.single 0 (a.1.1.val + 14 * a.2 0) +
  Finsupp.single 1 (a.1.2.val + 8 * a.2 1)

private theorem rKey_inj : Function.Injective rKey := by
  rintro ⟨⟨i,j⟩,v⟩ ⟨⟨k,l⟩,w⟩ h
  have ha := congrArg (fun d : RD => d 0) h
  have hb := congrArg (fun d : RD => d 1) h
  simp [rKey] at ha hb
  have e : i = k := by omega
  have f : j = l := by omega
  have g : v = w := by
    apply Finsupp.ext
    intro a
    fin_cases a <;> simp <;> omega
  rw [e,f,g]

private def rMon {T : Type} [CommRing T] (w : Fin 2 → T) (i : RI) : T :=
  w 0 ^ i.1.val * w 1 ^ i.2.val

variable {R E : Type} [CommRing R] [IsDomain R] [CommRing E] [Algebra R E]

omit [IsDomain R] in
private theorem rEvalCol (p q : RP R) (w : Fin 2 → E) (i : RI) (v : RD) :
    MvPolynomial.aeval w (rColumn p q (rKey ⟨i,v⟩)) =
      rMon w i * (MvPolynomial.aeval w p) ^ v 0 * (MvPolynomial.aeval w q) ^ v 1 := by
  simp only [rKey, rColumn, rMon, Finsupp.add_apply, Finsupp.single_apply, map_pow,
    map_mul, MvPolynomial.aeval_X]
  simp only [Fin.zero_ne_one, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, add_zero, zero_add]
  rw [show (i.1.val + 14 * v 0) % 14 = i.1.val by omega,
    show (i.2.val + 8 * v 1) % 8 = i.2.val by omega,
    show (i.1.val + 14 * v 0) / 14 = v 0 by omega,
    show (i.2.val + 8 * v 1) / 8 = v 1 by omega]

private theorem rLower {p q : RP R} {w : Fin 2 → E}
    (hd : ∀ s, (rMat p q s).det ≠ 0)
    (hw : Function.Injective (MvPolynomial.aeval w : RP R →ₐ[R] E))
    (b : RI → RP R)
    (h : ∑ i, (MvPolynomial.aeval ![MvPolynomial.aeval w p, MvPolynomial.aeval w q])
      (b i) * rMon w i = 0) : ∀ i, b i = 0 := by
  classical
  let ev : RP R →ₐ[R] E := MvPolynomial.aeval w
  let g : (Σ _ : RI, RD) → R := fun a => MvPolynomial.coeff a.2 (b a.1)
  let s := Finset.univ.sigma (fun i => (b i).support)
  have hh : LinearIndependent R (ev ∘ rColumn p q ∘ rKey) := by
    exact ((rLI hd).comp rKey rKey_inj).map' ev.toLinearMap (LinearMap.ker_eq_bot.mpr hw)
  have hz : ∑ a ∈ s, g a • (ev ∘ rColumn p q ∘ rKey) a = 0 := by
    unfold s
    rw [Finset.sum_sigma]
    refine Eq.trans ?_ h
    apply Finset.sum_congr rfl
    intro i _
    conv_rhs => rw [MvPolynomial.as_sum (b i), map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d _
    simp only [Function.comp_apply, ev, rEvalCol, MvPolynomial.monomial_fin_two,
      map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X, g, Algebra.smul_def,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  intro i
  apply MvPolynomial.ext
  intro d
  rw [MvPolynomial.coeff_zero]
  by_cases hx : d ∈ (b i).support
  · exact linearIndependent_iff'.mp hh s g hz ⟨i,d⟩ (by simp [s, hx])
  · exact MvPolynomial.notMem_support_iff.mp hx

end

section
variable {E : Type} [CommRing E] [IsDomain E] [Algebra ℂ E]

private theorem rUpper (T : Subalgebra ℂ E) (v : RI → E)
    (h : ∀ x : E, ∃ a : T, a ≠ 0 ∧ a • x ∈ Submodule.span T (Set.range v)) :
    Module.finrank T E ≤ 112 := by
  classical
  let N := Submodule.span T (Set.range v)
  obtain ⟨b,hb⟩ := exists_linearIndependent_of_le_finrank
    (le_refl (Module.finrank T E))
  choose a ha hv using fun i => h (b i)
  let y : Fin (Module.finrank T E) → N := fun i => ⟨_, hv i⟩
  have hy : LinearIndependent T y := by
    apply LinearIndependent.of_comp N.subtype
    apply Fintype.linearIndependent_iff.mpr
    intro g hg i
    have he : ∑ j, (g j * a j) • b j = 0 := by
      simp only [mul_smul]
      exact hg
    exact (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp hb _ he i)).resolve_right (ha i)
  have hn : Module.finrank T N ≤ Fintype.card RI := finrank_range_le_card v
  have : Module.Finite T N := Module.Finite.span_of_finite T (Set.finite_range v)
  simpa [RI] using hy.fintype_card_le_finrank.trans hn

/- Pass from polynomial coefficients to T by clearing denominators.
   Each independent family can be scaled into the span of the 112 monomials. -/
private theorem rRank (R T : Subalgebra ℂ E) (hrt : R ≤ T) (hf : Module.Finite T E)
    (w : Fin 2 → E) (a : E) (ha : a ≠ 0) (hat : a ∈ T)
    (hw : Function.Injective (MvPolynomial.aeval w : RP R →ₐ[R] E))
    (hs : ∀ x : E, ∃ k : ℕ, a ^ k * x ∈ (MvPolynomial.aeval w : RP R →ₐ[R] E).range)
    (p q : RP R) (hp : p.totalDegree ≤ 14) (hq : q.totalDegree ≤ 8)
    (hd : ∀ s, (rMat p q s).det ≠ 0)
    (hpt : MvPolynomial.aeval w p ∈ T) (hqt : MvPolynomial.aeval w q ∈ T)
    (hc : ∀ x ∈ T, ∃ k : ℕ, a ^ k * x ∈
      (MvPolynomial.aeval ![MvPolynomial.aeval w p, MvPolynomial.aeval w q] :
        RP R →ₐ[R] E).range)
    (ham : a ∈ (MvPolynomial.aeval ![MvPolynomial.aeval w p, MvPolynomial.aeval w q] :
        RP R →ₐ[R] E).range) :
    Module.finrank T E = 112 := by
  classical
  let ev : RP R →ₐ[R] E := MvPolynomial.aeval w
  let f : RP R →ₐ[R] E := MvPolynomial.aeval ![ev p, ev q]
  apply le_antisymm
  · apply rUpper T (rMon w)
    intro x
    obtain ⟨k,b,hb⟩ := hs x
    obtain ⟨c,s,v,hc0,he⟩ := rSpan hd hp hq b
    have hc' : (c : E) ≠ 0 := fun h => hc0 (Subtype.ext h)
    refine ⟨⟨(c : E) * a ^ k, T.mul_mem (hrt c.property) (T.pow_mem hat k)⟩,
      fun h => mul_ne_zero hc' (pow_ne_zero _ ha) (congrArg Subtype.val h), ?_⟩
    change (c : E) * a ^ k * x ∈ _
    rw [mul_assoc, ← hb]
    have hg := congrArg ev he
    rw [map_smul, map_sum] at hg
    change (c : E) * ev b = _ at hg
    change (c : E) * ev b ∈ _
    rw [hg]
    apply Submodule.sum_mem
    intro j _
    rw [map_smul]
    let i : RI := (⟨j.val 0 % 14, by omega⟩, ⟨j.val 1 % 8, by omega⟩)
    let z : T := ⟨(v j : E) * (ev p ^ (j.val 0 / 14) * ev q ^ (j.val 1 / 8)),
      T.mul_mem (hrt (v j).property)
        (T.mul_mem (T.pow_mem hpt _) (T.pow_mem hqt _))⟩
    have ej : v j • ev (rColumn p q j.val) = z • rMon w i := by
      change (v j : E) * ev (rColumn p q j.val) = (z : E) * rMon w i
      simp only [ev, rColumn, map_mul, map_pow, MvPolynomial.aeval_X, z, i, rMon]
      ring
    rw [ej]
    exact Submodule.smul_mem _ z (Submodule.subset_span ⟨i,rfl⟩)
  · have hi : LinearIndependent T (rMon w) := by
      apply Fintype.linearIndependent_iff.mpr
      intro g hg i
      choose k hk using fun j => hc (g j) (g j).property
      let n := Finset.univ.sup k
      have hm (j : RI) : a ^ n * (g j : E) ∈ f.range := by
        have hn : k j ≤ n := Finset.le_sup (f := k) (Finset.mem_univ j)
        have hr := f.range.mul_mem (f.range.pow_mem ham (n - k j)) (hk j)
        rwa [← mul_assoc, ← pow_add, Nat.sub_add_cancel hn] at hr
      choose b hb using fun j => show ∃ b, f b = a ^ n * (g j : E) from hm j
      have he : ∑ j, f (b j) * rMon w j = 0 := by
        simp_rw [hb, mul_assoc, ← Finset.mul_sum]
        change a ^ n * (∑ j, g j • rMon w j) = _
        rw [hg, mul_zero]
      have hz := hb i
      rw [rLower hd hw b he i, map_zero] at hz
      exact Subtype.ext ((mul_eq_zero.mp hz.symm).resolve_left (pow_ne_zero _ ha))
    simpa [RI] using hi.fintype_card_le_finrank

end

section
/- Saturate a subalgebra inside S with respect to powers of u. -/
private def rSat (D : Subalgebra ℂ S) (hu : u ∈ D) : Subalgebra ℂ S where
  carrier := {x | ∃ k : ℕ, u ^ k * x ∈ D}
  mul_mem' := by
    rintro x y ⟨k,hk⟩ ⟨l,hl⟩
    refine ⟨k+l, ?_⟩
    rw [pow_add, mul_mul_mul_comm]
    exact D.mul_mem hk hl
  add_mem' := by
    rintro x y ⟨k,hk⟩ ⟨l,hl⟩
    refine ⟨k+l, ?_⟩
    rw [pow_add, mul_add, mul_assoc _ _ y, mul_comm (u ^ k) (u ^ l), mul_assoc]
    exact D.add_mem (D.mul_mem (D.pow_mem hu l) hk) (D.mul_mem (D.pow_mem hu k) hl)
  zero_mem' := ⟨0, by simp⟩
  one_mem' := ⟨0, by simp⟩
  algebraMap_mem' := fun c => ⟨0, by simpa using D.algebraMap_mem c⟩

private theorem rSat_in {D : Subalgebra ℂ S} (hu : u ∈ D) :
    D ≤ rSat D hu :=
  fun x hx => ⟨0, by simpa using hx⟩

private theorem rSat_u {D : Subalgebra ℂ S} (hu : u ∈ D) {x : S} (hx : u * x ∈ D) :
    x ∈ rSat D hu :=
  ⟨1, by rwa [pow_one]⟩

private abbrev RJ := Fin 4 ⊕ Fin 3 ⊕ Fin 2

private def rParams (d : Forms) : RJ → S := Sum.elim zv (Sum.elim (ell d) eta)

private def rBase (d : Forms) := Algebra.adjoin ℂ (Set.range (rParams d))

private theorem rParam_mem (d : Forms) (i : RJ) : rParams d i ∈ rBase d :=
  Algebra.subset_adjoin ⟨i,rfl⟩

private theorem rGround_mem (d : Forms) (i : Ix) : ground d i ∈ A d :=
  Algebra.subset_adjoin (.inl (.inl ⟨i,rfl⟩))

private theorem rBase_le (d : Forms) : rBase d ≤ A d := by
  apply Algebra.adjoin_le
  rintro _ ⟨i,rfl⟩
  rcases i with i | i | i
  · exact rGround_mem d (iz i)
  · exact rGround_mem d (il i)
  · exact rGround_mem d (ie i)

private theorem rRange (d : Forms) (w : Fin 2 → S) :
    Algebra.adjoin ℂ (Set.range (Sum.elim w (rParams d))) ≤
      ((MvPolynomial.aeval w : RP (rBase d) →ₐ[rBase d] S).range.restrictScalars ℂ) := by
  apply Algebra.adjoin_le
  rintro _ ⟨i,rfl⟩
  cases i with
  | inl i => exact ⟨MvPolynomial.X i, MvPolynomial.aeval_X w i⟩
  | inr i =>
    let r : rBase d := ⟨_,rParam_mem d i⟩
    exact ⟨MvPolynomial.C r, MvPolynomial.aeval_C w r⟩

private theorem rCoeff_clear (d : Forms)
    (hex : ∀ x ∈ A d, ∃ (k : ℕ) (b : BasePol), MvPolynomial.aeval (ground d) b = u ^ k * x)
    (D : Subalgebra ℂ S) (hD : rBase d ≤ D) (hp : u + 1 ∈ D) (hq : u ^ 8 * jj d ∈ D) :
    ∀ x ∈ A d, ∃ k : ℕ, u ^ k * x ∈ D := by
  have hu : u ∈ D := by simpa using D.sub_mem hp D.one_mem
  have hb : Algebra.adjoin ℂ (Set.range (ground d)) ≤ rSat D hu := by
    apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    rcases i with _ | i | i | _ | i
    · exact rSat_in hu hu
    · exact rSat_in hu (hD (rParam_mem d (.inl i)))
    · exact rSat_in hu (hD (rParam_mem d (.inr (.inl i))))
    · exact ⟨8,hq⟩
    · exact rSat_in hu (hD (rParam_mem d (.inr (.inr i))))
  rw [Algebra.adjoin_range_eq_range_aeval] at hb
  intro x hx
  obtain ⟨k,b,he⟩ := hex x hx
  obtain ⟨l,hl⟩ := hb (show u ^ k * x ∈ (MvPolynomial.aeval (ground d)).range from ⟨b,he⟩)
  exact ⟨l+k, by rwa [pow_add, mul_assoc]⟩

/- Recover the source variables. For the last four coordinates, if C is the
   two by two matrix with rows (s,r), (h,-s), the inverse gives C W - u eta
   and u W + (1-u) C eta. The second recovered entry still has a factor u. -/
private theorem rRecover (D : Subalgebra ℂ S) (ht : ∀ i, src i ∈ D)
    (hz : ∀ i, zv i ∈ D) (hw : ∀ i, wv i ∈ D) (he : ∀ i, eta i ∈ D) :
    ∀ x : S, ∃ k : ℕ, u ^ k * x ∈ D := by
  have hu : u ∈ D := D.sub_mem (D.add_mem (D.pow_mem (ht 0) 2)
    (D.mul_mem (ht 1) (ht 2))) D.one_mem
  have h0 : sx 0 ∈ D := ht 0
  have h1 : sx 1 ∈ D := ht 1
  have h2 : sx 2 ∈ D := ht 2
  have hv (i : Fin 4) : ![sx 3, sx 4, sx 5, sx 6] i ∈ rSat D hu := by
    have hg : gamma src i ∈ D := by
      fin_cases i
      · exact D.pow_mem h1 2
      · exact D.mul_mem h0 h1
      · exact D.mul_mem h0 h2
      · exact D.pow_mem h2 2
    apply rSat_u
    have h := D.sub_mem (hz i) hg
    change gamma src i + u * ![sx 3,sx 4,sx 5,sx 6] i - gamma src i ∈ D at h
    rwa [add_sub_cancel_left] at h
  have h7 : sx 7 ∈ D := by
    rw [show sx 7 = sx 0 * wv 0 + sx 1 * wv 1 - u * eta 0 by
      simp [wv, eta, u, src, norm3]
      ring]
    exact D.sub_mem (D.add_mem (D.mul_mem h0 (hw 0)) (D.mul_mem h1 (hw 1)))
      (D.mul_mem hu (he 0))
  have h8 : sx 8 ∈ rSat D hu := by
    apply rSat_u
    rw [show u * sx 8 = sx 2 * wv 0 - sx 0 * wv 1 - u * eta 1 by
      simp [wv, eta, u, src, norm3]
      ring]
    exact D.sub_mem (D.sub_mem (D.mul_mem h2 (hw 0)) (D.mul_mem h0 (hw 1)))
      (D.mul_mem hu (he 1))
  have h9 : sx 9 ∈ D := by
    rw [show sx 9 = u * wv 0 + (1-u) * (sx 0 * eta 0 + sx 1 * eta 1) by
      simp [wv, eta, u, src, norm3]
      ring]
    exact D.add_mem (D.mul_mem hu (hw 0)) (D.mul_mem (D.sub_mem D.one_mem hu)
      (D.add_mem (D.mul_mem h0 (he 0)) (D.mul_mem h1 (he 1))))
  have h10 : sx 10 ∈ D := by
    rw [show sx 10 = u * wv 1 + (1-u) * (sx 2 * eta 0 - sx 0 * eta 1) by
      simp [wv, eta, u, src, norm3]
      ring]
    exact D.add_mem (D.mul_mem hu (hw 1)) (D.mul_mem (D.sub_mem D.one_mem hu)
      (D.sub_mem (D.mul_mem h2 (he 0)) (D.mul_mem h0 (he 1))))
  have hx (i : Fin 11) : sx i ∈ rSat D hu := by
    fin_cases i
    · exact rSat_in hu h0
    · exact rSat_in hu h1
    · exact rSat_in hu h2
    · exact hv 0
    · exact hv 1
    · exact hv 2
    · exact hv 3
    · exact rSat_in hu h7
    · exact h8
    · exact rSat_in hu h9
    · exact rSat_in hu h10
  intro x
  change x ∈ rSat D hu
  induction x using MvPolynomial.induction_on with
  | C c => exact (rSat D hu).algebraMap_mem c
  | add _ _ h k => exact (rSat D hu).add_mem h k
  | mul_X _ i h => exact (rSat D hu).mul_mem h (hx i)

end

section

/- The correction tau stays in the parameter ring and fixes the origin. -/
private abbrev rMatIn (D : Subalgebra ℂ S) (M : Matrix (Fin 3) (Fin 3) S) :=
  ∀ i j, M i j ∈ D

private theorem rMat_mul {D : Subalgebra ℂ S} {M N : Matrix (Fin 3) (Fin 3) S}
    (h : rMatIn D M) (k : rMatIn D N) : rMatIn D (M * N) := by
  intro i j
  rw [Matrix.mul_apply]
  exact D.sum_mem (fun a _ => D.mul_mem (h i a) (k a j))

private theorem rMat_fix {D : Subalgebra ℂ S} {M : Matrix (Fin 3) (Fin 3) S}
    (h : rMatIn D M) : rMatIn D (correct M) := by
  have hh := rMat_mul h h
  have ht := rMat_mul hh h
  have e : correct M = M*M + M*M + M*M - (M*M*M + M*M*M) := by
    unfold correct
    noncomm_ring
  rw [e]
  intro i j
  exact D.sub_mem (D.add_mem (D.add_mem (hh i j) (hh i j)) (hh i j))
    (D.add_mem (ht i j) (ht i j))

private theorem rTau_mem (D : Subalgebra ℂ S) (hz : ∀ i, zv i ∈ D) (i : Fin 4) :
    tau zv i ∈ D := by
  have hg : rMatIn D (gram zv) := by
    have hw := D.add_mem (D.mul_mem (hz 1) (hz 2)) (D.mul_mem (hz 0) (hz 3))
    intro a b
    fin_cases a <;> fin_cases b
    · exact D.sub_mem D.one_mem hw
    · exact hz 1
    · exact hz 2
    · exact hz 1
    · exact hz 0
    · exact hw
    · exact hz 2
    · exact hw
    · exact hz 3
  have hb : rMatIn D bil := by
    intro a b
    fin_cases a <;> fin_cases b
    · exact D.one_mem
    · exact D.zero_mem
    · exact D.zero_mem
    · exact D.zero_mem
    · exact D.zero_mem
    · exact D.algebraMap_mem (2⁻¹ : ℂ)
    · exact D.zero_mem
    · exact D.algebraMap_mem (2⁻¹ : ℂ)
    · exact D.zero_mem
  have hi : rMatIn D bilInv := by
    have ht : (2 : S) ∈ D := by simp
    intro a b
    fin_cases a <;> fin_cases b
    · exact D.one_mem
    · exact D.zero_mem
    · exact D.zero_mem
    · exact D.zero_mem
    · exact D.zero_mem
    · exact ht
    · exact D.zero_mem
    · exact ht
    · exact D.zero_mem
  have hk := rMat_mul (rMat_fix (rMat_fix (rMat_fix (rMat_mul hg hb)))) hi
  fin_cases i
  · exact hk 1 1
  · exact hk 0 1
  · exact hk 0 2
  · exact hk 2 2

private def rZero : S →+* ℂ := MvPolynomial.eval (fun _ => 0)

private def rDiag : Matrix (Fin 3) (Fin 3) ℂ := !![1,0,0;0,0,0;0,0,0]

private theorem rZero_fix (M : Matrix (Fin 3) (Fin 3) S) (h : rZero.mapMatrix M = rDiag) :
    rZero.mapMatrix (correct M) = rDiag := by
  have he : rDiag * rDiag = rDiag := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [rDiag, Matrix.mul_apply, Fin.sum_univ_succ]
  unfold correct
  rw [map_sub, map_mul, map_mul, map_pow, map_pow, h, pow_succ _ 2, pow_two, he, he,
    map_ofNat, map_ofNat]
  noncomm_ring

private theorem rZero_tau (i : Fin 4) : rZero (tau zv i) = 0 := by
  have hz (j : Fin 4) : rZero (zv j) = 0 := by
    fin_cases j <;> simp [rZero, zv, gamma, src, sx]
  have hp : rZero.mapMatrix (proj3 zv) = rDiag := by
    apply Matrix.ext
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp [RingHom.mapMatrix_apply, proj3,
        gram, bil, hz, rDiag]
  have he := rZero_fix _ (rZero_fix _ (rZero_fix _ hp))
  have hf : rZero.mapMatrix (correct (correct (correct (proj3 zv))) * bilInv) = rDiag := by
    rw [map_mul, he]
    apply Matrix.ext
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp [rDiag, Matrix.mul_apply, Fin.sum_univ_succ, RingHom.mapMatrix_apply, bilInv]
  have h (a b : Fin 3) := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M a b) hf
  fin_cases i
  · exact h 1 1
  · exact h 0 1
  · exact h 0 2
  · exact h 2 2

end

section
/- Lift the equations to polynomials in W over the parameters z, ell, eta. -/
private def rZ (d : Forms) : Fin 4 → rBase d :=
  fun i => ⟨tau zv i, rTau_mem _ (fun j => rParam_mem d (.inl j)) i⟩

private def rL (d : Forms) : Fin 3 → rBase d :=
  fun i => ⟨ell d i, rParam_mem d (.inr (.inl i))⟩

private def rLift (d : Forms) : Binary →+* RP (rBase d) :=
  MvPolynomial.map (MvPolynomial.aeval (rZ d)).toRingHom

private def rSpec (d : Forms) : rBase d →+* ℂ :=
  rZero.comp (rBase d).val.toRingHom

private theorem rLift_ev (d : Forms) (w : Fin 2 → S) (b : Binary) :
    MvPolynomial.aeval w (rLift d b) = subBin (tau zv) w b := by
  rw [rLift, MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.eval₂Hom_map_hom, subBin]
  apply MvPolynomial.eval₂Hom_congr _ rfl rfl
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      MvPolynomial.aeval_C]
    rfl
  · intro i
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      MvPolynomial.aeval_X]
    rfl

private theorem rLift_spec (d : Forms) (w : Fin 2 → ℂ) (b : Binary) :
    MvPolynomial.eval w (MvPolynomial.map (rSpec d) (rLift d b)) = subBin 0 w b := by
  change MvPolynomial.eval w (MvPolynomial.map (rSpec d)
    (MvPolynomial.map (MvPolynomial.aeval (rZ d)).toRingHom b)) = _
  rw [MvPolynomial.map_map, MvPolynomial.eval_map]
  change MvPolynomial.eval₂Hom _ _ _ = _
  unfold subBin
  apply MvPolynomial.eval₂Hom_congr _ rfl rfl
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      MvPolynomial.aeval_C]
    change rZero (MvPolynomial.C c) = c
    exact MvPolynomial.eval_C _
  · intro i
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      MvPolynomial.aeval_X]
    exact rZero_tau i

private theorem rSpec_L (d : Forms) (h : Good d) (i : Fin 3) : rSpec d (rL d i) = 0 := by
  have hw : (fun i => rZero (wv i)) = 0 := by
    funext j
    fin_cases j <;> simp [rZero,wv,sx]
  have hl : rZero (src i) = 0 := by fin_cases i <;> simp [rZero, src, sx]
  change rZero (src i - subSrc (d.F i)) = 0
  rw [map_sub, hl, subSrc, subBin, MvPolynomial.map_eval₂Hom, hw]
  let f : B →+* ℂ := rZero.comp (MvPolynomial.aeval (tau zv)).toRingHom
  have hc := (h.2.1 i).map f
  have hz : MvPolynomial.eval 0 (MvPolynomial.map f (d.F i)) = 0 := by
    rw [MvPolynomial.eval_zero]
    exact hc.coeff_eq_zero (d := 0) (by simp)
  rw [MvPolynomial.eval_map] at hz
  exact sub_eq_zero.mpr hz.symm

/- At the origin, Good on the unit vector (1,0,0) forces Q to be Y^8.
   The other leading form is nonzero at (1,0), so it leads with X^14. -/
private theorem rAxes {p : RP ℂ} (hp : p.IsHomogeneous 14)
    (he : MvPolynomial.eval ![1,0] p ≠ 0) : ro.degree p = Finsupp.single 0 14 := by
  have hx {d : RD} (hd : d ∈ p.support) : d 0 + d 1 = 14 := by
    rw [← rd_sum]
    exact (hp.degree_eq_sum_deg_support hd).symm
  have hu {d : RD} (hd : d ∈ p.support) (h1 : d 1 = 0) : d = Finsupp.single 0 14 := by
    have h := hx hd
    apply Finsupp.ext
    intro i
    fin_cases i <;> simp <;> omega
  have hv : Finsupp.single 0 14 ∈ p.support := by
    by_contra hn
    apply he
    rw [MvPolynomial.eval_eq']
    apply Finset.sum_eq_zero
    intro d hd
    have h1 : d 1 ≠ 0 := fun h => hn ((hu hd h) ▸ hd)
    simp [Fin.prod_univ_two, zero_pow h1]
  apply ro.toSyn.injective
  refine le_antisymm (MonomialOrder.degree_le_iff.mpr ?_) (MonomialOrder.le_degree hv)
  intro d hd
  by_cases h1 : d 1 = 0
  · rw [hu hd h1]
  have h := hx hd
  apply le_of_lt
  apply MonomialOrder.lex_lt_iff.mpr
  apply Finsupp.Lex.lt_iff.mpr
  refine ⟨0, fun j hj => by omega, ?_⟩
  change d 0 < (Finsupp.single (0 : Fin 2) 14 : RD) 0
  rw [Finsupp.single_eq_same]
  omega

private def rP (d : Forms) : RP (rBase d) :=
  norm3 fun i => MvPolynomial.C (rL d i) + rLift d (d.F i)

private def rQ (d : Forms) : RP (rBase d) := rLift d d.G

private theorem rP_deg (d : Forms) (h : Good d) : (rP d).totalDegree ≤ 14 := by
  have ht (i : Fin 3) : (MvPolynomial.C (rL d i) + rLift d (d.F i)).totalDegree ≤ 7 := by
    apply (MvPolynomial.totalDegree_add _ _).trans
    apply max_le
    · rw [MvPolynomial.totalDegree_C]
      decide
    · exact ((h.2.1 i).map (MvPolynomial.aeval (rZ d)).toRingHom).totalDegree_le
  apply (MvPolynomial.totalDegree_add _ _).trans
  apply max_le
  · exact (MvPolynomial.totalDegree_pow _ 2).trans (Nat.mul_le_mul_left 2 (ht 0))
  · exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (ht 1) (ht 2))

private theorem rQ_deg (d : Forms) (h : Good d) : (rQ d).totalDegree ≤ 8 :=
  (h.1.map (MvPolynomial.aeval (rZ d)).toRingHom).totalDegree_le

private theorem rQ_spec (d : Forms) (h : Good d) :
    MvPolynomial.map (rSpec d) (rQ d) = MvPolynomial.X 1 ^ 8 := by
  apply MvPolynomial.funext
  intro w
  have he := (h.2.2.2 ![1,0,0] w (by simp [norm3])).1
  have hg : gamma ![1,0,0] = (0 : Fin 4 → ℂ) := by
    funext i
    fin_cases i <;> simp [gamma]
  rw [rQ, rLift_spec, ← hg, he]
  simp [beta]
  ring

private theorem rP_spec (d : Forms) (h : Good d) :
    ro.degree (MvPolynomial.map (rSpec d) (rP d)) = Finsupp.single 0 14 := by
  have hh (i : Fin 3) :
      (MvPolynomial.map (rSpec d) (rLift d (d.F i))).IsHomogeneous 7 :=
    ((h.2.1 i).map (MvPolynomial.aeval (rZ d)).toRingHom).map (rSpec d)
  simp only [rP, norm3, map_add, map_mul, map_pow, MvPolynomial.map_C,
    rSpec_L d h, map_zero, zero_add]
  apply rAxes
  · exact ((hh 0).pow 2).add ((hh 1).mul (hh 2))
  · simp only [map_add, map_mul, map_pow, rLift_spec]
    apply h.2.2.1 0 ![1,0]
    · intro he
      simpa using congrFun he 0
    · rw [← rLift_spec d, ← show rQ d = rLift d d.G from rfl, rQ_spec d h]
      simp

private theorem rDet_actual (d : Forms) (h : Good d) (s : Finset RD) :
    (rMat (rP d) (rQ d) s).det ≠ 0 := by
  refine rDet _ _ (rSpec d) (rP_spec d h) ?_ s
  rw [rQ_spec d h, MonomialOrder.degree_pow, MonomialOrder.degree_X]
  apply Finsupp.ext
  intro i
  fin_cases i <;> simp

private theorem rP_ev (d : Forms) : MvPolynomial.aeval wv (rP d) = u + 1 := by
  simp only [rP, norm3, map_add, map_pow, map_mul, MvPolynomial.aeval_C, rLift_ev]
  have hx (i : Fin 3) : algebraMap (rBase d) S (rL d i) +
      subBin (tau zv) wv (d.F i) = src i :=
    sub_add_cancel _ _
  rw [hx, hx, hx, u, sub_add_cancel]
  rfl

private theorem rQ_ev (d : Forms) (hd : ExactDiv d) :
    MvPolynomial.aeval wv (rQ d) = u ^ 8 * jj d := by
  rw [rQ, rLift_ev]
  exact hd.1

end

section
/- The eleven parameters and variables together give an algebraic extension.
   Transcendence degree then gives independence of W over the nine parameters. -/
private theorem rJoint (d : Forms) :
    Function.Injective (MvPolynomial.aeval wv : RP (rBase d) →ₐ[rBase d] S) ∧
      ∀ x : S, ∃ k : ℕ, u ^ k * x ∈
        (MvPolynomial.aeval wv : RP (rBase d) →ₐ[rBase d] S).range := by
  let g := Sum.elim wv (rParams d)
  let D := Algebra.adjoin ℂ (Set.range g)
  have hw (i : Fin 2) : wv i ∈ D := Algebra.subset_adjoin ⟨Sum.inl i, rfl⟩
  have hr (j : RJ) : rParams d j ∈ D := Algebra.subset_adjoin ⟨Sum.inr j, rfl⟩
  have hrd : rBase d ≤ D := by
    apply Algebra.adjoin_le
    rintro _ ⟨j,rfl⟩
    exact hr j
  have he (b : RP (rBase d)) : MvPolynomial.aeval wv b ∈ D := by
    induction b using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.aeval_C]
      exact hrd c.property
    | add b c hb hc =>
      rw [map_add]
      exact D.add_mem hb hc
    | mul_X b i hb =>
      rw [map_mul, MvPolynomial.aeval_X]
      exact D.mul_mem hb (hw i)
  have ht (i : Fin 3) : src i ∈ D := by
    have hf := he (rLift d (d.F i))
    rw [rLift_ev] at hf
    have hl : ell d i ∈ D := hr (.inr (.inl i))
    have hh := D.add_mem hl hf
    change src i - subSrc (d.F i) + subSrc (d.F i) ∈ D at hh
    rwa [sub_add_cancel] at hh
  have hc := rRecover D ht (fun i => hr (.inl i)) hw (fun i => hr (.inr (.inr i)))
  have hu : u ∈ D := D.sub_mem (D.add_mem (D.pow_mem (ht 0) 2)
    (D.mul_mem (ht 1) (ht 2))) D.one_mem
  have hAlg : Algebra.IsAlgebraic D S := by
    constructor
    intro x
    obtain ⟨k,hk⟩ := hc x
    let a : D := ⟨u ^ k, D.pow_mem hu k⟩
    have ha : a ≠ 0 := fun e => pow_ne_zero k u_nz (congrArg Subtype.val e)
    apply IsAlgebraic.of_smul (y := a) (mem_nonZeroDivisors_of_ne_zero ha)
    exact (isIntegral_algebraMap (x := (⟨u ^ k * x,hk⟩ : D))).isAlgebraic
  have hd : Cardinal.mk (Fin 2 ⊕ RJ) ≤ Algebra.trdeg ℂ S := by
    rw [MvPolynomial.trdeg_of_isDomain]
    simp [RJ, Cardinal.mk_fintype]
  have hi : AlgebraicIndependent ℂ g :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℂ g hd).1
  refine ⟨algebraicIndependent_iff_injective_aeval.mp
    (AlgebraicIndependent.sumElim_iff.mp hi).2, ?_⟩
  intro x
  obtain ⟨k,hk⟩ := hc x
  exact ⟨k, rRange d wv hk⟩

private theorem rFinish (d : Forms) (h : Good d) (hd : ExactDiv d)
    (hf : Module.Finite (A d) S)
    (hex : ∀ x ∈ A d, ∃ (k : ℕ) (b : BasePol), MvPolynomial.aeval (ground d) b = u ^ k * x) :
    Module.finrank (A d) S = 112 := by
  obtain ⟨hi,hs⟩ := rJoint d
  have hu : u ∈ A d := rGround_mem d iu
  have hj : jj d ∈ A d := rGround_mem d ij
  refine rRank (rBase d) (A d) (rBase_le d) hf wv u u_nz hu hi hs
    (rP d) (rQ d) (rP_deg d h) (rQ_deg d h) (rDet_actual d h) ?_ ?_ ?_ ?_
  · rw [rP_ev]
    exact (A d).add_mem hu (A d).one_mem
  · rw [rQ_ev d hd]
    exact (A d).mul_mem ((A d).pow_mem hu _) hj
  · rw [rP_ev, rQ_ev d hd]
    let w : Fin 2 → S := ![u+1, u^8 * jj d]
    let D := (MvPolynomial.aeval w : RP (rBase d) →ₐ[rBase d] S).range.restrictScalars ℂ
    apply rCoeff_clear d hex D
    · intro x hx
      let r : rBase d := ⟨x,hx⟩
      exact ⟨MvPolynomial.C r, MvPolynomial.aeval_C w r⟩
    · exact ⟨MvPolynomial.X 0, MvPolynomial.aeval_X w 0⟩
    · exact ⟨MvPolynomial.X 1, MvPolynomial.aeval_X w 1⟩
  · rw [rP_ev]
    refine ⟨MvPolynomial.X 0 - 1, ?_⟩
    change MvPolynomial.aeval _ (MvPolynomial.X (R := rBase d) (0 : Fin 2) - 1) = u
    rw [map_sub, map_one, MvPolynomial.aeval_X, Matrix.cons_val_zero, add_sub_cancel_right]

end

theorem rankPart (d : Forms) (h : Good d) (hd : ExactDiv d)
    (hf : Module.Finite (A d) S) : Module.finrank (A d) S = 112 := by
  apply rFinish d h hd hf
  intro x hx
  obtain ⟨_,k,b,hb,_⟩ := all_rel d x hx
  exact ⟨k,b,hb⟩

theorem flatPart (d : Forms) (h : Good d) (hd : ExactDiv d)
    (hf : Module.Finite (A d) S) : Module.Flat (A d) S :=
  flatCriterion d hf (rankPart d h hd hf) (fiberPart d h hd hf)

theorem not_main : ¬ (type_of% @main) := by
  intro H
  obtain ⟨d, h, hd⟩ := makeForms
  have hf := finitePart d h hd
  obtain ⟨m, hm⟩ := H ℂ 11 (A d) hf (flatPart d h hd hf)
  exact nonpoly d hf m hm

end
end OMA.S_mo_309256
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_309256.main) := OMA.S_mo_309256.not_main
