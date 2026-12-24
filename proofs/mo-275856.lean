import OMAStatements.S_mo_275856
import Mathlib
-- Credit: @pankajarm
-- Proof: explicit Koszul 2-extensions on the 9-open affine cover, a Cech-type Ext^2 invariant
-- (coefficient of u^-1 v^-1 of the obstruction class), and vanishing of module maps via monomials.

namespace OMA.S_mo_275856.Pf
open OMA.S_mo_275856

variable {K : Type} [Field K]

theorem lp_ext {f g : LaurentPoly K} (h : ∀ p q, f.coeff p q = g.coeff p q) : f = g := by
  cases f; cases g; congr; funext p q; exact h p q

theorem sec_ext {a b : ℤ} {U : OpenX} {x y : (lineBundle (K := K) a b).sec U}
    (h : ∀ p q, x.1.coeff p q = y.1.coeff p q) : x = y := Subtype.ext (lp_ext h)

instance secAdd (F : QcohSheaf K) (U : OpenX) : Add (F.sec U) := ⟨F.add U⟩
instance secZero (F : QcohSheaf K) (U : OpenX) : Zero (F.sec U) := ⟨F.zero U⟩
instance secNeg (F : QcohSheaf K) (U : OpenX) : Neg (F.sec U) := ⟨F.neg U⟩

instance secGrp (F : QcohSheaf K) (U : OpenX) : AddCommGroup (F.sec U) where
  add_assoc := F.add_assoc U
  zero_add := F.zero_add U
  add_zero x := by
    show F.add U x (F.zero U) = x
    rw [F.add_comm]; exact F.zero_add U x
  neg_add_cancel := F.add_left_neg U
  add_comm := F.add_comm U
  nsmul := nsmulRec
  zsmul := zsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl

theorem add_eq (F : QcohSheaf K) (U : OpenX) (x y : F.sec U) : F.add U x y = x + y := rfl
theorem zero_eq (F : QcohSheaf K) (U : OpenX) : F.zero U = 0 := rfl
theorem neg_eq (F : QcohSheaf K) (U : OpenX) (x : F.sec U) : F.neg U x = -x := rfl

def homAdd {F G : QcohSheaf K} (φ : SheafHom F G) (U : OpenX) : F.sec U →+ G.sec U :=
  AddMonoidHom.mk' (φ.app U) (φ.app_add U)

def resAdd (F : QcohSheaf K) {U V : OpenX} (h : SubOpen U V) : F.sec U →+ F.sec V :=
  AddMonoidHom.mk' (F.res h) (F.res_add h)

theorem app_sub {F G : QcohSheaf K} (φ : SheafHom F G) (U : OpenX) (x y : F.sec U) :
    φ.app U (x - y) = φ.app U x - φ.app U y := (homAdd φ U).map_sub x y
theorem app_zero {F G : QcohSheaf K} (φ : SheafHom F G) (U : OpenX) :
    φ.app U 0 = 0 := (homAdd φ U).map_zero
theorem app_add' {F G : QcohSheaf K} (φ : SheafHom F G) (U : OpenX) (x y : F.sec U) :
    φ.app U (x + y) = φ.app U x + φ.app U y := φ.app_add U x y
theorem app_neg {F G : QcohSheaf K} (φ : SheafHom F G) (U : OpenX) (x : F.sec U) :
    φ.app U (-x) = -φ.app U x := (homAdd φ U).map_neg x
theorem res_sub (F : QcohSheaf K) {U V : OpenX} (h : SubOpen U V) (x y : F.sec U) :
    F.res h (x - y) = F.res h x - F.res h y := (resAdd F h).map_sub x y
theorem res_zero (F : QcohSheaf K) {U V : OpenX} (h : SubOpen U V) :
    F.res h 0 = 0 := (resAdd F h).map_zero
theorem res_add' (F : QcohSheaf K) {U V : OpenX} (h : SubOpen U V) (x y : F.sec U) :
    F.res h (x + y) = F.res h x + F.res h y := F.res_add h x y

/-! coefficient lemmas for line bundles -/
section coeffs
variable {a b : ℤ} {U : OpenX}
theorem c_add (x y : (lineBundle (K := K) a b).sec U) (p q : ℤ) :
    (x + y).1.coeff p q = x.1.coeff p q + y.1.coeff p q := rfl
theorem c_neg (x : (lineBundle (K := K) a b).sec U) (p q : ℤ) :
    (-x).1.coeff p q = -x.1.coeff p q := rfl
theorem c_sub (x y : (lineBundle (K := K) a b).sec U) (p q : ℤ) :
    (x - y).1.coeff p q = x.1.coeff p q - y.1.coeff p q := by
  show x.1.coeff p q + -y.1.coeff p q = _; ring
theorem c_zero (p q : ℤ) : (0 : (lineBundle (K := K) a b).sec U).1.coeff p q = 0 := rfl
theorem c_res {V : OpenX} (h : SubOpen U V) (x : (lineBundle (K := K) a b).sec U) (p q : ℤ) :
    ((lineBundle a b).res h x).1.coeff p q = x.1.coeff p q := rfl
end coeffs


/-! shifted Laurent polynomials and monomial homs -/
def shiftLP (s t : ℤ) (c : K) (f : LaurentPoly K) : LaurentPoly K where
  coeff p q := c * f.coeff (p - s) (q - t)
  has_bound := by
    obtain ⟨B, hB⟩ := f.has_bound
    refine ⟨B + s.natAbs + t.natAbs, fun p q h => ?_⟩
    rw [hB, mul_zero]; omega

theorem inOpen1_shift {a a' s : ℤ} (o : Open1) (hs : 0 ≤ s) (ha : a + s ≤ a') (p : ℤ) :
    inOpen1 a o (p - s) → inOpen1 a' o p := by
  intro h; cases o <;> simp only [inOpen1] at h ⊢ <;> omega

def monoHom (a b a' b' s t : ℤ) (c : K) (hs : 0 ≤ s) (ha : a + s ≤ a') (ht : 0 ≤ t)
    (hb : b + t ≤ b') : SheafHom (lineBundle (K := K) a b) (lineBundle a' b') where
  app U x := ⟨shiftLP s t c x.1, fun p q h => by
      have h' : x.1.coeff (p - s) (q - t) ≠ 0 := fun h0 => h (by simp [shiftLP, h0])
      obtain ⟨h1, h2⟩ := x.2 _ _ h'
      exact ⟨inOpen1_shift _ hs ha p h1, inOpen1_shift _ ht hb q h2⟩⟩
  app_add U x y := sec_ext fun p q => by
    show c * (x.1.coeff (p - s) (q - t) + y.1.coeff (p - s) (q - t)) = _
    rw [mul_add]; rfl
  app_smul U r x := sec_ext fun p q => by
    show c * (r * x.1.coeff (p - s) (q - t)) = r * (c * x.1.coeff (p - s) (q - t))
    ring
  app_actU h x := sec_ext fun p q => by
    show c * x.1.coeff (p - s - 1) (q - t) = c * x.1.coeff (p - 1 - s) (q - t)
    rw [sub_right_comm]
  app_actUInv h x := sec_ext fun p q => by
    show c * x.1.coeff (p - s + 1) (q - t) = c * x.1.coeff (p + 1 - s) (q - t)
    rw [sub_add_eq_add_sub]
  app_actV h x := sec_ext fun p q => by
    show c * x.1.coeff (p - s) (q - t - 1) = c * x.1.coeff (p - s) (q - 1 - t)
    rw [sub_right_comm q]
  app_actVInv h x := sec_ext fun p q => by
    show c * x.1.coeff (p - s) (q - t + 1) = c * x.1.coeff (p - s) (q + 1 - t)
    rw [sub_add_eq_add_sub q]
  app_res h x := rfl

theorem c_mono {a b a' b' s t : ℤ} {c : K} {hs : 0 ≤ s} {ha : a + s ≤ a'} {ht : 0 ≤ t}
    {hb : b + t ≤ b'} {U : OpenX} (x : (lineBundle (K := K) a b).sec U) (p q : ℤ) :
    ((monoHom a b a' b' s t c hs ha ht hb).app U x).1.coeff p q = c * x.1.coeff (p - s) (q - t) :=
  rfl

/-! combinators -/
section comb
variable {F G H : QcohSheaf K}

def idH (F : QcohSheaf K) : SheafHom F F where
  app _ x := x
  app_add _ _ _ := rfl
  app_smul _ _ _ := rfl
  app_actU _ _ := rfl
  app_actUInv _ _ := rfl
  app_actV _ _ := rfl
  app_actVInv _ _ := rfl
  app_res _ _ := rfl

def compH (ψ : SheafHom G H) (φ : SheafHom F G) : SheafHom F H where
  app U x := ψ.app U (φ.app U x)
  app_add U x y := by rw [φ.app_add, ψ.app_add]
  app_smul U r x := by rw [φ.app_smul, ψ.app_smul]
  app_actU h x := by rw [φ.app_actU, ψ.app_actU]
  app_actUInv h x := by rw [φ.app_actUInv, ψ.app_actUInv]
  app_actV h x := by rw [φ.app_actV, ψ.app_actV]
  app_actVInv h x := by rw [φ.app_actVInv, ψ.app_actVInv]
  app_res h x := by rw [φ.app_res, ψ.app_res]

def pairH (φ : SheafHom F G) (ψ : SheafHom F H) : SheafHom F (directSum G H) where
  app U x := (φ.app U x, ψ.app U x)
  app_add U x y := Prod.ext (φ.app_add U x y) (ψ.app_add U x y)
  app_smul U r x := Prod.ext (φ.app_smul U r x) (ψ.app_smul U r x)
  app_actU h x := Prod.ext (φ.app_actU h x) (ψ.app_actU h x)
  app_actUInv h x := Prod.ext (φ.app_actUInv h x) (ψ.app_actUInv h x)
  app_actV h x := Prod.ext (φ.app_actV h x) (ψ.app_actV h x)
  app_actVInv h x := Prod.ext (φ.app_actVInv h x) (ψ.app_actVInv h x)
  app_res h x := Prod.ext (φ.app_res h x) (ψ.app_res h x)

def fstH : SheafHom (directSum F G) F where
  app _ x := x.1
  app_add _ _ _ := rfl
  app_smul _ _ _ := rfl
  app_actU _ _ := rfl
  app_actUInv _ _ := rfl
  app_actV _ _ := rfl
  app_actVInv _ _ := rfl
  app_res _ _ := rfl

def sndH : SheafHom (directSum F G) G where
  app _ x := x.2
  app_add _ _ _ := rfl
  app_smul _ _ _ := rfl
  app_actU _ _ := rfl
  app_actUInv _ _ := rfl
  app_actV _ _ := rfl
  app_actVInv _ _ := rfl
  app_res _ _ := rfl

def copairH (φ : SheafHom F H) (ψ : SheafHom G H) : SheafHom (directSum F G) H where
  app U x := H.add U (φ.app U x.1) (ψ.app U x.2)
  app_add U x y := by
    show H.add U (φ.app U (F.add U x.1 y.1)) (ψ.app U (G.add U x.2 y.2)) = _
    rw [φ.app_add, ψ.app_add]; simp only [add_eq]; abel
  app_smul U r x := by
    show H.add U (φ.app U (F.smul U r x.1)) (ψ.app U (G.smul U r x.2)) = _
    rw [φ.app_smul, ψ.app_smul, H.smul_add]
  app_actU h x := by
    show H.add _ (φ.app _ (F.actU h x.1)) (ψ.app _ (G.actU h x.2)) = _
    rw [φ.app_actU, ψ.app_actU, H.actU_add]
  app_actUInv h x := by
    show H.add _ (φ.app _ (F.actUInv h x.1)) (ψ.app _ (G.actUInv h x.2)) = _
    rw [φ.app_actUInv, ψ.app_actUInv, H.actUInv_add]
  app_actV h x := by
    show H.add _ (φ.app _ (F.actV h x.1)) (ψ.app _ (G.actV h x.2)) = _
    rw [φ.app_actV, ψ.app_actV, H.actV_add]
  app_actVInv h x := by
    show H.add _ (φ.app _ (F.actVInv h x.1)) (ψ.app _ (G.actVInv h x.2)) = _
    rw [φ.app_actVInv, ψ.app_actVInv, H.actVInv_add]
  app_res h x := by
    show H.add _ (φ.app _ (F.res h x.1)) (ψ.app _ (G.res h x.2)) = _
    rw [φ.app_res, ψ.app_res, H.res_add]

def prodMap {F' G' : QcohSheaf K} (φ : SheafHom F G) (ψ : SheafHom F' G') :
    SheafHom (directSum F F') (directSum G G') :=
  pairH (compH φ fstH) (compH ψ sndH)

theorem pairH_app (φ : SheafHom F G) (ψ : SheafHom F H) (U : OpenX) (x : F.sec U) :
    (pairH φ ψ).app U x = (φ.app U x, ψ.app U x) := rfl
theorem copairH_app (φ : SheafHom F H) (ψ : SheafHom G H) (U : OpenX) (x : (directSum F G).sec U) :
    (copairH φ ψ).app U x = φ.app U x.1 + ψ.app U x.2 := rfl
theorem compH_app (ψ : SheafHom G H) (φ : SheafHom F G) (U : OpenX) (x : F.sec U) :
    (compH ψ φ).app U x = ψ.app U (φ.app U x) := rfl
theorem prodMap_app {F' G' : QcohSheaf K} (φ : SheafHom F G) (ψ : SheafHom F' G') (U : OpenX)
    (x : (directSum F F').sec U) : (prodMap φ ψ).app U x = (φ.app U x.1, ψ.app U x.2) := rfl
end comb


/-! Koszul lemmas at the coefficient level -/
def lpIte (P : ℤ → ℤ → Prop) [∀ p q, Decidable (P p q)] (s t : ℤ) (f : LaurentPoly K) :
    LaurentPoly K where
  coeff p q := if P p q then f.coeff (p + s) (q + t) else 0
  has_bound := by
    obtain ⟨B, hB⟩ := f.has_bound
    refine ⟨B + s.natAbs + t.natAbs, fun p q h => ?_⟩
    split_ifs
    · exact hB _ _ (by omega)
    · rfl

theorem kx1 (a a' b : ℤ) (ha : a' = a + 1) (W : OpenX) (d : LaurentPoly K)
    (hd : InLineBundle a' b W d) : ∃ f g : LaurentPoly K, InLineBundle a b W f ∧
      InLineBundle a b W g ∧ ∀ p q, d.coeff p q = f.coeff p q + g.coeff (p - 1) q := by
  refine ⟨lpIte (fun p _ => ¬ (W.1 = .u1 ∧ p = a')) 0 0 d,
    lpIte (fun p _ => W.1 = .u1 ∧ p = a) 1 0 d, ?_, ?_, ?_⟩
  · intro p q hne
    simp only [lpIte] at hne
    split_ifs at hne with hc
    · exact absurd rfl hne
    · simp only [add_zero] at hne
      obtain ⟨h1, h2⟩ := hd p q hne
      refine ⟨?_, h2⟩
      rcases W with ⟨w1, w2⟩
      cases w1 <;> simp only [inOpen1] at h1 ⊢ <;> simp at hc <;> omega
  · intro p q hne
    simp only [lpIte] at hne
    split_ifs at hne with hc
    · simp only [add_zero] at hne
      obtain ⟨-, h2⟩ := hd _ q hne
      refine ⟨?_, h2⟩
      rw [hc.1, hc.2]; simp only [inOpen1]; exact le_refl a
    · exact absurd rfl hne
  · intro p q
    simp only [lpIte, add_zero, sub_add_cancel]
    by_cases hc : W.1 = .u1 ∧ p = a'
    · rw [if_neg (not_not.mpr hc), if_pos ⟨hc.1, by have := hc.2; omega⟩, zero_add]
    · rw [if_pos hc, if_neg (fun h' => hc ⟨h'.1, by have := h'.2; omega⟩), add_zero]

theorem ky1 (a b b' : ℤ) (hb : b' = b + 1) (W : OpenX) (d : LaurentPoly K)
    (hd : InLineBundle a b' W d) : ∃ f g : LaurentPoly K, InLineBundle a b W f ∧
      InLineBundle a b W g ∧ ∀ p q, d.coeff p q = f.coeff p q + g.coeff p (q - 1) := by
  refine ⟨lpIte (fun _ q => ¬ (W.2 = .u1 ∧ q = b')) 0 0 d,
    lpIte (fun _ q => W.2 = .u1 ∧ q = b) 0 1 d, ?_, ?_, ?_⟩
  · intro p q hne
    simp only [lpIte] at hne
    split_ifs at hne with hc
    · exact absurd rfl hne
    · simp only [add_zero] at hne
      obtain ⟨h1, h2⟩ := hd p q hne
      refine ⟨h1, ?_⟩
      rcases W with ⟨w1, w2⟩
      cases w2 <;> simp only [inOpen1] at h2 ⊢ <;> simp at hc <;> omega
  · intro p q hne
    simp only [lpIte] at hne
    split_ifs at hne with hc
    · simp only [add_zero] at hne
      obtain ⟨h1, -⟩ := hd p _ hne
      refine ⟨h1, ?_⟩
      rw [hc.1, hc.2]; simp only [inOpen1]; exact le_refl b
    · exact absurd rfl hne
  · intro p q
    simp only [lpIte, add_zero, sub_add_cancel]
    by_cases hc : W.2 = .u1 ∧ q = b'
    · rw [if_neg (not_not.mpr hc), if_pos ⟨hc.1, by have := hc.2; omega⟩, zero_add]
    · rw [if_pos hc, if_neg (fun h' => hc ⟨h'.1, by have := h'.2; omega⟩), add_zero]

theorem kx2 (a a' b : ℤ) (ha : a' = a + 1) (W : OpenX) (f g : LaurentPoly K)
    (hf : InLineBundle a' b W f) (hg : InLineBundle a' b W g)
    (h : ∀ p q, f.coeff p q + g.coeff (p - 1) q = 0) : InLineBundle a b W g := by
  intro p q hne
  obtain ⟨h1, h2⟩ := hg p q hne
  refine ⟨?_, h2⟩
  have hf' : f.coeff (p + 1) q ≠ 0 := by
    have := h (p + 1) q
    rw [add_sub_cancel_right] at this
    intro h0; rw [h0, zero_add] at this; exact hne this
  obtain ⟨h3, -⟩ := hf _ _ hf'
  rcases W with ⟨w1, w2⟩
  cases w1 <;> simp only [inOpen1] at h1 h3 ⊢ <;> omega

theorem ky2 (a b b' : ℤ) (hb : b' = b + 1) (W : OpenX) (f g : LaurentPoly K)
    (hf : InLineBundle a b' W f) (hg : InLineBundle a b' W g)
    (h : ∀ p q, f.coeff p q + g.coeff p (q - 1) = 0) : InLineBundle a b W g := by
  intro p q hne
  obtain ⟨h1, h2⟩ := hg p q hne
  refine ⟨h1, ?_⟩
  have hf' : f.coeff p (q + 1) ≠ 0 := by
    have := h p (q + 1)
    rw [add_sub_cancel_right] at this
    intro h0; rw [h0, zero_add] at this; exact hne this
  obtain ⟨-, h3⟩ := hf _ _ hf'
  rcases W with ⟨w1, w2⟩
  cases w2 <;> simp only [inOpen1] at h2 h3 ⊢ <;> omega

theorem kcomb (a a' b b' : ℤ) (W : OpenX) (f : LaurentPoly K)
    (h1 : InLineBundle a b' W f) (h2 : InLineBundle a' b W f) : InLineBundle a b W f :=
  fun p q hne => ⟨(h1 p q hne).1, (h2 p q hne).2⟩


theorem czero' {a b : ℤ} {U : OpenX} (p q : ℤ) :
    ((lineBundle (K := K) a b).zero U).1.coeff p q = 0 := rfl

theorem ds_zero (F G : QcohSheaf K) (U : OpenX) :
    (directSum F G).zero U = (F.zero U, G.zero U) := rfl

/-! Koszul homs -/
def xInH (a a' b : ℤ) (h : a' = a + 1) :
    SheafHom (lineBundle (K := K) a b) (directSum (lineBundle a' b) (lineBundle a' b)) :=
  pairH (monoHom a b a' b 1 0 (-1) zero_le_one (by omega) le_rfl (by omega))
    (monoHom a b a' b 0 0 1 le_rfl (by omega) le_rfl (by omega))

def yInH (a b b' : ℤ) (h : b' = b + 1) :
    SheafHom (lineBundle (K := K) a b) (directSum (lineBundle a b') (lineBundle a b')) :=
  pairH (monoHom a b a b' 0 1 (-1) le_rfl (by omega) zero_le_one (by omega))
    (monoHom a b a b' 0 0 1 le_rfl (by omega) le_rfl (by omega))

def xOutH (a a' b : ℤ) (h : a' = a + 1) :
    SheafHom (directSum (lineBundle (K := K) a b) (lineBundle a b)) (lineBundle a' b) :=
  copairH (monoHom a b a' b 0 0 1 le_rfl (by omega) le_rfl (by omega))
    (monoHom a b a' b 1 0 1 zero_le_one (by omega) le_rfl (by omega))

def yOutH (a b b' : ℤ) (h : b' = b + 1) :
    SheafHom (directSum (lineBundle (K := K) a b) (lineBundle a b)) (lineBundle a b') :=
  copairH (monoHom a b a b' 0 0 1 le_rfl (by omega) le_rfl (by omega))
    (monoHom a b a b' 0 1 1 le_rfl (by omega) zero_le_one (by omega))

/-! The middle extension -/
def mUH : SheafHom (lineBundle (K := K) (-2) (-1)) (lineBundle (-1) (-1)) :=
  monoHom (-2) (-1) (-1) (-1) 1 0 1 zero_le_one (by norm_num) le_rfl (by norm_num)
def mNH : SheafHom (lineBundle (K := K) (-2) (-1)) (lineBundle (-1) (-1)) :=
  monoHom (-2) (-1) (-1) (-1) 0 0 (-1) le_rfl (by norm_num) le_rfl (by norm_num)

/-! The extension E1 -/
def E1 : TwoExt (lineBundle (K := K) (-2) (-2)) (lineBundle 0 0) where
  M := directSum (lineBundle (-2) (-1)) (lineBundle (-2) (-1))
  N := directSum (lineBundle (-1) 0) (lineBundle (-1) 0)
  alpha := yInH (-2) (-2) (-1) (by norm_num)
  beta := compH (xInH (-2) (-1) 0 (by norm_num)) (yOutH (-2) (-1) 0 (by norm_num))
  gamma := xOutH (-1) 0 0 (by norm_num)
  alpha_inj U x y h := sec_ext fun p q => by
    have := congrArg (fun z => z.2.1.coeff p q) h
    dsimp only [compH, pairH, copairH, monoHom, shiftLP, xInH, xOutH, yInH, yOutH, lineBundle, directSum, fstH, sndH, prodMap, idH, mUH, mNH] at this; simp only [sub_zero, one_mul] at this; exact this
  beta_alpha U x := Prod.ext (sec_ext fun p q => by dsimp only [compH, pairH, copairH, monoHom, shiftLP, xInH, xOutH, yInH, yOutH, lineBundle, directSum, fstH, sndH, prodMap, idH, mUH, mNH]; simp only [sub_zero, c_add, c_neg]; ring)
    (sec_ext fun p q => by dsimp only [compH, pairH, copairH, monoHom, shiftLP, xInH, xOutH, yInH, yOutH, lineBundle, directSum, fstH, sndH, prodMap, idH, mUH, mNH]; simp only [sub_zero, c_add, c_neg]; ring)
  exact_M U m hm := by
    have h2 : ∀ p q, m.1.1.coeff p q + m.2.1.coeff p (q - 1) = 0 := fun p q => by
      have := congrArg (fun z => z.2.1.coeff p q) hm
      dsimp only [compH, pairH, copairH, monoHom, shiftLP, xInH, xOutH, yInH, yOutH, lineBundle, directSum, fstH, sndH, prodMap, idH, mUH, mNH] at this; simp only [sub_zero, one_mul] at this; exact this
    refine ⟨⟨m.2.1, ky2 (-2) (-2) (-1) (by norm_num) U m.1.1 m.2.1 m.1.2 m.2.2 h2⟩,
      Prod.ext (sec_ext fun p q => ?_) (sec_ext fun p q => ?_)⟩
    · dsimp only [compH, pairH, copairH, monoHom, shiftLP, xInH, xOutH, yInH, yOutH, lineBundle, directSum, fstH, sndH, prodMap, idH, mUH, mNH]; simp only [sub_zero, c_add, c_neg]; linear_combination -(h2 p q)
    · dsimp only [compH, pairH, copairH, monoHom, shiftLP, xInH, xOutH, yInH, yOutH, lineBundle, directSum, fstH, sndH, prodMap, idH, mUH, mNH]; simp only [sub_zero, c_add, c_neg]; ring
  gamma_beta U m := sec_ext fun p q => by dsimp only [compH, pairH, copairH, monoHom, shiftLP, xInH, xOutH, yInH, yOutH, lineBundle, directSum, fstH, sndH, prodMap, idH, mUH, mNH]; simp only [sub_zero, c_add, c_neg]; ring
  exact_N U n hn := by
    have h2 : ∀ p q, n.1.1.coeff p q + n.2.1.coeff (p - 1) q = 0 := fun p q => by
      have := congrArg (fun z => z.1.coeff p q) hn
      dsimp only [compH, pairH, copairH, monoHom, shiftLP, xInH, xOutH, yInH, yOutH, lineBundle, directSum, fstH, sndH, prodMap, idH, mUH, mNH] at this; simp only [sub_zero, one_mul] at this; exact this
    have hs := kx2 (-2) (-1) 0 (by norm_num) U n.1.1 n.2.1 n.1.2 n.2.2 h2
    obtain ⟨f, g, hf, hg, hfg⟩ := ky1 (-2) (-1) 0 (by norm_num) U n.2.1 hs
    refine ⟨(⟨f, hf⟩, ⟨g, hg⟩), Prod.ext (sec_ext fun p q => ?_) (sec_ext fun p q => ?_)⟩
    · dsimp only [compH, pairH, copairH, monoHom, shiftLP, xInH, xOutH, yInH, yOutH, lineBundle, directSum, fstH, sndH, prodMap, idH, mUH, mNH]; simp only [sub_zero, c_add, c_neg]; linear_combination (hfg (p - 1) q) - h2 p q
    · dsimp only [compH, pairH, copairH, monoHom, shiftLP, xInH, xOutH, yInH, yOutH, lineBundle, directSum, fstH, sndH, prodMap, idH, mUH, mNH]; simp only [sub_zero, c_add, c_neg]; linear_combination -(hfg p q)
  gamma_surj U d := by
    obtain ⟨f, g, hf, hg, hfg⟩ := kx1 (-1) 0 0 (by norm_num) U d.1 d.2
    exact ⟨(⟨f, hf⟩, ⟨g, hg⟩), sec_ext fun p q => by
      dsimp only [compH, pairH, copairH, monoHom, shiftLP, xInH, xOutH, yInH, yOutH, lineBundle, directSum, fstH, sndH, prodMap, idH, mUH, mNH]; simp only [sub_zero, c_add, c_neg]; linear_combination -(hfg p q)⟩

/-! The extension E2 -/
def E2 : TwoExt (lineBundle (K := K) (-2) (-2)) (lineBundle 0 0) where
  M := directSum (lineBundle (-1) (-2)) (lineBundle (-1) (-2))
  N := directSum (lineBundle 0 (-1)) (lineBundle 0 (-1))
  alpha := xInH (-2) (-1) (-2) (by norm_num)
  beta := compH (yInH 0 (-2) (-1) (by norm_num)) (xOutH (-1) 0 (-2) (by norm_num))
  gamma := yOutH 0 (-1) 0 (by norm_num)
  alpha_inj U x y h := sec_ext fun p q => by
    have := congrArg (fun z => z.2.1.coeff p q) h
    dsimp only [compH, pairH, copairH, monoHom, shiftLP, xInH, xOutH, yInH, yOutH, lineBundle, directSum, fstH, sndH, prodMap, idH, mUH, mNH] at this; simp only [sub_zero, one_mul] at this; exact this
  beta_alpha U x := Prod.ext (sec_ext fun p q => by dsimp only [compH, pairH, copairH, monoHom, shiftLP, xInH, xOutH, yInH, yOutH, lineBundle, directSum, fstH, sndH, prodMap, idH, mUH, mNH]; simp only [sub_zero, c_add, c_neg]; ring)
    (sec_ext fun p q => by dsimp only [compH, pairH, copairH, monoHom, shiftLP, xInH, xOutH, yInH, yOutH, lineBundle, directSum, fstH, sndH, prodMap, idH, mUH, mNH]; simp only [sub_zero, c_add, c_neg]; ring)
  exact_M U m hm := by
    have h2 : ∀ p q, m.1.1.coeff p q + m.2.1.coeff (p - 1) q = 0 := fun p q => by
      have := congrArg (fun z => z.2.1.coeff p q) hm
      dsimp only [compH, pairH, copairH, monoHom, shiftLP, xInH, xOutH, yInH, yOutH, lineBundle, directSum, fstH, sndH, prodMap, idH, mUH, mNH] at this; simp only [sub_zero, one_mul] at this; exact this
    refine ⟨⟨m.2.1, kx2 (-2) (-1) (-2) (by norm_num) U m.1.1 m.2.1 m.1.2 m.2.2 h2⟩,
      Prod.ext (sec_ext fun p q => ?_) (sec_ext fun p q => ?_)⟩
    · dsimp only [compH, pairH, copairH, monoHom, shiftLP, xInH, xOutH, yInH, yOutH, lineBundle, directSum, fstH, sndH, prodMap, idH, mUH, mNH]; simp only [sub_zero, c_add, c_neg]; linear_combination -(h2 p q)
    · dsimp only [compH, pairH, copairH, monoHom, shiftLP, xInH, xOutH, yInH, yOutH, lineBundle, directSum, fstH, sndH, prodMap, idH, mUH, mNH]; simp only [sub_zero, c_add, c_neg]; ring
  gamma_beta U m := sec_ext fun p q => by dsimp only [compH, pairH, copairH, monoHom, shiftLP, xInH, xOutH, yInH, yOutH, lineBundle, directSum, fstH, sndH, prodMap, idH, mUH, mNH]; simp only [sub_zero, c_add, c_neg]; ring
  exact_N U n hn := by
    have h2 : ∀ p q, n.1.1.coeff p q + n.2.1.coeff p (q - 1) = 0 := fun p q => by
      have := congrArg (fun z => z.1.coeff p q) hn
      dsimp only [compH, pairH, copairH, monoHom, shiftLP, xInH, xOutH, yInH, yOutH, lineBundle, directSum, fstH, sndH, prodMap, idH, mUH, mNH] at this; simp only [sub_zero, one_mul] at this; exact this
    have hs := ky2 0 (-2) (-1) (by norm_num) U n.1.1 n.2.1 n.1.2 n.2.2 h2
    obtain ⟨f, g, hf, hg, hfg⟩ := kx1 (-1) 0 (-2) (by norm_num) U n.2.1 hs
    refine ⟨(⟨f, hf⟩, ⟨g, hg⟩), Prod.ext (sec_ext fun p q => ?_) (sec_ext fun p q => ?_)⟩
    · dsimp only [compH, pairH, copairH, monoHom, shiftLP, xInH, xOutH, yInH, yOutH, lineBundle, directSum, fstH, sndH, prodMap, idH, mUH, mNH]; simp only [sub_zero, c_add, c_neg]; linear_combination (hfg p (q - 1)) - h2 p q
    · dsimp only [compH, pairH, copairH, monoHom, shiftLP, xInH, xOutH, yInH, yOutH, lineBundle, directSum, fstH, sndH, prodMap, idH, mUH, mNH]; simp only [sub_zero, c_add, c_neg]; linear_combination -(hfg p q)
  gamma_surj U d := by
    obtain ⟨f, g, hf, hg, hfg⟩ := ky1 0 (-1) 0 (by norm_num) U d.1 d.2
    exact ⟨(⟨f, hf⟩, ⟨g, hg⟩), sec_ext fun p q => by dsimp only [compH, pairH, copairH, monoHom, shiftLP, xInH, xOutH, yInH, yOutH, lineBundle, directSum, fstH, sndH, prodMap, idH, mUH, mNH]; simp only [sub_zero, c_add, c_neg]; linear_combination -(hfg p q)⟩

def Emid : TwoExt (lineBundle (K := K) (-2) (-2)) (lineBundle 0 0) where
  M := directSum (directSum (lineBundle (-1) (-2)) (lineBundle (-1) (-2)))
    (directSum (lineBundle (-2) (-1)) (lineBundle (-2) (-1)))
  N := directSum (directSum (lineBundle (-1) (-1)) (lineBundle (-1) (-1)))
    (directSum (lineBundle (-1) (-1)) (lineBundle (-1) (-1)))
  alpha := pairH (xInH (-2) (-1) (-2) (by norm_num)) (yInH (-2) (-2) (-1) (by norm_num))
  beta := copairH (prodMap (yInH (-1) (-2) (-1) (by norm_num)) (yInH (-1) (-2) (-1) (by norm_num)))
    (pairH (prodMap mUH mUH) (prodMap mNH mNH))
  gamma := compH (xOutH (-1) 0 0 (by norm_num))
    (prodMap (yOutH (-1) (-1) 0 (by norm_num)) (yOutH (-1) (-1) 0 (by norm_num)))
  alpha_inj U x y h := sec_ext fun p q => by
    have := congrArg (fun z => z.1.2.1.coeff p q) h
    dsimp only [compH, pairH, copairH, monoHom, shiftLP, xInH, xOutH, yInH, yOutH, lineBundle, directSum, fstH, sndH, prodMap, idH, mUH, mNH] at this; simp only [sub_zero, one_mul] at this; exact this
  beta_alpha U x := Prod.ext (Prod.ext (sec_ext fun p q => by dsimp only [compH, pairH, copairH, monoHom, shiftLP, xInH, xOutH, yInH, yOutH, lineBundle, directSum, fstH, sndH, prodMap, idH, mUH, mNH]; simp only [sub_zero, c_add, c_neg]; ring)
    (sec_ext fun p q => by dsimp only [compH, pairH, copairH, monoHom, shiftLP, xInH, xOutH, yInH, yOutH, lineBundle, directSum, fstH, sndH, prodMap, idH, mUH, mNH]; simp only [sub_zero, c_add, c_neg]; ring)) (Prod.ext (sec_ext fun p q => by dsimp only [compH, pairH, copairH, monoHom, shiftLP, xInH, xOutH, yInH, yOutH, lineBundle, directSum, fstH, sndH, prodMap, idH, mUH, mNH]; simp only [sub_zero, c_add, c_neg]; ring)
    (sec_ext fun p q => by dsimp only [compH, pairH, copairH, monoHom, shiftLP, xInH, xOutH, yInH, yOutH, lineBundle, directSum, fstH, sndH, prodMap, idH, mUH, mNH]; simp only [sub_zero, c_add, c_neg]; ring))
  exact_M U m hm := by
    have e11 : ∀ p q, m.1.2.1.coeff p q - m.2.2.1.coeff p q = 0 := fun p q => by
      have := congrArg (fun z => z.2.2.1.coeff p q) hm
      dsimp only [compH, pairH, copairH, monoHom, shiftLP, xInH, xOutH, yInH, yOutH, lineBundle, directSum, fstH, sndH, prodMap, idH, mUH, mNH] at this; simp only [sub_zero, one_mul] at this; linear_combination this
    have e01 : ∀ p q, m.1.1.1.coeff p q + m.2.2.1.coeff (p - 1) q = 0 := fun p q => by
      have := congrArg (fun z => z.1.2.1.coeff p q) hm
      dsimp only [compH, pairH, copairH, monoHom, shiftLP, xInH, xOutH, yInH, yOutH, lineBundle, directSum, fstH, sndH, prodMap, idH, mUH, mNH] at this; simp only [sub_zero, one_mul] at this; linear_combination this
    have e10 : ∀ p q, -m.1.2.1.coeff p (q - 1) - m.2.1.1.coeff p q = 0 := fun p q => by
      have := congrArg (fun z => z.2.1.1.coeff p q) hm
      dsimp only [compH, pairH, copairH, monoHom, shiftLP, xInH, xOutH, yInH, yOutH, lineBundle, directSum, fstH, sndH, prodMap, idH, mUH, mNH] at this; simp only [sub_zero, one_mul] at this; linear_combination this
    have hQP : m.2.2.1 = m.1.2.1 := lp_ext fun p q => by linear_combination -(e11 p q)
    have hs : InLineBundle (-2) (-2) U m.1.2.1 :=
      kcomb (-2) (-1) (-2) (-1) U m.1.2.1 (hQP ▸ m.2.2.2) m.1.2.2
    refine ⟨⟨m.1.2.1, hs⟩, Prod.ext (Prod.ext (sec_ext fun p q => ?_) (sec_ext fun p q => ?_))
      (Prod.ext (sec_ext fun p q => ?_) (sec_ext fun p q => ?_))⟩
    · dsimp only [compH, pairH, copairH, monoHom, shiftLP, xInH, xOutH, yInH, yOutH, lineBundle, directSum, fstH, sndH, prodMap, idH, mUH, mNH]; simp only [sub_zero, c_add, c_neg]; linear_combination -(e01 p q) - e11 (p - 1) q
    · dsimp only [compH, pairH, copairH, monoHom, shiftLP, xInH, xOutH, yInH, yOutH, lineBundle, directSum, fstH, sndH, prodMap, idH, mUH, mNH]; simp only [sub_zero, c_add, c_neg]; ring
    · dsimp only [compH, pairH, copairH, monoHom, shiftLP, xInH, xOutH, yInH, yOutH, lineBundle, directSum, fstH, sndH, prodMap, idH, mUH, mNH]; simp only [sub_zero, c_add, c_neg]; linear_combination e10 p q
    · dsimp only [compH, pairH, copairH, monoHom, shiftLP, xInH, xOutH, yInH, yOutH, lineBundle, directSum, fstH, sndH, prodMap, idH, mUH, mNH]; simp only [sub_zero, c_add, c_neg]; linear_combination e11 p q
  gamma_beta U m := sec_ext fun p q => by dsimp only [compH, pairH, copairH, monoHom, shiftLP, xInH, xOutH, yInH, yOutH, lineBundle, directSum, fstH, sndH, prodMap, idH, mUH, mNH]; simp only [sub_zero, c_add, c_neg]; ring
  exact_N U n hn := by
    have e : ∀ p q, n.1.1.1.coeff p q + n.1.2.1.coeff p (q - 1) + n.2.1.1.coeff (p - 1) q
        + n.2.2.1.coeff (p - 1) (q - 1) = 0 := fun p q => by
      have := congrArg (fun z => z.1.coeff p q) hn
      dsimp only [compH, pairH, copairH, monoHom, shiftLP, xInH, xOutH, yInH, yOutH, lineBundle, directSum, fstH, sndH, prodMap, idH, mUH, mNH] at this; simp only [sub_zero, one_mul] at this; linear_combination this
    let R0 := (yOutH (K := K) (-1) (-1) 0 (by norm_num)).app U n.1
    let R1 := (yOutH (K := K) (-1) (-1) 0 (by norm_num)).app U n.2
    have hR1 : ∀ p q, R1.1.coeff p q = n.2.1.1.coeff p q + n.2.2.1.coeff p (q - 1) := fun p q => by
      show 1 * n.2.1.1.coeff (p - 0) (q - 0) + 1 * n.2.2.1.coeff (p - 0) (q - 1) = _
      dsimp only [compH, pairH, copairH, monoHom, shiftLP, xInH, xOutH, yInH, yOutH, lineBundle, directSum, fstH, sndH, prodMap, idH, mUH, mNH]; simp only [sub_zero, c_add, c_neg]; ring
    have hR0 : ∀ p q, R0.1.coeff p q = n.1.1.1.coeff p q + n.1.2.1.coeff p (q - 1) := fun p q => by
      show 1 * n.1.1.1.coeff (p - 0) (q - 0) + 1 * n.1.2.1.coeff (p - 0) (q - 1) = _
      dsimp only [compH, pairH, copairH, monoHom, shiftLP, xInH, xOutH, yInH, yOutH, lineBundle, directSum, fstH, sndH, prodMap, idH, mUH, mNH]; simp only [sub_zero, c_add, c_neg]; ring
    have hs := kx2 (-2) (-1) 0 (by norm_num) U R0.1 R1.1 R0.2 R1.2 (fun p q => by
      rw [hR0, hR1]; linear_combination e p q)
    obtain ⟨f, g, hf, hg, hfg⟩ := ky1 (-2) (-1) 0 (by norm_num) U R1.1 hs
    let X0 : (lineBundle (K := K) (-1) (-1)).sec U := n.1.1 + mUH.app U ⟨f, hf⟩
    let Y0 : (lineBundle (K := K) (-1) (-1)).sec U := n.1.2 + mUH.app U ⟨g, hg⟩
    let X1 : (lineBundle (K := K) (-1) (-1)).sec U := n.2.1 + mNH.app U ⟨f, hf⟩
    let Y1 : (lineBundle (K := K) (-1) (-1)).sec U := n.2.2 + mNH.app U ⟨g, hg⟩
    have hP0 := ky2 (-1) (-2) (-1) (by norm_num) U X0.1 Y0.1 X0.2 Y0.2 (fun p q => by
      have h1 := hfg (p - 1) q; rw [hR1] at h1
      show n.1.1.1.coeff p q + 1 * f.coeff (p - 1) (q - 0)
        + (n.1.2.1.coeff p (q - 1) + 1 * g.coeff (p - 1) (q - 1 - 0)) = 0
      simp only [sub_zero]; linear_combination e p q - h1)
    have hP1 := ky2 (-1) (-2) (-1) (by norm_num) U X1.1 Y1.1 X1.2 Y1.2 (fun p q => by
      have h1 := hfg p q; rw [hR1] at h1
      show n.2.1.1.coeff p q + -1 * f.coeff (p - 0) (q - 0)
        + (n.2.2.1.coeff p (q - 1) + -1 * g.coeff (p - 0) (q - 1 - 0)) = 0
      simp only [sub_zero]; linear_combination h1)
    have hY0 : ∀ p q, Y0.1.coeff p q = n.1.2.1.coeff p q + g.coeff (p - 1) q := fun p q => by
      show _ + 1 * g.coeff (p - 1) (q - 0) = _; simp
    have hY1 : ∀ p q, Y1.1.coeff p q = n.2.2.1.coeff p q - g.coeff p q := fun p q => by
      show _ + -1 * g.coeff (p - 0) (q - 0) = _; simp; ring
    let Q0 : (lineBundle (K := K) (-2) (-1)).sec U := -⟨f, hf⟩
    let Q1 : (lineBundle (K := K) (-2) (-1)).sec U := -⟨g, hg⟩
    have hQ0 : ∀ p q, Q0.1.coeff p q = -f.coeff p q := fun p q => rfl
    have hQ1 : ∀ p q, Q1.1.coeff p q = -g.coeff p q := fun p q => rfl
    clear_value X0 Y0 X1 Y1 R0 R1 Q0 Q1
    refine ⟨((⟨Y0.1, hP0⟩, ⟨Y1.1, hP1⟩), (Q0, Q1)),
      Prod.ext (Prod.ext (sec_ext fun p q => ?_) (sec_ext fun p q => ?_))
      (Prod.ext (sec_ext fun p q => ?_) (sec_ext fun p q => ?_))⟩
    · have h1 := hfg (p - 1) q; rw [hR1] at h1
      dsimp only [compH, pairH, copairH, monoHom, shiftLP, xInH, xOutH, yInH, yOutH, lineBundle, directSum, fstH, sndH, prodMap, idH, mUH, mNH]; simp only [sub_zero, hY0, hY1, hQ0, hQ1]; linear_combination -(e p q) + h1
    · dsimp only [compH, pairH, copairH, monoHom, shiftLP, xInH, xOutH, yInH, yOutH, lineBundle, directSum, fstH, sndH, prodMap, idH, mUH, mNH]; simp only [sub_zero, hY0, hY1, hQ0, hQ1]; ring
    · have h1 := hfg p q; rw [hR1] at h1
      dsimp only [compH, pairH, copairH, monoHom, shiftLP, xInH, xOutH, yInH, yOutH, lineBundle, directSum, fstH, sndH, prodMap, idH, mUH, mNH]; simp only [sub_zero, hY0, hY1, hQ0, hQ1]; linear_combination -h1
    ·       dsimp only [compH, pairH, copairH, monoHom, shiftLP, xInH, xOutH, yInH, yOutH, lineBundle, directSum, fstH, sndH, prodMap, idH, mUH, mNH]; simp only [sub_zero, hY0, hY1, hQ0, hQ1]; ring
  gamma_surj U d := by
    obtain ⟨r0, r1, hr0, hr1, hd⟩ := kx1 (-1) 0 0 (by norm_num) U d.1 d.2
    obtain ⟨a0, b0, ha0, hb0, h0⟩ := ky1 (-1) (-1) 0 (by norm_num) U r0 hr0
    obtain ⟨a1, b1, ha1, hb1, h1⟩ := ky1 (-1) (-1) 0 (by norm_num) U r1 hr1
    exact ⟨((⟨a0, ha0⟩, ⟨b0, hb0⟩), (⟨a1, ha1⟩, ⟨b1, hb1⟩)), sec_ext fun p q => by
      dsimp only [compH, pairH, copairH, monoHom, shiftLP, xInH, xOutH, yInH, yOutH, lineBundle, directSum, fstH, sndH, prodMap, idH, mUH, mNH]; simp only [sub_zero, c_add, c_neg]; linear_combination -(hd p q) - h0 p q - h1 (p - 1) q⟩

/-! negation -/
theorem neg_of_add {F : QcohSheaf K} {U V : OpenX} (f : F.sec U → F.sec V)
    (h : ∀ x y, f (F.add U x y) = F.add V (f x) (f y)) (x : F.sec U) : f (-x) = -f x :=
  (AddMonoidHom.mk' f h).map_neg x

def negH {F G : QcohSheaf K} (φ : SheafHom F G) : SheafHom F G where
  app U x := G.neg U (φ.app U x)
  app_add U x y := by rw [φ.app_add]; simp only [neg_eq, add_eq]; abel
  app_smul U r x := by rw [φ.app_smul]; exact (neg_of_add (G.smul U r) (G.smul_add U r) _).symm
  app_actU h x := by rw [φ.app_actU]; exact (neg_of_add (G.actU h) (G.actU_add h) _).symm
  app_actUInv h x := by
    rw [φ.app_actUInv]; exact (neg_of_add (G.actUInv h) (G.actUInv_add h) _).symm
  app_actV h x := by rw [φ.app_actV]; exact (neg_of_add (G.actV h) (G.actV_add h) _).symm
  app_actVInv h x := by
    rw [φ.app_actVInv]; exact (neg_of_add (G.actVInv h) (G.actVInv_add h) _).symm
  app_res h x := by rw [φ.app_res]; exact (neg_of_add (G.res h) (G.res_add h) _).symm

def negExt {A D : QcohSheaf K} (E : TwoExt A D) : TwoExt A D where
  M := E.M
  N := E.N
  alpha := E.alpha
  beta := E.beta
  gamma := negH E.gamma
  alpha_inj := E.alpha_inj
  beta_alpha := E.beta_alpha
  exact_M := E.exact_M
  gamma_beta U m := by
    show -(E.gamma.app U (E.beta.app U m)) = 0
    rw [E.gamma_beta]; exact neg_zero
  exact_N U n hn := E.exact_N U n (by
    have : -(E.gamma.app U n) = 0 := hn
    exact neg_eq_zero.mp this)
  gamma_surj U d := by
    obtain ⟨n, hn⟩ := E.gamma_surj U (-d)
    exact ⟨n, by show -(E.gamma.app U n) = d; rw [hn, neg_neg]⟩

def E1neg : TwoExt (lineBundle (K := K) (-2) (-2)) (lineBundle 0 0) := negExt E1

theorem isNeg_E1 : IsNegTwoExt (E1 (K := K)) E1neg :=
  ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-! morphisms of 2-extensions -/
def nyH : SheafHom (directSum (lineBundle (K := K) (-1) (-1)) (lineBundle (-1) (-1)))
    (lineBundle (-1) 0) :=
  copairH (monoHom (-1) (-1) (-1) 0 0 0 (-1) le_rfl (by norm_num) le_rfl (by norm_num))
    (monoHom (-1) (-1) (-1) 0 0 1 (-1) le_rfl (by norm_num) zero_le_one (by norm_num))

def uxH : SheafHom (lineBundle (K := K) (-1) (-1)) (lineBundle 0 (-1)) :=
  monoHom (-1) (-1) 0 (-1) 1 0 1 zero_le_one (by norm_num) le_rfl (by norm_num)

def inH : SheafHom (lineBundle (K := K) (-1) (-1)) (lineBundle 0 (-1)) :=
  monoHom (-1) (-1) 0 (-1) 0 0 1 le_rfl (by norm_num) le_rfl (by norm_num)

def homMidNeg : TwoExtHom (Emid (K := K)) E1neg where
  phiM := sndH
  phiN := prodMap nyH nyH
  sq1 _ _ := rfl
  sq2 U m := Prod.ext (sec_ext fun p q => by dsimp only [compH, pairH, copairH, monoHom, shiftLP, xInH, xOutH, yInH, yOutH, lineBundle, directSum, fstH, sndH, prodMap, idH, mUH, mNH, negH, negExt, E1neg, E1, E2, Emid, nyH, uxH, inH]; simp only [sub_zero]; ring) (sec_ext fun p q => by dsimp only [compH, pairH, copairH, monoHom, shiftLP, xInH, xOutH, yInH, yOutH, lineBundle, directSum, fstH, sndH, prodMap, idH, mUH, mNH, negH, negExt, E1neg, E1, E2, Emid, nyH, uxH, inH]; simp only [sub_zero]; ring)
  sq3 U n := sec_ext fun p q => by dsimp only [compH, pairH, copairH, monoHom, shiftLP, xInH, xOutH, yInH, yOutH, lineBundle, directSum, fstH, sndH, prodMap, idH, mUH, mNH, negH, negExt, E1neg, E1, E2, Emid, nyH, uxH, inH]; simp only [sub_zero]; ring

def homMid2 : TwoExtHom (Emid (K := K)) E2 where
  phiM := fstH
  phiN := copairH (prodMap inH inH) (prodMap uxH uxH)
  sq1 _ _ := rfl
  sq2 U m := Prod.ext (sec_ext fun p q => by dsimp only [compH, pairH, copairH, monoHom, shiftLP, xInH, xOutH, yInH, yOutH, lineBundle, directSum, fstH, sndH, prodMap, idH, mUH, mNH, negH, negExt, E1neg, E1, E2, Emid, nyH, uxH, inH]; simp only [sub_zero]; ring) (sec_ext fun p q => by dsimp only [compH, pairH, copairH, monoHom, shiftLP, xInH, xOutH, yInH, yOutH, lineBundle, directSum, fstH, sndH, prodMap, idH, mUH, mNH, negH, negExt, E1neg, E1, E2, Emid, nyH, uxH, inH]; simp only [sub_zero]; ring)
  sq3 U n := sec_ext fun p q => by dsimp only [compH, pairH, copairH, monoHom, shiftLP, xInH, xOutH, yInH, yOutH, lineBundle, directSum, fstH, sndH, prodMap, idH, mUH, mNH, negH, negExt, E1neg, E1, E2, Emid, nyH, uxH, inH]; simp only [sub_zero]; ring

def homChar2 (h2 : (2 : K) = 0) : TwoExtHom (E1 (K := K)) E1neg where
  phiM := idH _
  phiN := idH _
  sq1 _ _ := rfl
  sq2 _ _ := rfl
  sq3 U n := sec_ext fun p q => by
    dsimp only [compH, pairH, copairH, monoHom, shiftLP, xInH, xOutH, yInH, yOutH, lineBundle, directSum, fstH, sndH, prodMap, idH, mUH, mNH, negH, negExt, E1neg, E1, E2, Emid, nyH, uxH, inH]; simp only [sub_zero]
    linear_combination (-(n.1.1.coeff p q + n.2.1.coeff (p - 1) q)) * h2

/-! the Ext^2 invariant -/
def monoLP (s t : ℤ) (c : K) : LaurentPoly K where
  coeff p q := if p = s ∧ q = t then c else 0
  has_bound := ⟨s.natAbs + t.natAbs, fun p q h => by rw [if_neg]; omega⟩

theorem inOpen1_zero (o : Open1) : inOpen1 0 o 0 := by cases o <;> simp [inOpen1]

def oneS (U : OpenX) : (lineBundle (K := K) 0 0).sec U :=
  ⟨monoLP 0 0 1, fun p q h => by
    simp only [monoLP] at h
    split_ifs at h with hc
    · obtain ⟨rfl, rfl⟩ := hc; exact ⟨inOpen1_zero _, inOpen1_zero _⟩
    · exact absurd rfl h⟩

theorem sx (i j : Open1) : SubOpen (i, j) (.u01, j) := ⟨Or.inr rfl, Or.inl rfl⟩
theorem sy (i j : Open1) : SubOpen (i, j) (i, .u01) := ⟨Or.inl rfl, Or.inr rfl⟩
theorem sw (U : OpenX) : SubOpen U (.u01, .u01) := ⟨Or.inr rfl, Or.inr rfl⟩

theorem rrw (F : QcohSheaf K) {U V : OpenX} (h1 : SubOpen U V) (h2 : SubOpen V (.u01, .u01))
    (x : F.sec U) : F.res h2 (F.res h1 x) = F.res (sw U) x := F.res_comp h1 h2 (sw U) x

abbrev TE := TwoExt (lineBundle (K := K) (-2) (-2)) (lineBundle 0 0)

def HasInv (E : TE (K := K)) (c : K) : Prop :=
  ∃ (n00 : E.N.sec (.u0, .u0)) (n10 : E.N.sec (.u1, .u0)) (n01 : E.N.sec (.u0, .u1))
    (n11 : E.N.sec (.u1, .u1)) (m0 : E.M.sec (.u01, .u0)) (m1 : E.M.sec (.u01, .u1))
    (k0 : E.M.sec (.u0, .u01)) (k1 : E.M.sec (.u1, .u01))
    (a : (lineBundle (K := K) (-2) (-2)).sec (.u01, .u01)),
    E.gamma.app _ n00 = oneS _ ∧ E.gamma.app _ n10 = oneS _ ∧
    E.gamma.app _ n01 = oneS _ ∧ E.gamma.app _ n11 = oneS _ ∧
    E.beta.app _ m0 = E.N.res (sx _ _) n00 - E.N.res (sx _ _) n10 ∧
    E.beta.app _ m1 = E.N.res (sx _ _) n01 - E.N.res (sx _ _) n11 ∧
    E.beta.app _ k0 = E.N.res (sy _ _) n00 - E.N.res (sy _ _) n01 ∧
    E.beta.app _ k1 = E.N.res (sy _ _) n10 - E.N.res (sy _ _) n11 ∧
    E.alpha.app _ a = E.M.res (sw _) m0 - E.M.res (sw _) m1 - E.M.res (sw _) k0
      + E.M.res (sw _) k1 ∧
    a.1.coeff (-1) (-1) = c

theorem gamma_res_diff (E : TE (K := K)) {U U' V : OpenX} (h1 : SubOpen U V) (h2 : SubOpen U' V)
    (x : E.N.sec U) (y : E.N.sec U') (hx : E.gamma.app _ x = oneS _) (hy : E.gamma.app _ y = oneS _) :
    E.gamma.app V (E.N.res h1 x - E.N.res h2 y) = 0 := by
  rw [app_sub, E.gamma.app_res, E.gamma.app_res, hx, hy]; exact sub_self _

theorem hasInv_exists (E : TE (K := K)) : ∃ c, HasInv E c := by
  obtain ⟨n00, h00⟩ := E.gamma_surj (.u0, .u0) (oneS _)
  obtain ⟨n10, h10⟩ := E.gamma_surj (.u1, .u0) (oneS _)
  obtain ⟨n01, h01⟩ := E.gamma_surj (.u0, .u1) (oneS _)
  obtain ⟨n11, h11⟩ := E.gamma_surj (.u1, .u1) (oneS _)
  obtain ⟨m0, hm0⟩ := E.exact_N _ _ (gamma_res_diff E (sx _ _) (sx _ _) n00 n10 h00 h10)
  obtain ⟨m1, hm1⟩ := E.exact_N _ _ (gamma_res_diff E (sx _ _) (sx _ _) n01 n11 h01 h11)
  obtain ⟨k0, hk0⟩ := E.exact_N _ _ (gamma_res_diff E (sy _ _) (sy _ _) n00 n01 h00 h01)
  obtain ⟨k1, hk1⟩ := E.exact_N _ _ (gamma_res_diff E (sy _ _) (sy _ _) n10 n11 h10 h11)
  obtain ⟨a, ha⟩ := E.exact_M (.u01, .u01) (E.M.res (sw _) m0 - E.M.res (sw _) m1
      - E.M.res (sw _) k0 + E.M.res (sw _) k1) (by
    rw [app_add', app_sub, app_sub, E.beta.app_res, E.beta.app_res, E.beta.app_res,
      E.beta.app_res, hm0, hm1, hk0, hk1]
    simp only [res_sub, rrw]
    show _ = (0 : E.N.sec _)
    abel)
  exact ⟨_, n00, n10, n01, n11, m0, m1, k0, k1, a, h00, h10, h01, h11, hm0, hm1, hk0, hk1, ha, rfl⟩


theorem coeff_m11_zero0 (b : (lineBundle (K := K) (-2) (-2)).sec (.u01, .u0)) :
    b.1.coeff (-1) (-1) = 0 := by
  by_contra h; have := (b.2 _ _ h).2; simp only [inOpen1] at this; omega
theorem coeff_m11_zero1 (b : (lineBundle (K := K) (-2) (-2)).sec (.u01, .u1)) :
    b.1.coeff (-1) (-1) = 0 := by
  by_contra h; have := (b.2 _ _ h).2; simp only [inOpen1] at this; omega
theorem coeff_m11_zero2 (b : (lineBundle (K := K) (-2) (-2)).sec (.u0, .u01)) :
    b.1.coeff (-1) (-1) = 0 := by
  by_contra h; have := (b.2 _ _ h).1; simp only [inOpen1] at this; omega
theorem coeff_m11_zero3 (b : (lineBundle (K := K) (-2) (-2)).sec (.u1, .u01)) :
    b.1.coeff (-1) (-1) = 0 := by
  by_contra h; have := (b.2 _ _ h).1; simp only [inOpen1] at this; omega

theorem gamma_sub_one (E : TE (K := K)) {U : OpenX} (x y : E.N.sec U)
    (hx : E.gamma.app _ x = oneS _) (hy : E.gamma.app _ y = oneS _) :
    E.gamma.app U (x - y) = 0 := by
  rw [app_sub, hx, hy]; exact sub_self _

theorem hasInv_unique (E : TE (K := K)) (c c' : K) (h : HasInv E c) (h' : HasInv E c') :
    c = c' := by
  obtain ⟨n00, n10, n01, n11, m0, m1, k0, k1, a, h00, h10, h01, h11, hm0, hm1, hk0, hk1, ha, rfl⟩ := h
  obtain ⟨n00', n10', n01', n11', m0', m1', k0', k1', a', h00', h10', h01', h11', hm0', hm1', hk0',
    hk1', ha', rfl⟩ := h'
  obtain ⟨x00, hx00⟩ := E.exact_N _ _ (gamma_sub_one E _ _ h00' h00)
  obtain ⟨x10, hx10⟩ := E.exact_N _ _ (gamma_sub_one E _ _ h10' h10)
  obtain ⟨x01, hx01⟩ := E.exact_N _ _ (gamma_sub_one E _ _ h01' h01)
  obtain ⟨x11, hx11⟩ := E.exact_N _ _ (gamma_sub_one E _ _ h11' h11)
  obtain ⟨b0, hb0⟩ := E.exact_M _ (m0' - m0 - (E.M.res (sx _ _) x00 - E.M.res (sx _ _) x10)) (by
    rw [app_sub, app_sub, app_sub, E.beta.app_res, E.beta.app_res, hm0, hm0', hx00, hx10,
      res_sub, res_sub]
    show _ = (0 : E.N.sec _)
    abel)
  obtain ⟨b1, hb1⟩ := E.exact_M _ (m1' - m1 - (E.M.res (sx _ _) x01 - E.M.res (sx _ _) x11)) (by
    rw [app_sub, app_sub, app_sub, E.beta.app_res, E.beta.app_res, hm1, hm1', hx01, hx11,
      res_sub, res_sub]
    show _ = (0 : E.N.sec _)
    abel)
  obtain ⟨d0, hd0⟩ := E.exact_M _ (k0' - k0 - (E.M.res (sy _ _) x00 - E.M.res (sy _ _) x01)) (by
    rw [app_sub, app_sub, app_sub, E.beta.app_res, E.beta.app_res, hk0, hk0', hx00, hx01,
      res_sub, res_sub]
    show _ = (0 : E.N.sec _)
    abel)
  obtain ⟨d1, hd1⟩ := E.exact_M _ (k1' - k1 - (E.M.res (sy _ _) x10 - E.M.res (sy _ _) x11)) (by
    rw [app_sub, app_sub, app_sub, E.beta.app_res, E.beta.app_res, hk1, hk1', hx10, hx11,
      res_sub, res_sub]
    show _ = (0 : E.N.sec _)
    abel)
  have key : a' - a = (lineBundle (-2) (-2)).res (sw _) b0 - (lineBundle (-2) (-2)).res (sw _) b1
      - (lineBundle (-2) (-2)).res (sw _) d0 + (lineBundle (-2) (-2)).res (sw _) d1 := by
    apply E.alpha_inj
    rw [app_sub, app_add', app_sub, app_sub, E.alpha.app_res, E.alpha.app_res, E.alpha.app_res,
      E.alpha.app_res, hb0, hb1, hd0, hd1, ha, ha']
    simp only [res_sub, res_add', rrw]
    abel
  have := congrArg (fun z : (lineBundle (K := K) (-2) (-2)).sec _ => z.1.coeff (-1) (-1)) key
  simp only [c_sub, c_add, c_res, coeff_m11_zero0, coeff_m11_zero1, coeff_m11_zero2,
    coeff_m11_zero3] at this
  linear_combination -this

theorem hasInv_map {E E' : TE (K := K)} (f : TwoExtHom E E') (c : K) (h : HasInv E c) :
    HasInv E' c := by
  obtain ⟨n00, n10, n01, n11, m0, m1, k0, k1, a, h00, h10, h01, h11, hm0, hm1, hk0, hk1, ha, rfl⟩ := h
  refine ⟨f.phiN.app _ n00, f.phiN.app _ n10, f.phiN.app _ n01, f.phiN.app _ n11,
    f.phiM.app _ m0, f.phiM.app _ m1, f.phiM.app _ k0, f.phiM.app _ k1, a,
    by rw [f.sq3, h00], by rw [f.sq3, h10], by rw [f.sq3, h01], by rw [f.sq3, h11],
    ?_, ?_, ?_, ?_, ?_, rfl⟩
  · rw [← f.sq2, hm0, app_sub, f.phiN.app_res, f.phiN.app_res]
  · rw [← f.sq2, hm1, app_sub, f.phiN.app_res, f.phiN.app_res]
  · rw [← f.sq2, hk0, app_sub, f.phiN.app_res, f.phiN.app_res]
  · rw [← f.sq2, hk1, app_sub, f.phiN.app_res, f.phiN.app_res]
  · rw [← f.sq1, ha, app_add', app_sub, app_sub, f.phiM.app_res, f.phiM.app_res, f.phiM.app_res,
      f.phiM.app_res]

theorem hasInv_yoneda {E E' : TE (K := K)} (h : YonedaEquiv E E') (c : K) :
    HasInv E c ↔ HasInv E' c := by
  induction h generalizing c with
  | refl => exact Iff.rfl
  | @step E E' f =>
    refine ⟨hasInv_map f c, fun h' => ?_⟩
    obtain ⟨c0, h0⟩ := hasInv_exists E
    have := hasInv_unique _ _ _ h' (hasInv_map f c0 h0)
    rwa [this]
  | symm _ ih => exact (ih c).symm
  | trans _ _ ih1 ih2 => exact (ih1 c).trans (ih2 c)


def mS (a b : ℤ) {U : OpenX} (s t : ℤ) (c : K) (h : inOpen1 a U.1 s ∧ inOpen1 b U.2 t) :
    (lineBundle (K := K) a b).sec U :=
  ⟨monoLP s t c, fun p q hne => by
    simp only [monoLP] at hne
    split_ifs at hne with hc
    · obtain ⟨rfl, rfl⟩ := hc; exact h
    · exact absurd rfl hne⟩

theorem c_mS {a b : ℤ} {U : OpenX} (s t : ℤ) (c : K) (h : inOpen1 a U.1 s ∧ inOpen1 b U.2 t)
    (p q : ℤ) : (mS a b s t c h).1.coeff p q = if p = s ∧ q = t then c else 0 := rfl

theorem c_oneS (U : OpenX) (p q : ℤ) :
    (oneS (K := K) U).1.coeff p q = if p = 0 ∧ q = 0 then 1 else 0 := rfl

theorem ds_sub {F G : QcohSheaf K} {U : OpenX} (x y : (directSum F G).sec U) :
    x - y = (x.1 - y.1, x.2 - y.2) := rfl
theorem ds_add {F G : QcohSheaf K} {U : OpenX} (x y : (directSum F G).sec U) :
    x + y = (x.1 + y.1, x.2 + y.2) := rfl
theorem ds_res {F G : QcohSheaf K} {U V : OpenX} (h : SubOpen U V) (x : (directSum F G).sec U) :
    (directSum F G).res h x = (F.res h x.1, G.res h x.2) := rfl
theorem ds_zero' {F G : QcohSheaf K} {U : OpenX} :
    (0 : (directSum F G).sec U) = (0, 0) := rfl

abbrev N1 := directSum (lineBundle (K := K) (-1) 0) (lineBundle (-1) 0)
abbrev M1 := directSum (lineBundle (K := K) (-2) (-1)) (lineBundle (-2) (-1))
abbrev N2 := directSum (lineBundle (K := K) 0 (-1)) (lineBundle 0 (-1))
abbrev M2 := directSum (lineBundle (K := K) (-1) (-2)) (lineBundle (-1) (-2))

theorem E1_alpha1 (U : OpenX) (a : (lineBundle (K := K) (-2) (-2)).sec U) (p q : ℤ) :
    ((E1 (K := K)).alpha.app U a).1.1.coeff p q = -a.1.coeff p (q - 1) := by
  dsimp only [E1, yInH, pairH, monoHom, shiftLP]; ring_nf
theorem E1_alpha2 (U : OpenX) (a : (lineBundle (K := K) (-2) (-2)).sec U) (p q : ℤ) :
    ((E1 (K := K)).alpha.app U a).2.1.coeff p q = a.1.coeff p q := by
  dsimp only [E1, yInH, pairH, monoHom, shiftLP]; ring_nf
theorem E1_beta1 (U : OpenX) (m : (M1 (K := K)).sec U) (p q : ℤ) :
    ((E1 (K := K)).beta.app U m).1.1.coeff p q =
      -(m.1.1.coeff (p - 1) q + m.2.1.coeff (p - 1) (q - 1)) := by
  dsimp only [E1, compH, xInH, yOutH, copairH, pairH, monoHom, shiftLP, lineBundle]; ring_nf
theorem E1_beta2 (U : OpenX) (m : (M1 (K := K)).sec U) (p q : ℤ) :
    ((E1 (K := K)).beta.app U m).2.1.coeff p q = m.1.1.coeff p q + m.2.1.coeff p (q - 1) := by
  dsimp only [E1, compH, xInH, yOutH, copairH, pairH, monoHom, shiftLP, lineBundle]; ring_nf
theorem E1_gamma (U : OpenX) (n : (N1 (K := K)).sec U) (p q : ℤ) :
    ((E1 (K := K)).gamma.app U n).1.coeff p q = n.1.1.coeff p q + n.2.1.coeff (p - 1) q := by
  dsimp only [E1, xOutH, copairH, monoHom, shiftLP, lineBundle]; ring_nf

theorem E2_alpha1 (U : OpenX) (a : (lineBundle (K := K) (-2) (-2)).sec U) (p q : ℤ) :
    ((E2 (K := K)).alpha.app U a).1.1.coeff p q = -a.1.coeff (p - 1) q := by
  dsimp only [E2, xInH, pairH, monoHom, shiftLP]; ring_nf
theorem E2_alpha2 (U : OpenX) (a : (lineBundle (K := K) (-2) (-2)).sec U) (p q : ℤ) :
    ((E2 (K := K)).alpha.app U a).2.1.coeff p q = a.1.coeff p q := by
  dsimp only [E2, xInH, pairH, monoHom, shiftLP]; ring_nf
theorem E2_beta1 (U : OpenX) (m : (M2 (K := K)).sec U) (p q : ℤ) :
    ((E2 (K := K)).beta.app U m).1.1.coeff p q =
      -(m.1.1.coeff p (q - 1) + m.2.1.coeff (p - 1) (q - 1)) := by
  dsimp only [E2, compH, yInH, xOutH, copairH, pairH, monoHom, shiftLP, lineBundle]; ring_nf
theorem E2_beta2 (U : OpenX) (m : (M2 (K := K)).sec U) (p q : ℤ) :
    ((E2 (K := K)).beta.app U m).2.1.coeff p q = m.1.1.coeff p q + m.2.1.coeff (p - 1) q := by
  dsimp only [E2, compH, yInH, xOutH, copairH, pairH, monoHom, shiftLP, lineBundle]; ring_nf
theorem E2_gamma (U : OpenX) (n : (N2 (K := K)).sec U) (p q : ℤ) :
    ((E2 (K := K)).gamma.app U n).1.coeff p q = n.1.1.coeff p q + n.2.1.coeff p (q - 1) := by
  dsimp only [E2, yOutH, copairH, monoHom, shiftLP, lineBundle]; ring_nf

theorem io_u0 (a p : ℤ) (h : 0 ≤ p) : inOpen1 a .u0 p := h
theorem io_u1 (a p : ℤ) (h : p ≤ a) : inOpen1 a .u1 p := h
theorem io_u01 (a p : ℤ) : inOpen1 a .u01 p := trivial

def toM1 {U : OpenX} (x : (M1 (K := K)).sec U) : (E1 (K := K)).M.sec U := x
def toN1 {U : OpenX} (x : (N1 (K := K)).sec U) : (E1 (K := K)).N.sec U := x
def fromM1 {U : OpenX} (x : (E1 (K := K)).M.sec U) : (M1 (K := K)).sec U := x
def fromN1 {U : OpenX} (x : (E1 (K := K)).N.sec U) : (N1 (K := K)).sec U := x

theorem E1_gam (U : OpenX) (n : (N1 (K := K)).sec U) (p q : ℤ) :
    ((E1 (K := K)).gamma.app U (toN1 n)).1.coeff p q = n.1.1.coeff p q + n.2.1.coeff (p - 1) q := by
  dsimp only [toN1, E1, xOutH, copairH, monoHom, shiftLP, lineBundle]; ring_nf
theorem E1_bet1 (U : OpenX) (m : (M1 (K := K)).sec U) (p q : ℤ) :
    (fromN1 ((E1 (K := K)).beta.app U (toM1 m))).1.1.coeff p q = -(m.1.1.coeff (p - 1) q + m.2.1.coeff (p - 1) (q - 1)) := by
  dsimp only [fromN1, toM1, E1, compH, xInH, yOutH, copairH, pairH, monoHom, shiftLP, lineBundle]; ring_nf
theorem E1_bet2 (U : OpenX) (m : (M1 (K := K)).sec U) (p q : ℤ) :
    (fromN1 ((E1 (K := K)).beta.app U (toM1 m))).2.1.coeff p q = m.1.1.coeff p q + m.2.1.coeff p (q - 1) := by
  dsimp only [fromN1, toM1, E1, compH, xInH, yOutH, copairH, pairH, monoHom, shiftLP, lineBundle]; ring_nf
theorem E1_alp1 (U : OpenX) (a : (lineBundle (K := K) (-2) (-2)).sec U) (p q : ℤ) :
    (fromM1 ((E1 (K := K)).alpha.app U a)).1.1.coeff p q = -a.1.coeff p (q - 1) := by
  dsimp only [fromM1, E1, yInH, pairH, monoHom, shiftLP]; ring_nf
theorem E1_alp2 (U : OpenX) (a : (lineBundle (K := K) (-2) (-2)).sec U) (p q : ℤ) :
    (fromM1 ((E1 (K := K)).alpha.app U a)).2.1.coeff p q = a.1.coeff p q := by
  dsimp only [fromM1, E1, yInH, pairH, monoHom, shiftLP]; ring_nf

theorem E1_beta_eq {U W V : OpenX} (h : SubOpen U V) (h' : SubOpen W V) (m : (M1 (K := K)).sec V)
    (x : (N1 (K := K)).sec U) (y : (N1 (K := K)).sec W)
    (h1 : ∀ p q, -(m.1.1.coeff (p - 1) q + m.2.1.coeff (p - 1) (q - 1)) = x.1.1.coeff p q - y.1.1.coeff p q)
    (h2 : ∀ p q, m.1.1.coeff p q + m.2.1.coeff p (q - 1) = x.2.1.coeff p q - y.2.1.coeff p q) :
    (E1 (K := K)).beta.app V (toM1 m) = (E1 (K := K)).N.res h (toN1 x) - (E1 (K := K)).N.res h' (toN1 y) := by
  change toN1 (fromN1 ((E1 (K := K)).beta.app V (toM1 m))) = toN1 ((N1 (K := K)).res h x - (N1 (K := K)).res h' y)
  congr 1
  rw [ds_sub, ds_res, ds_res]
  apply Prod.ext <;> apply sec_ext <;> intro p q
  · simp only [E1_bet1, c_sub, c_res]; exact h1 p q
  · simp only [E1_bet2, c_sub, c_res]; exact h2 p q

theorem E1_alpha_eq {U0 U1 U2 U3 V : OpenX} (g0 : SubOpen U0 V) (g1 : SubOpen U1 V) (g2 : SubOpen U2 V)
    (g3 : SubOpen U3 V) (a : (lineBundle (K := K) (-2) (-2)).sec V) (x0 : (M1 (K := K)).sec U0)
    (x1 : (M1 (K := K)).sec U1) (x2 : (M1 (K := K)).sec U2) (x3 : (M1 (K := K)).sec U3)
    (h1 : ∀ p q, -a.1.coeff p (q - 1) = x0.1.1.coeff p q - x1.1.1.coeff p q - x2.1.1.coeff p q + x3.1.1.coeff p q)
    (h2 : ∀ p q, a.1.coeff p q = x0.2.1.coeff p q - x1.2.1.coeff p q - x2.2.1.coeff p q + x3.2.1.coeff p q) :
    (E1 (K := K)).alpha.app V a = (E1 (K := K)).M.res g0 (toM1 x0) - (E1 (K := K)).M.res g1 (toM1 x1)
      - (E1 (K := K)).M.res g2 (toM1 x2) + (E1 (K := K)).M.res g3 (toM1 x3) := by
  change toM1 (fromM1 ((E1 (K := K)).alpha.app V a)) = toM1 ((M1 (K := K)).res g0 x0 - (M1 (K := K)).res g1 x1
    - (M1 (K := K)).res g2 x2 + (M1 (K := K)).res g3 x3)
  congr 1
  rw [ds_add, ds_sub, ds_sub, ds_res, ds_res, ds_res, ds_res]
  apply Prod.ext <;> apply sec_ext <;> intro p q
  · simp only [E1_alp1, c_sub, c_add, c_res]; exact h1 p q
  · simp only [E1_alp2, c_sub, c_add, c_res]; exact h2 p q

theorem E1_gamma_eq {U : OpenX} (n : (N1 (K := K)).sec U)
    (h : ∀ p q, n.1.1.coeff p q + n.2.1.coeff (p - 1) q = if p = 0 ∧ q = 0 then 1 else 0) :
    (E1 (K := K)).gamma.app U (toN1 n) = oneS U :=
  sec_ext fun p q => by rw [E1_gam, c_oneS]; exact h p q

def toM2 {U : OpenX} (x : (M2 (K := K)).sec U) : (E2 (K := K)).M.sec U := x
def toN2 {U : OpenX} (x : (N2 (K := K)).sec U) : (E2 (K := K)).N.sec U := x
def fromM2 {U : OpenX} (x : (E2 (K := K)).M.sec U) : (M2 (K := K)).sec U := x
def fromN2 {U : OpenX} (x : (E2 (K := K)).N.sec U) : (N2 (K := K)).sec U := x

theorem E2_gam (U : OpenX) (n : (N2 (K := K)).sec U) (p q : ℤ) :
    ((E2 (K := K)).gamma.app U (toN2 n)).1.coeff p q = n.1.1.coeff p q + n.2.1.coeff p (q - 1) := by
  dsimp only [toN2, E2, yOutH, copairH, monoHom, shiftLP, lineBundle]; ring_nf
theorem E2_bet1 (U : OpenX) (m : (M2 (K := K)).sec U) (p q : ℤ) :
    (fromN2 ((E2 (K := K)).beta.app U (toM2 m))).1.1.coeff p q = -(m.1.1.coeff p (q - 1) + m.2.1.coeff (p - 1) (q - 1)) := by
  dsimp only [fromN2, toM2, E2, compH, yInH, xOutH, copairH, pairH, monoHom, shiftLP, lineBundle]; ring_nf
theorem E2_bet2 (U : OpenX) (m : (M2 (K := K)).sec U) (p q : ℤ) :
    (fromN2 ((E2 (K := K)).beta.app U (toM2 m))).2.1.coeff p q = m.1.1.coeff p q + m.2.1.coeff (p - 1) q := by
  dsimp only [fromN2, toM2, E2, compH, yInH, xOutH, copairH, pairH, monoHom, shiftLP, lineBundle]; ring_nf
theorem E2_alp1 (U : OpenX) (a : (lineBundle (K := K) (-2) (-2)).sec U) (p q : ℤ) :
    (fromM2 ((E2 (K := K)).alpha.app U a)).1.1.coeff p q = -a.1.coeff (p - 1) q := by
  dsimp only [fromM2, E2, xInH, pairH, monoHom, shiftLP]; ring_nf
theorem E2_alp2 (U : OpenX) (a : (lineBundle (K := K) (-2) (-2)).sec U) (p q : ℤ) :
    (fromM2 ((E2 (K := K)).alpha.app U a)).2.1.coeff p q = a.1.coeff p q := by
  dsimp only [fromM2, E2, xInH, pairH, monoHom, shiftLP]; ring_nf

theorem E2_beta_eq {U W V : OpenX} (h : SubOpen U V) (h' : SubOpen W V) (m : (M2 (K := K)).sec V)
    (x : (N2 (K := K)).sec U) (y : (N2 (K := K)).sec W)
    (h1 : ∀ p q, -(m.1.1.coeff p (q - 1) + m.2.1.coeff (p - 1) (q - 1)) = x.1.1.coeff p q - y.1.1.coeff p q)
    (h2 : ∀ p q, m.1.1.coeff p q + m.2.1.coeff (p - 1) q = x.2.1.coeff p q - y.2.1.coeff p q) :
    (E2 (K := K)).beta.app V (toM2 m) = (E2 (K := K)).N.res h (toN2 x) - (E2 (K := K)).N.res h' (toN2 y) := by
  change toN2 (fromN2 ((E2 (K := K)).beta.app V (toM2 m))) = toN2 ((N2 (K := K)).res h x - (N2 (K := K)).res h' y)
  congr 1
  rw [ds_sub, ds_res, ds_res]
  apply Prod.ext <;> apply sec_ext <;> intro p q
  · simp only [E2_bet1, c_sub, c_res]; exact h1 p q
  · simp only [E2_bet2, c_sub, c_res]; exact h2 p q

theorem E2_alpha_eq {U0 U1 U2 U3 V : OpenX} (g0 : SubOpen U0 V) (g1 : SubOpen U1 V) (g2 : SubOpen U2 V)
    (g3 : SubOpen U3 V) (a : (lineBundle (K := K) (-2) (-2)).sec V) (x0 : (M2 (K := K)).sec U0)
    (x1 : (M2 (K := K)).sec U1) (x2 : (M2 (K := K)).sec U2) (x3 : (M2 (K := K)).sec U3)
    (h1 : ∀ p q, -a.1.coeff (p - 1) q = x0.1.1.coeff p q - x1.1.1.coeff p q - x2.1.1.coeff p q + x3.1.1.coeff p q)
    (h2 : ∀ p q, a.1.coeff p q = x0.2.1.coeff p q - x1.2.1.coeff p q - x2.2.1.coeff p q + x3.2.1.coeff p q) :
    (E2 (K := K)).alpha.app V a = (E2 (K := K)).M.res g0 (toM2 x0) - (E2 (K := K)).M.res g1 (toM2 x1)
      - (E2 (K := K)).M.res g2 (toM2 x2) + (E2 (K := K)).M.res g3 (toM2 x3) := by
  change toM2 (fromM2 ((E2 (K := K)).alpha.app V a)) = toM2 ((M2 (K := K)).res g0 x0 - (M2 (K := K)).res g1 x1
    - (M2 (K := K)).res g2 x2 + (M2 (K := K)).res g3 x3)
  congr 1
  rw [ds_add, ds_sub, ds_sub, ds_res, ds_res, ds_res, ds_res]
  apply Prod.ext <;> apply sec_ext <;> intro p q
  · simp only [E2_alp1, c_sub, c_add, c_res]; exact h1 p q
  · simp only [E2_alp2, c_sub, c_add, c_res]; exact h2 p q

theorem E2_gamma_eq {U : OpenX} (n : (N2 (K := K)).sec U)
    (h : ∀ p q, n.1.1.coeff p q + n.2.1.coeff p (q - 1) = if p = 0 ∧ q = 0 then 1 else 0) :
    (E2 (K := K)).gamma.app U (toN2 n) = oneS U :=
  sec_ext fun p q => by rw [E2_gam, c_oneS]; exact h p q

theorem hasInv_E1 : HasInv (E1 (K := K)) (1) := by
  refine ⟨toN1 (mS (-1) (0) (0) (0) (1) ⟨io_u0 _ _ le_rfl, io_u0 _ _ le_rfl⟩, 0), toN1 (0, mS (-1) (0) (-1) (0) (1) ⟨io_u1 _ _ le_rfl, io_u0 _ _ le_rfl⟩), toN1 (mS (-1) (0) (0) (0) (1) ⟨io_u0 _ _ le_rfl, io_u1 _ _ le_rfl⟩, 0), toN1 (0, mS (-1) (0) (-1) (0) (1) ⟨io_u1 _ _ le_rfl, io_u1 _ _ le_rfl⟩),
    toM1 (mS (-2) (-1) (-1) (0) (-1) ⟨io_u01 _ _, io_u0 _ _ le_rfl⟩, 0), toM1 (0, mS (-2) (-1) (-1) (-1) (-1) ⟨io_u01 _ _, io_u1 _ _ le_rfl⟩), toM1 (0, 0), toM1 (0, 0),
    mS (-2) (-2) (-1) (-1) (1) ⟨io_u01 _ _, io_u01 _ _⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · refine E1_gamma_eq _ ?_; intro p q; simp only [c_mS, c_zero]; (try split_ifs) <;> first | omega | norm_num
  · refine E1_gamma_eq _ ?_; intro p q; simp only [c_mS, c_zero]; (try split_ifs) <;> first | omega | norm_num
  · refine E1_gamma_eq _ ?_; intro p q; simp only [c_mS, c_zero]; (try split_ifs) <;> first | omega | norm_num
  · refine E1_gamma_eq _ ?_; intro p q; simp only [c_mS, c_zero]; (try split_ifs) <;> first | omega | norm_num
  · refine E1_beta_eq _ _ _ _ _ ?_ ?_ <;> (intro p q; simp only [c_mS, c_zero]; (try split_ifs) <;> first | omega | norm_num)
  · refine E1_beta_eq _ _ _ _ _ ?_ ?_ <;> (intro p q; simp only [c_mS, c_zero]; (try split_ifs) <;> first | omega | norm_num)
  · refine E1_beta_eq _ _ _ _ _ ?_ ?_ <;> (intro p q; simp only [c_mS, c_zero]; (try split_ifs) <;> first | omega | norm_num)
  · refine E1_beta_eq _ _ _ _ _ ?_ ?_ <;> (intro p q; simp only [c_mS, c_zero]; (try split_ifs) <;> first | omega | norm_num)
  · refine E1_alpha_eq _ _ _ _ _ _ _ _ _ ?_ ?_ <;> (intro p q; simp only [c_mS, c_zero]; (try split_ifs) <;> first | omega | norm_num)

theorem hasInv_E2 : HasInv (E2 (K := K)) (-1) := by
  refine ⟨toN2 (mS (0) (-1) (0) (0) (1) ⟨io_u0 _ _ le_rfl, io_u0 _ _ le_rfl⟩, 0), toN2 (mS (0) (-1) (0) (0) (1) ⟨io_u1 _ _ le_rfl, io_u0 _ _ le_rfl⟩, 0), toN2 (0, mS (0) (-1) (0) (-1) (1) ⟨io_u0 _ _ le_rfl, io_u1 _ _ le_rfl⟩), toN2 (0, mS (0) (-1) (0) (-1) (1) ⟨io_u1 _ _ le_rfl, io_u1 _ _ le_rfl⟩),
    toM2 (0, 0), toM2 (0, 0), toM2 (mS (-1) (-2) (0) (-1) (-1) ⟨io_u0 _ _ le_rfl, io_u01 _ _⟩, 0), toM2 (0, mS (-1) (-2) (-1) (-1) (-1) ⟨io_u1 _ _ le_rfl, io_u01 _ _⟩),
    mS (-2) (-2) (-1) (-1) (-1) ⟨io_u01 _ _, io_u01 _ _⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · refine E2_gamma_eq _ ?_; intro p q; simp only [c_mS, c_zero]; (try split_ifs) <;> first | omega | norm_num
  · refine E2_gamma_eq _ ?_; intro p q; simp only [c_mS, c_zero]; (try split_ifs) <;> first | omega | norm_num
  · refine E2_gamma_eq _ ?_; intro p q; simp only [c_mS, c_zero]; (try split_ifs) <;> first | omega | norm_num
  · refine E2_gamma_eq _ ?_; intro p q; simp only [c_mS, c_zero]; (try split_ifs) <;> first | omega | norm_num
  · refine E2_beta_eq _ _ _ _ _ ?_ ?_ <;> (intro p q; simp only [c_mS, c_zero]; (try split_ifs) <;> first | omega | norm_num)
  · refine E2_beta_eq _ _ _ _ _ ?_ ?_ <;> (intro p q; simp only [c_mS, c_zero]; (try split_ifs) <;> first | omega | norm_num)
  · refine E2_beta_eq _ _ _ _ _ ?_ ?_ <;> (intro p q; simp only [c_mS, c_zero]; (try split_ifs) <;> first | omega | norm_num)
  · refine E2_beta_eq _ _ _ _ _ ?_ ?_ <;> (intro p q; simp only [c_mS, c_zero]; (try split_ifs) <;> first | omega | norm_num)
  · refine E2_alpha_eq _ _ _ _ _ _ _ _ _ ?_ ?_ <;> (intro p q; simp only [c_mS, c_zero]; (try split_ifs) <;> first | omega | norm_num)

theorem hasInv_triv (E : TE (K := K)) (hb : ∀ U m, E.beta.app U m = E.N.zero U) : HasInv E 0 := by
  obtain ⟨n00, h00⟩ := E.gamma_surj (.u0, .u0) (oneS _)
  obtain ⟨n10, h10⟩ := E.gamma_surj (.u1, .u0) (oneS _)
  obtain ⟨n01, h01⟩ := E.gamma_surj (.u0, .u1) (oneS _)
  obtain ⟨n11, h11⟩ := E.gamma_surj (.u1, .u1) (oneS _)
  have dz : ∀ {U U' V : OpenX} (h1 : SubOpen U V) (h2 : SubOpen U' V) (x : E.N.sec U)
      (y : E.N.sec U'), E.gamma.app _ x = oneS _ → E.gamma.app _ y = oneS _ →
      E.N.res h1 x - E.N.res h2 y = 0 := by
    intro U U' V h1 h2 x y hx hy
    obtain ⟨m, hm⟩ := E.exact_N _ _ (gamma_res_diff E h1 h2 x y hx hy)
    rw [← hm, hb]; rfl
  refine ⟨n00, n10, n01, n11, 0, 0, 0, 0, 0, h00, h10, h01, h11, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · rw [app_zero, dz _ _ _ _ h00 h10]
  · rw [app_zero, dz _ _ _ _ h01 h11]
  · rw [app_zero, dz _ _ _ _ h00 h01]
  · rw [app_zero, dz _ _ _ _ h10 h11]
  · rw [app_zero, res_zero, res_zero, res_zero, res_zero]; abel

/-! vanishing of homs between line bundles -/
def coeffHom (a b : ℤ) (U : OpenX) (s t : ℤ) : (lineBundle (K := K) a b).sec U →+ K :=
  AddMonoidHom.mk' (fun x => x.1.coeff s t) (fun _ _ => rfl)

theorem coeff_sum {a b : ℤ} {U : OpenX} {ι : Type} (S : Finset ι)
    (f : ι → (lineBundle (K := K) a b).sec U) (s t : ℤ) :
    (∑ i ∈ S, f i).1.coeff s t = ∑ i ∈ S, (f i).1.coeff s t :=
  map_sum (coeffHom a b U s t) f S

abbrev WW : OpenX := (.u01, .u01)

def mW (a b s t : ℤ) (c : K) : (lineBundle (K := K) a b).sec WW :=
  mS a b s t c ⟨io_u01 _ _, io_u01 _ _⟩

theorem c_mW (a b s t : ℤ) (c : K) (p q : ℤ) :
    (mW a b s t c).1.coeff p q = if p = s ∧ q = t then c else 0 := rfl

theorem sec_W_sum (a b : ℤ) (y : (lineBundle (K := K) a b).sec WW) :
    ∃ S : Finset (ℤ × ℤ), y = ∑ z ∈ S, mW a b z.1 z.2 (y.1.coeff z.1 z.2) := by
  obtain ⟨B, hB⟩ := y.1.has_bound
  refine ⟨Finset.Icc (-(B : ℤ)) B ×ˢ Finset.Icc (-(B : ℤ)) B, sec_ext fun s t => ?_⟩
  rw [coeff_sum]
  simp only [c_mW]
  rw [Finset.sum_eq_single (s, t)]
  · simp
  · rintro ⟨z1, z2⟩ _ hz
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact hz (by rw [h1, h2])
  · intro hst
    rw [if_pos ⟨rfl, rfl⟩]
    apply hB
    simp only [Finset.mem_product, Finset.mem_Icc, not_and_or, not_le] at hst
    omega

theorem hvW : (WW).2 ≠ .u1 := by decide
theorem hvW' : (WW).2 ≠ .u0 := by decide
theorem huW : (WW).1 ≠ .u1 := by decide
theorem huW' : (WW).1 ≠ .u0 := by decide

theorem vanishV_base (a b a' b' : ℤ) (hb : -1 ≤ b) (hb' : b' ≤ -2)
    (φ : SheafHom (lineBundle (K := K) a b) (lineBundle a' b')) (p : ℤ) (c : K) :
    φ.app WW (mW a b p 0 c) = 0 := by
  let e0 : (lineBundle (K := K) a b).sec (.u01, .u0) := mS a b p 0 c ⟨io_u01 _ _, io_u0 _ _ le_rfl⟩
  let e1 : (lineBundle (K := K) a b).sec (.u01, .u1) := mS a b p (-1) c ⟨io_u01 _ _, io_u1 _ _ hb⟩
  have E0 : mW a b p 0 c = (lineBundle a b).res (sy _ _) e0 := sec_ext fun _ _ => rfl
  have E1' : mW a b p 0 c = (lineBundle a b).actV hvW ((lineBundle a b).res (sy _ _) e1) :=
    sec_ext fun s t => by
      show (if s = p ∧ t = 0 then c else 0) = (if s = p ∧ t - 1 = -1 then c else 0)
      split_ifs <;> first | rfl | omega
  apply sec_ext; intro s t
  rw [c_zero]
  by_contra hne
  have A : (φ.app WW (mW a b p 0 c)).1.coeff s t = (φ.app _ e0).1.coeff s t := by
    rw [E0, φ.app_res]; rfl
  have B : (φ.app WW (mW a b p 0 c)).1.coeff s t = (φ.app _ e1).1.coeff s (t - 1) := by
    rw [E1', φ.app_actV, φ.app_res]; rfl
  have h0 : 0 ≤ t := ((φ.app _ e0).2 s t (A ▸ hne)).2
  have h1 : t - 1 ≤ b' := ((φ.app _ e1).2 s (t - 1) (B ▸ hne)).2
  omega

theorem vanishV_mono (a b a' b' : ℤ) (hb : -1 ≤ b) (hb' : b' ≤ -2)
    (φ : SheafHom (lineBundle (K := K) a b) (lineBundle a' b')) (p : ℤ) (c : K) (q : ℤ) :
    φ.app WW (mW a b p q c) = 0 := by
  induction q using Int.induction_on with
  | zero => exact vanishV_base a b a' b' hb hb' φ p c
  | succ i ih =>
    have : mW a b p (↑i + 1) c = (lineBundle a b).actV hvW (mW a b p (↑i) c) := sec_ext fun s t => by
      show (if s = p ∧ t = ↑i + 1 then c else 0) = (if s = p ∧ t - 1 = ↑i then c else 0)
      split_ifs <;> first | rfl | omega
    rw [this, φ.app_actV, ih]; rfl
  | pred i ih =>
    have : mW a b p (-↑i - 1) c = (lineBundle a b).actVInv hvW' (mW a b p (-↑i) c) :=
      sec_ext fun s t => by
        show (if s = p ∧ t = -↑i - 1 then c else 0) = (if s = p ∧ t + 1 = -↑i then c else 0)
        split_ifs <;> first | rfl | omega
    rw [this, φ.app_actVInv, ih]; rfl

theorem vanishU_base (a b a' b' : ℤ) (ha : -1 ≤ a) (ha' : a' ≤ -2)
    (φ : SheafHom (lineBundle (K := K) a b) (lineBundle a' b')) (q : ℤ) (c : K) :
    φ.app WW (mW a b 0 q c) = 0 := by
  let e0 : (lineBundle (K := K) a b).sec (.u0, .u01) := mS a b 0 q c ⟨io_u0 _ _ le_rfl, io_u01 _ _⟩
  let e1 : (lineBundle (K := K) a b).sec (.u1, .u01) := mS a b (-1) q c ⟨io_u1 _ _ ha, io_u01 _ _⟩
  have E0 : mW a b 0 q c = (lineBundle a b).res (sx _ _) e0 := sec_ext fun _ _ => rfl
  have E1' : mW a b 0 q c = (lineBundle a b).actU huW ((lineBundle a b).res (sx _ _) e1) :=
    sec_ext fun s t => by
      show (if s = 0 ∧ t = q then c else 0) = (if s - 1 = -1 ∧ t = q then c else 0)
      split_ifs <;> first | rfl | omega
  apply sec_ext; intro s t
  rw [c_zero]
  by_contra hne
  have A : (φ.app WW (mW a b 0 q c)).1.coeff s t = (φ.app _ e0).1.coeff s t := by
    rw [E0, φ.app_res]; rfl
  have B : (φ.app WW (mW a b 0 q c)).1.coeff s t = (φ.app _ e1).1.coeff (s - 1) t := by
    rw [E1', φ.app_actU, φ.app_res]; rfl
  have h0 : 0 ≤ s := ((φ.app _ e0).2 s t (A ▸ hne)).1
  have h1 : s - 1 ≤ a' := ((φ.app _ e1).2 (s - 1) t (B ▸ hne)).1
  omega

theorem vanishU_mono (a b a' b' : ℤ) (ha : -1 ≤ a) (ha' : a' ≤ -2)
    (φ : SheafHom (lineBundle (K := K) a b) (lineBundle a' b')) (q : ℤ) (c : K) (p : ℤ) :
    φ.app WW (mW a b p q c) = 0 := by
  induction p using Int.induction_on with
  | zero => exact vanishU_base a b a' b' ha ha' φ q c
  | succ i ih =>
    have : mW a b (↑i + 1) q c = (lineBundle a b).actU huW (mW a b (↑i) q c) := sec_ext fun s t => by
      show (if s = ↑i + 1 ∧ t = q then c else 0) = (if s - 1 = ↑i ∧ t = q then c else 0)
      split_ifs <;> first | rfl | omega
    rw [this, φ.app_actU, ih]; rfl
  | pred i ih =>
    have : mW a b (-↑i - 1) q c = (lineBundle a b).actUInv huW' (mW a b (-↑i) q c) :=
      sec_ext fun s t => by
        show (if s = -↑i - 1 ∧ t = q then c else 0) = (if s + 1 = -↑i ∧ t = q then c else 0)
        split_ifs <;> first | rfl | omega
    rw [this, φ.app_actUInv, ih]; rfl

theorem vanish_of_mono {a b a' b' : ℤ} (φ : SheafHom (lineBundle (K := K) a b) (lineBundle a' b'))
    (hm : ∀ p q c, φ.app WW (mW a b p q c) = 0) (U : OpenX) (x : (lineBundle (K := K) a b).sec U) :
    φ.app U x = (lineBundle a' b').zero U := by
  have hW : ∀ y, φ.app WW y = 0 := by
    intro y
    obtain ⟨S, hS⟩ := sec_W_sum a b y
    rw [hS]
    exact (map_sum (homAdd φ WW) _ S).trans (Finset.sum_eq_zero fun z _ => hm _ _ _)
  apply sec_ext; intro s t
  have h2 : φ.app WW ((lineBundle a b).res (sw U) x) = (lineBundle a' b').res (sw U) (φ.app U x) :=
    φ.app_res _ _
  rw [hW] at h2
  exact (congrArg (fun z : (lineBundle (K := K) a' b').sec WW => z.1.coeff s t) h2).symm

theorem vanish1 (φ : SheafHom (lineBundle (K := K) (-2) (-1)) (lineBundle (-1) (-2))) (U : OpenX)
    (x : (lineBundle (K := K) (-2) (-1)).sec U) : φ.app U x = (lineBundle (-1) (-2)).zero U :=
  vanish_of_mono φ (fun p q c => vanishV_mono _ _ _ _ (by norm_num) (by norm_num) φ p c q) U x

theorem vanish2 (φ : SheafHom (lineBundle (K := K) (-1) (-2)) (lineBundle (-2) (-1))) (U : OpenX)
    (x : (lineBundle (K := K) (-1) (-2)).sec U) : φ.app U x = (lineBundle (-2) (-1)).zero U :=
  vanish_of_mono φ (fun p q c => vanishU_mono _ _ _ _ (by norm_num) (by norm_num) φ q c p) U x

theorem zero_of_add {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A → B)
    (h : ∀ x y, f (x + y) = f x + f y) : f 0 = 0 := (AddMonoidHom.mk' f h).map_zero

def dfst {F G : QcohSheaf K} {U : OpenX} (x : (directSum F G).sec U) : F.sec U := x.1
def dsnd {F G : QcohSheaf K} {U : OpenX} (x : (directSum F G).sec U) : G.sec U := x.2

def zeroH (F G : QcohSheaf K) : SheafHom F G where
  app _ _ := 0
  app_add _ _ _ := (add_zero _).symm
  app_smul U r _ := (zero_of_add (G.smul U r) (G.smul_add U r)).symm
  app_actU h _ := (zero_of_add (G.actU h) (G.actU_add h)).symm
  app_actUInv h _ := (zero_of_add (G.actUInv h) (G.actUInv_add h)).symm
  app_actV h _ := (zero_of_add (G.actV h) (G.actV_add h)).symm
  app_actVInv h _ := (zero_of_add (G.actVInv h) (G.actVInv_add h)).symm
  app_res h _ := (res_zero G h).symm

def inlH (F G : QcohSheaf K) : SheafHom F (directSum F G) := pairH (idH F) (zeroH F G)
def inrH (F G : QcohSheaf K) : SheafHom G (directSum F G) := pairH (zeroH G F) (idH G)

theorem no_hom12 : ¬ Nonempty (TwoExtHom (E1 (K := K)) E2) := by
  rintro ⟨f⟩
  have key : ∀ m : (E1 (K := K)).M.sec WW, f.phiM.app WW m = 0 := by
    intro m
    have hm : m = (E1 (K := K)).M.add WW
        (toM1 ((inlH (lineBundle (K := K) (-2) (-1)) (lineBundle (-2) (-1))).app WW (dfst (fromM1 m))))
        (toM1 ((inrH (lineBundle (K := K) (-2) (-1)) (lineBundle (-2) (-1))).app WW (dsnd (fromM1 m)))) := by
      change toM1 (fromM1 m) = toM1 ((M1 (K := K)).add WW
        ((inlH (lineBundle (K := K) (-2) (-1)) (lineBundle (-2) (-1))).app WW (dfst (fromM1 m)))
        ((inrH (lineBundle (K := K) (-2) (-1)) (lineBundle (-2) (-1))).app WW (dsnd (fromM1 m))))
      congr 1
      exact Prod.ext (add_zero _).symm (zero_add _).symm
    rw [hm, f.phiM.app_add]
    have h1 : f.phiM.app WW (toM1 ((inlH (lineBundle (K := K) (-2) (-1)) (lineBundle (-2) (-1))).app WW
        (dfst (fromM1 m)))) = 0 :=
      Prod.ext (vanish1 (compH (fstH (F := lineBundle (K := K) (-1) (-2)) (G := lineBundle (-1) (-2)))
          (compH f.phiM (inlH _ _))) WW _)
        (vanish1 (compH (sndH (F := lineBundle (K := K) (-1) (-2)) (G := lineBundle (-1) (-2)))
          (compH f.phiM (inlH _ _))) WW _)
    have h2 : f.phiM.app WW (toM1 ((inrH (lineBundle (K := K) (-2) (-1)) (lineBundle (-2) (-1))).app WW
        (dsnd (fromM1 m)))) = 0 :=
      Prod.ext (vanish1 (compH (fstH (F := lineBundle (K := K) (-1) (-2)) (G := lineBundle (-1) (-2)))
          (compH f.phiM (inrH _ _))) WW _)
        (vanish1 (compH (sndH (F := lineBundle (K := K) (-1) (-2)) (G := lineBundle (-1) (-2)))
          (compH f.phiM (inrH _ _))) WW _)
    rw [h1, h2]
    exact add_zero (0 : (E2 (K := K)).M.sec WW)
  have h := f.sq1 WW (mW (-2) (-2) 0 0 (1 : K))
  rw [key] at h
  have h' := E2.alpha_inj WW _ 0 (h.symm.trans (app_zero _ _).symm)
  have := congrArg (fun z : (lineBundle (K := K) (-2) (-2)).sec WW => z.1.coeff 0 0) h'
  simp [c_mW, c_zero] at this

theorem no_hom21 : ¬ Nonempty (TwoExtHom (E2 (K := K)) E1) := by
  rintro ⟨f⟩
  have key : ∀ m : (E2 (K := K)).M.sec WW, f.phiM.app WW m = 0 := by
    intro m
    have hm : m = (E2 (K := K)).M.add WW
        (toM2 ((inlH (lineBundle (K := K) (-1) (-2)) (lineBundle (-1) (-2))).app WW (dfst (fromM2 m))))
        (toM2 ((inrH (lineBundle (K := K) (-1) (-2)) (lineBundle (-1) (-2))).app WW (dsnd (fromM2 m)))) := by
      change toM2 (fromM2 m) = toM2 ((M2 (K := K)).add WW
        ((inlH (lineBundle (K := K) (-1) (-2)) (lineBundle (-1) (-2))).app WW (dfst (fromM2 m)))
        ((inrH (lineBundle (K := K) (-1) (-2)) (lineBundle (-1) (-2))).app WW (dsnd (fromM2 m))))
      congr 1
      exact Prod.ext (add_zero _).symm (zero_add _).symm
    rw [hm, f.phiM.app_add]
    have h1 : f.phiM.app WW (toM2 ((inlH (lineBundle (K := K) (-1) (-2)) (lineBundle (-1) (-2))).app WW
        (dfst (fromM2 m)))) = 0 :=
      Prod.ext (vanish2 (compH (fstH (F := lineBundle (K := K) (-2) (-1)) (G := lineBundle (-2) (-1)))
          (compH f.phiM (inlH _ _))) WW _)
        (vanish2 (compH (sndH (F := lineBundle (K := K) (-2) (-1)) (G := lineBundle (-2) (-1)))
          (compH f.phiM (inlH _ _))) WW _)
    have h2 : f.phiM.app WW (toM2 ((inrH (lineBundle (K := K) (-1) (-2)) (lineBundle (-1) (-2))).app WW
        (dsnd (fromM2 m)))) = 0 :=
      Prod.ext (vanish2 (compH (fstH (F := lineBundle (K := K) (-2) (-1)) (G := lineBundle (-2) (-1)))
          (compH f.phiM (inrH _ _))) WW _)
        (vanish2 (compH (sndH (F := lineBundle (K := K) (-2) (-1)) (G := lineBundle (-2) (-1)))
          (compH f.phiM (inrH _ _))) WW _)
    rw [h1, h2]
    exact add_zero (0 : (E1 (K := K)).M.sec WW)
  have h := f.sq1 WW (mW (-2) (-2) 0 0 (1 : K))
  rw [key] at h
  have h' := E1.alpha_inj WW _ 0 (h.symm.trans (app_zero _ _).symm)
  have := congrArg (fun z : (lineBundle (K := K) (-2) (-2)).sec WW => z.1.coeff 0 0) h'
  simp [c_mW, c_zero] at this

theorem yE2 : YonedaEquiv (E2 (K := K)) E1neg :=
  YonedaEquiv.trans (YonedaEquiv.symm (YonedaEquiv.step homMid2)) (YonedaEquiv.step homMidNeg)

end OMA.S_mo_275856.Pf

open OMA.S_mo_275856 OMA.S_mo_275856.Pf

theorem OMA.solution : type_of% @OMA.S_mo_275856.main := by
  intro K _
  refine ⟨E1, E2, E1neg, Emid, rfl, rfl, fun hM hN => ⟨fun U a => ?_, fun U m => ?_, fun U n => ?_⟩,
    rfl, rfl, fun hM hN => ⟨fun U a => ?_, fun U m => ?_, fun U n => ?_⟩, vanish1, vanish2,
    ⟨no_hom12, no_hom21⟩, isNeg_E1, rfl, rfl, ⟨homMidNeg⟩, ⟨homMid2⟩, yE2, ⟨fun h => ?_, fun h2 => ?_⟩,
    fun E0 hb => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact Prod.ext (funext₂ fun p q => E1_alpha1 U a p q) (funext₂ fun p q => E1_alpha2 U a p q)
  · exact Prod.ext (funext₂ fun p q => E1_beta1 U m p q) (funext₂ fun p q => E1_beta2 U m p q)
  · exact funext₂ fun p q => E1_gamma U n p q
  · exact Prod.ext (funext₂ fun p q => E2_alpha1 U a p q) (funext₂ fun p q => E2_alpha2 U a p q)
  · exact Prod.ext (funext₂ fun p q => E2_beta1 U m p q) (funext₂ fun p q => E2_beta2 U m p q)
  · exact funext₂ fun p q => E2_gamma U n p q
  · have h1 := (hasInv_yoneda h 1).mp hasInv_E1
    have := hasInv_unique _ _ _ h1 hasInv_E2
    linear_combination this
  · exact YonedaEquiv.trans (YonedaEquiv.step (homChar2 h2)) (YonedaEquiv.symm yE2)
  · exact one_ne_zero (hasInv_unique _ _ _ ((hasInv_yoneda h 1).mp hasInv_E1) (hasInv_triv E0 hb))
  · exact neg_ne_zero.mpr one_ne_zero
      (hasInv_unique _ _ _ ((hasInv_yoneda h (-1)).mp hasInv_E2) (hasInv_triv E0 hb))
