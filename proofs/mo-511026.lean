import OMAStatements.S_mo_511026
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_511026

namespace X322D

lemma cm_ext {R : Type} [Ring R] {X Y : CochainComplex R} (φ ψ : ChainMap X Y)
    (h : ∀ i x, φ.f i x = ψ.f i x) : φ = ψ := by
  cases φ; cases ψ; congr; funext i; exact LinearMap.ext (h i)

lemma ch_ext {R : Type} [Ring R] {X Y : CochainComplex R} {f g : ChainMap X Y}
    (H H' : ChainHomotopy f g) (h : ∀ i j hji x, H.h i j hji x = H'.h i j hji x) : H = H' := by
  cases H; cases H'; congr; funext i j hji; exact LinearMap.ext (h i j hji)

lemma d_cast {R : Type} [Ring R] (X : CochainComplex R) {i j i' j' : ℤ} (hi : i = i') (hj : j = j')
    (h : i + 1 = j) (h' : i' + 1 = j') (x : X.obj i) :
    X.d i' j' h' (castObj X hi x) = castObj X hj (X.d i j h x) := by
  subst hi; subst hj; rfl

lemma cast_cast {R : Type} [Ring R] (X : CochainComplex R) {i j l : ℤ} (h1 : i = j) (h2 : j = l)
    (x : X.obj i) : castObj X h2 (castObj X h1 x) = castObj X (h1.trans h2) x := by
  subst h1; subst h2; rfl

lemma cast_rfl {R : Type} [Ring R] (X : CochainComplex R) {i : ℤ} (h : i = i) (x : X.obj i) :
    castObj X h x = x := rfl

lemma map_cast {R : Type} [Ring R] {X Y : CochainComplex R} (φ : ChainMap X Y) {i j : ℤ}
    (h : i = j) (x : X.obj i) : φ.f j (castObj X h x) = castObj Y h (φ.f i x) := by
  subst h; rfl

variable {k : Type} [CommRing k]

lemma sph_zero {m i : ℤ} (h : i + m ≠ 0) (u : (sphereComplex k m).obj i) : u = 0 :=
  funext fun p => (h p.down).elim

/-- evaluation on a sphere -/
def ev (m i : ℤ) : (sphereComplex k m).obj i →ₗ[k] k where
  toFun u := if h : i + m = 0 then u ⟨h⟩ else 0
  map_add' u v := by split_ifs <;> first | rfl | simp
  map_smul' c u := by split_ifs <;> first | rfl | simp

lemma ev_pos {m i : ℤ} (h : i + m = 0) (u : (sphereComplex k m).obj i) : ev m i u = u ⟨h⟩ := by
  show (if h : i + m = 0 then u ⟨h⟩ else 0) = _; rw [dif_pos h]

lemma ev_neg {m i : ℤ} (h : ¬ i + m = 0) (u : (sphereComplex k m).obj i) : ev m i u = 0 := by
  show (if h : i + m = 0 then u ⟨h⟩ else 0) = _; rw [dif_neg h]

/-- the unit element of a sphere -/
def one (m i : ℤ) : (sphereComplex k m).obj i := fun _ => 1

lemma sph_eq {m i : ℤ} (h : i + m = 0) (u : (sphereComplex k m).obj i) :
    u = ev m i u • one m i := by
  funext p; rw [ev_pos h]; show u p = u ⟨h⟩ * 1; rw [mul_one]

lemma ev_one {m i : ℤ} (h : i + m = 0) : ev m i (one (k := k) m i) = 1 := by
  rw [ev_pos h]; rfl

/-- maps into a sphere -/
def homToSph (X : CochainComplex k) (m i : ℤ) (hi : i + 1 + m = 0) :
    ChainMap X (sphereComplex k m) ≃
      {g : X.obj (i + 1) →ₗ[k] k // ∀ x : X.obj i, g (X.d i (i + 1) rfl x) = 0} where
  toFun φ := ⟨(LinearMap.proj (φ := fun _ : PLift (i + 1 + m = 0) => k) ⟨hi⟩).comp (φ.f (i + 1)),
    fun x => by
      have := φ.comm i (i + 1) rfl x
      show φ.f (i + 1) (X.d i (i + 1) rfl x) ⟨hi⟩ = 0
      rw [← this]; rfl⟩
  invFun g :=
    { f := fun l =>
        { toFun := fun x p => g.1 (castObj X (by have := p.down; omega) x)
          map_add' := fun x y => by
            funext p
            show g.1 (castObj X _ (x + y)) = g.1 (castObj X _ x) + g.1 (castObj X _ y)
            rw [map_add, map_add]
          map_smul' := fun c x => by
            funext p
            show g.1 (castObj X _ (c • x)) = c * g.1 (castObj X _ x)
            rw [map_smul, map_smul]; rfl }
      comm := fun l j h x => by
        funext p
        have hj : j = i + 1 := by have := p.down; omega
        have hl : l = i := by omega
        show (0 : k) = g.1 (castObj X _ (X.d l j h x))
        rw [← d_cast X hl hj h rfl x]
        exact (g.2 _).symm }
  left_inv φ := by
    apply cm_ext
    intro l x
    funext p
    obtain rfl : l = i + 1 := by have := p.down; omega
    rfl
  right_inv g := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    rfl

/-- maps out of a sphere -/
def homFromSph (Y : CochainComplex k) (m i : ℤ) (hi : i + m = 0) :
    ChainMap (sphereComplex k m) Y ≃ {y : Y.obj i // Y.d i (i + 1) rfl y = 0} where
  toFun φ := ⟨φ.f i (one (k := k) m _), by
    rw [φ.comm i (i + 1) rfl]
    exact map_zero _⟩
  invFun y :=
    { f := fun l =>
        { toFun := fun u => ev m l u • (if h : i = l then castObj Y h y.1 else 0)
          map_add' := fun u v => by rw [map_add, add_smul]
          map_smul' := fun c u => by rw [map_smul, smul_eq_mul, mul_smul]; rfl }
      comm := fun l j h u => by
        show Y.d l j h (ev m l u • (if h : i = l then castObj Y h y.1 else 0)) =
          ev m j ((sphereComplex k m).d l j h u) • (if h : i = j then castObj Y h y.1 else 0)
        have h0 : (sphereComplex k m).d l j h u = 0 := rfl
        rw [h0, map_zero, zero_smul, map_smul]
        by_cases hl : i = l
        · subst hl
          obtain rfl : j = i + 1 := by omega
          rw [dif_pos rfl]
          show ev m i u • Y.d i (i + 1) rfl y.1 = 0
          rw [y.2, smul_zero]
        · rw [ev_neg (by omega), zero_smul] }
  left_inv φ := by
    apply cm_ext
    intro l u
    show ev m l u • (if h : i = l then castObj Y h (φ.f i (one (k := k) m _)) else 0) = φ.f l u
    by_cases hl : i = l
    · subst hl
      rw [dif_pos rfl]
      conv_rhs => rw [sph_eq hi u]
      rw [map_smul]
      rfl
    · rw [sph_zero (by omega) u, map_zero, map_zero, zero_smul]
  right_inv y := by
    apply Subtype.ext
    show ev m i (one (k := k) m _) • (if h : i = i then castObj Y h y.1 else 0) = y.1
    rw [ev_one hi, dif_pos rfl, one_smul]
    rfl

/-- null-homotopies of maps out of a sphere -/
def htpFromSph (Y : CochainComplex k) (m j : ℤ) (hj : j + 1 + m = 0)
    (φ : ChainMap (sphereComplex k m) Y) :
    ChainHomotopy φ (zeroChainMap _ Y) ≃
      {z : Y.obj j // Y.d j (j + 1) rfl z = φ.f (j + 1) (one (k := k) m _)} where
  toFun H := ⟨H.h (j + 1) j rfl (one (k := k) m _), by
    have := H.homotopy (j + 1) j (j + 1 + 1) rfl rfl (one (k := k) m _)
    have h2 : H.h (j + 1 + 1) (j + 1) rfl
        ((sphereComplex k m).d (j + 1) (j + 1 + 1) rfl (one (k := k) m _)) = 0 := map_zero _
    rw [h2, add_zero] at this
    rw [← this]
    show _ - 0 = _
    rw [sub_zero]⟩
  invFun z :=
    { h := fun l j' _ =>
        { toFun := fun u => ev m l u • (if h : j = j' then castObj Y h z.1 else 0)
          map_add' := fun u v => by rw [map_add, add_smul]
          map_smul' := fun c u => by rw [map_smul, smul_eq_mul, mul_smul]; rfl }
      homotopy := fun l j' l' hjl hll u => by
        show φ.f l u - 0 = Y.d j' l hjl (ev m l u • (if h : j = j' then castObj Y h z.1 else 0)) +
          ev m l' ((sphereComplex k m).d l l' hll u) • (if h : j = l then castObj Y h z.1 else 0)
        have h0 : (sphereComplex k m).d l l' hll u = 0 := rfl
        rw [h0, map_zero, zero_smul, add_zero, sub_zero, map_smul]
        by_cases hl : l + m = 0
        · obtain rfl : j' = j := by omega
          obtain rfl : l = j' + 1 := by omega
          rw [dif_pos rfl]
          show φ.f (j' + 1) u = ev m (j' + 1) u • Y.d j' (j' + 1) rfl z.1
          rw [z.2]
          conv_lhs => rw [sph_eq hl u]
          rw [map_smul]
        · rw [ev_neg hl, zero_smul, sph_zero hl u, map_zero] }
  left_inv H := by
    apply ch_ext
    intro l j' hjl u
    show ev m l u • (if h : j = j' then castObj Y h (H.h (j + 1) j rfl (one (k := k) m _)) else 0) =
      H.h l j' hjl u
    by_cases hl : l + m = 0
    · obtain rfl : j' = j := by omega
      obtain rfl : l = j' + 1 := by omega
      rw [dif_pos rfl]
      conv_rhs => rw [sph_eq hl u]
      rw [map_smul]
      rfl
    · rw [ev_neg hl, zero_smul, sph_zero hl u, map_zero]
  right_inv z := by
    apply Subtype.ext
    show ev m (j + 1) (one (k := k) m _) • (if h : j = j then castObj Y h z.1 else 0) = z.1
    rw [ev_one hj, dif_pos rfl, one_smul]
    rfl

end X322D

namespace X328

open X322D

variable {k : Type} [CommRing k]

lemma ks_add (a b : ℤ) : koszulSign (a + b) = koszulSign a * koszulSign b := by
  unfold koszulSign; split_ifs <;> omega

lemma ks_neg (a : ℤ) : koszulSign (-a) = koszulSign a := by
  unfold koszulSign; split_ifs <;> omega

lemma ks_mul_self (a : ℤ) : koszulSign a * koszulSign a = 1 := by
  unfold koszulSign; split_ifs <;> omega

lemma ks_succ (a : ℤ) : koszulSign (a + 1) = - koszulSign a := by
  unfold koszulSign; split_ifs <;> omega

lemma ks_one : koszulSign 1 = -1 := by unfold koszulSign; decide

lemma ks_smul_ks {M : Type} [AddCommGroup M] (a : ℤ) (x : M) :
    koszulSign a • koszulSign a • x = x := by
  rw [smul_smul, ks_mul_self, one_smul]

lemma cofib_d_eq {R : Type} [Ring R] {A B : CochainComplex R} (f : ChainMap A B)
    (i j : ℤ) (h : i + 1 = j) (p : (cofib f).obj i) :
    (cofib f).d i j h p = (B.d i j h p.1 + f.f j (castObj A (by omega) p.2),
      -A.d j (j + 1) rfl (castObj A (by omega) p.2)) := by
  subst h; rfl

lemma cofib_d_mk {R : Type} [Ring R] {A B : CochainComplex R} (f : ChainMap A B)
    (i j : ℤ) (h : i + 1 = j) (b : B.obj i) (a : A.obj (i + 1)) :
    (cofib f).d i j h (b, a) = (B.d i j h b + f.f j (castObj A (by omega) a),
      -A.d j (j + 1) rfl (castObj A (by omega) a)) := by
  subst h; rfl

lemma zc_eq {R : Type} [Ring R] {i : ℤ} (u v : (zeroComplex R).obj i) : u = v :=
  funext fun e => e.elim

def homToSph' (X : CochainComplex k) (m i j : ℤ) (h : i + 1 = j) (hj : j + m = 0) :
    ChainMap X (sphereComplex k m) ≃
      {g : X.obj j →ₗ[k] k // ∀ x : X.obj i, g (X.d i j h x) = 0} := by
  subst h; exact homToSph X m i hj

def homFromSph' (Y : CochainComplex k) (m i j : ℤ) (h : i + 1 = j) (hi : i + m = 0) :
    ChainMap (sphereComplex k m) Y ≃ {y : Y.obj i // Y.d i j h y = 0} := by
  subst h; exact homFromSph Y m i hi

lemma homFromSph'_val (Y : CochainComplex k) (m i j : ℤ) (h : i + 1 = j) (hi : i + m = 0)
    (φ : ChainMap (sphereComplex k m) Y) :
    (homFromSph' Y m i j h hi φ).1 = φ.f i (one m i) := by
  subst h; rfl

def htpFromSph' (Y : CochainComplex k) (m i j : ℤ) (h : j + 1 = i) (hi : i + m = 0)
    (φ : ChainMap (sphereComplex k m) Y) :
    ChainHomotopy φ (zeroChainMap _ Y) ≃
      {z : Y.obj j // Y.d j i h z = φ.f i (one (k := k) m i)} := by
  subst h; exact htpFromSph Y m j hi φ

/-! Part 5 -/

def part5a (n : ℤ) (A B : CochainComplex k) (f : ChainMap A B) :
    ChainMap (sphereComplex k n) (cofib f) ≃
      Σ η : ChainMap (sphereComplex k (n - 1)) A,
        ChainHomotopy (compChainMap f η) (zeroChainMap (sphereComplex k (n - 1)) B) :=
  (homFromSph' (cofib f) n (-n) (-n + 1) rfl (by omega)).trans <|
  (show {y : (cofib f).obj (-n) // (cofib f).d (-n) (-n + 1) rfl y = 0} ≃
      Σ a : {a : A.obj (-n + 1) // A.d (-n + 1) (-n + 1 + 1) rfl a = 0},
        {z : B.obj (-n) // B.d (-n) (-n + 1) rfl z = f.f (-n + 1) a.1} from
    { toFun := fun y => ⟨⟨y.1.2, by
          have := congrArg Prod.snd y.2
          change -A.d (-n + 1) (-n + 1 + 1) rfl y.1.2 = 0 at this
          exact neg_eq_zero.mp this⟩, ⟨-y.1.1, by
          have := congrArg Prod.fst y.2
          change B.d (-n) (-n + 1) rfl y.1.1 + f.f (-n + 1) y.1.2 = 0 at this
          rw [map_neg, neg_eq_iff_eq_neg, ← sub_eq_zero, sub_neg_eq_add]
          exact this⟩⟩
      invFun := fun p => ⟨(-p.2.1, p.1.1), by
          apply Prod.ext
          · change B.d (-n) (-n + 1) rfl (-p.2.1) + f.f (-n + 1) p.1.1 = 0
            rw [map_neg, p.2.2, neg_add_cancel]
          · change -A.d (-n + 1) (-n + 1 + 1) rfl p.1.1 = 0
            rw [p.1.2, neg_zero]⟩
      left_inv := fun y => by
        apply Subtype.ext
        change ((- -y.1.1), y.1.2) = y.1
        rw [neg_neg]; rfl
      right_inv := fun p => by
        apply Sigma.subtype_ext
        · rfl
        · exact neg_neg _ }).trans <|
  (Equiv.sigmaCongr (homFromSph' A (n - 1) (-n + 1) (-n + 1 + 1) rfl (by omega))
    (fun η => (htpFromSph' B (n - 1) (-n + 1) (-n) (by omega) (by omega)
      (compChainMap f η)).trans (Equiv.subtypeEquivRight (fun z => by
        rw [homFromSph'_val]; rfl)))).symm

def isoToEquivPre {R : Type} [Ring R] {X Y Z : CochainComplex R} (e : ChainIso X Y) :
    ChainMap X Z ≃ ChainMap Y Z where
  toFun φ := compChainMap φ e.invFun
  invFun ψ := compChainMap ψ e.toFun
  left_inv φ := cm_ext _ _ fun i x => by
    change φ.f i (e.invFun.f i (e.toFun.f i x)) = _; rw [e.left_inv]
  right_inv ψ := cm_ext _ _ fun i x => by
    change ψ.f i (e.toFun.f i (e.invFun.f i x)) = _; rw [e.right_inv]

def part5b (B : CochainComplex k) (g₀ : ChainMap (zeroComplex k) B) :
    ChainIso (cofib g₀) B where
  toFun := { f := fun i => LinearMap.fst k _ _
             comm := fun i j h x => by
              rw [cofib_d_eq]; change _ = B.d i j h x.1 + _
              rw [zc_eq (castObj (zeroComplex k) _ x.2) 0, map_zero, add_zero]; rfl }
  invFun := cofibInl g₀
  left_inv i x := Prod.ext rfl (zc_eq _ _)
  right_inv i y := rfl

end X328

namespace X328

open X322D

variable {k : Type} [CommRing k]

def part4a (A : CochainComplex k) (f₀ : ChainMap A (zeroComplex k)) :
    ChainIso (cofib f₀) (shiftComplex A 1) where
  toFun := { f := fun i => LinearMap.snd k ((zeroComplex k).obj i) (A.obj (i + 1))
             comm := fun i j h x => by
              rw [cofib_d_eq]
              change koszulSign 1 • A.d (i + 1) (j + 1) _ x.2 = -A.d j (j + 1) rfl (castObj A _ x.2)
              rw [d_cast A (show i + 1 = j by omega) (rfl : j + 1 = j + 1)
                (show i + 1 + 1 = j + 1 by omega), cast_rfl, ks_one, neg_one_smul] }
  invFun := { f := fun i => LinearMap.inr k ((zeroComplex k).obj i) (A.obj (i + 1))
              comm := fun i j h (x : A.obj (i + 1)) => by
                rw [cofib_d_eq]
                apply Prod.ext
                · exact zc_eq _ _
                · change -A.d j (j + 1) rfl (castObj A _ x) = koszulSign 1 • A.d (i + 1) (j + 1) _ x
                  rw [d_cast A (show i + 1 = j by omega) (rfl : j + 1 = j + 1)
                    (show i + 1 + 1 = j + 1 by omega), cast_rfl, ks_one, neg_one_smul] }
  left_inv i x := Prod.ext (zc_eq _ _) rfl
  right_inv i y := rfl

def part4b (n : ℤ) (A : CochainComplex k) (f₀ : ChainMap A (zeroComplex k)) :
    ChainMap (cofib f₀) (sphereComplex k (-n)) ≃ ChainMap A (sphereComplex k (-(n + 1))) :=
  (isoToEquivPre (part4a A f₀)).trans <|
  (homToSph' (shiftComplex A 1) (-n) (n - 1) n (by omega) (by omega)).trans <|
  (Equiv.subtypeEquivRight (fun (g : A.obj (n + 1) →ₗ[k] k) => by
    change (∀ x, g (koszulSign 1 • A.d (n - 1 + 1) (n + 1) _ x) = 0) ↔ _
    refine forall_congr' fun x => ?_
    rw [ks_one, neg_one_smul, map_neg, neg_eq_zero])).trans <|
  (homToSph' A (-(n + 1)) (n - 1 + 1) (n + 1) _ (by omega)).symm

def part4c (A : CochainComplex k) (f₀ : ChainMap A (zeroComplex k)) :
    ChainIso (fib f₀) A where
  toFun := fibProj f₀
  invFun := { f := fun i => LinearMap.inr k _ _
              comm := fun i j h x => Prod.ext (zc_eq _ _) rfl }
  left_inv i x := Prod.ext (zc_eq _ _) rfl
  right_inv i y := rfl

def part1b {R : Type} [Ring R] {A B : CochainComplex R} (f : ChainMap A B) :
    ChainIso (fib f) (shiftComplex (cofib f) (-1)) where
  toFun := { f := fun i => LinearMap.prodMap LinearMap.id (castObj A (by omega))
             comm := fun i j h (x : B.obj (i - 1) × A.obj i) => by
              change koszulSign (-1) • (cofib f).d (i + -1) (j + -1) _ (x.1, castObj A _ x.2) =
                (-B.d (i - 1) (j - 1) _ x.1 - castObj B _ (f.f i x.2), castObj A _ (A.d i j h x.2))
              rw [ks_neg, ks_one, neg_one_smul, cofib_d_mk]
              apply Prod.ext
              · change -(B.d (i + -1) (j + -1) _ x.1 + f.f (j + -1) (castObj A _ (castObj A _ x.2))) = _
                rw [X322D.cast_cast, map_cast, neg_add]; exact (sub_eq_add_neg _ _).symm
              · change - -A.d (j + -1) (j + -1 + 1) rfl (castObj A _ (castObj A _ x.2)) = _
                rw [neg_neg, X322D.cast_cast, d_cast A _ _ h] }
  invFun := { f := fun i => LinearMap.prodMap LinearMap.id (castObj A (by omega))
              comm := fun i j h (x : B.obj (i + -1) × A.obj (i + -1 + 1)) => by
                obtain ⟨b, a⟩ := x
                change (-B.d (i - 1) (j - 1) _ b - castObj B _ (f.f i (castObj A _ a)),
                    A.d i j h (castObj A _ a)) =
                  (((koszulSign (-1) • (cofib f).d (i + -1) (j + -1) _ (b, a))).1,
                    castObj A _ ((koszulSign (-1) • (cofib f).d (i + -1) (j + -1) _ (b, a))).2)
                rw [ks_neg, ks_one, neg_one_smul, cofib_d_mk]
                apply Prod.ext
                · change _ = -(B.d (i + -1) (j + -1) _ b + f.f (j + -1) (castObj A _ a))
                  rw [map_cast, map_cast, X322D.cast_cast, neg_add]; exact sub_eq_add_neg _ _
                · change _ = castObj A _ (- -A.d (j + -1) (j + -1 + 1) rfl (castObj A _ a))
                  rw [neg_neg]
                  show A.d i j h (castObj A _ a) = castObj A _ (A.d (j + -1) (j + -1 + 1) rfl (castObj A _ a))
                  rw [d_cast A _ _ (show i + -1 + 1 + 1 = j + -1 + 1 by omega),
                    d_cast A _ _ (show i + -1 + 1 + 1 = j + -1 + 1 by omega), X322D.cast_cast]
                  all_goals rfl }
  left_inv i x := by
    change (x.1, castObj A _ (castObj A _ x.2)) = x
    rw [X322D.cast_cast, cast_rfl]; rfl
  right_inv i y := by
    change (y.1, castObj A _ (castObj A _ y.2)) = y
    rw [X322D.cast_cast, cast_rfl]; rfl

end X328

namespace X328

open X322D

variable {k : Type} [CommRing k]

def ofInv {R : Type} [Ring R] {X Y : CochainComplex R} (φ : ChainMap X Y)
    (g : ∀ i, Y.obj i →ₗ[R] X.obj i) (h1 : ∀ i x, g i (φ.f i x) = x)
    (h2 : ∀ i y, φ.f i (g i y) = y) : ChainIso X Y where
  toFun := φ
  invFun := { f := g
              comm := fun i j h y => by
                have hinj : Function.Injective (φ.f j) := fun a b hab => by
                  rw [← h1 j a, hab, h1 j b]
                apply hinj
                rw [← φ.comm, h2, h2] }
  left_inv := h1
  right_inv := h2

/-- precomposition with a signed linear map -/
def precomp {M N : Type} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (c : ℤ) (g : M →ₗ[k] N) : (N →ₗ[k] k) →ₗ[k] (M →ₗ[k] k) where
  toFun φ := c • φ.comp g
  map_add' φ ψ := LinearMap.ext fun x => by
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.add_apply, smul_add]
  map_smul' r φ := LinearMap.ext fun x => by
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, RingHom.id_apply]
    exact smul_comm c r _

lemma precomp_apply {M N : Type} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (c : ℤ) (g : M →ₗ[k] N) (φ : N →ₗ[k] k) (x : M) : precomp c g φ x = c • φ (g x) := rfl

lemma sign1c (i m : ℤ) : koszulSign (-m) * (-koszulSign (i + -m)) * koszulSign (i * m) =
    koszulSign ((i + 1) * m) * (-koszulSign i) * koszulSign m := by
  rw [show (i + 1) * m = i * m + m by ring]; simp only [ks_add, ks_neg]; ring

def part1c (A : CochainComplex k) (m : ℤ) :
    ChainIso (dualComplex (shiftComplex A m)) (shiftComplex (dualComplex A) (-m)) :=
  ofInv
    { f := fun i => precomp (koszulSign (i * m)) (castObj A (show -(i + -m) = -i + m by omega))
      comm := fun i j h (φ : A.obj (-i + m) →ₗ[k] k) => by
        subst h
        apply LinearMap.ext
        intro x
        change koszulSign (-m) • ((-koszulSign (i + -m)) • (koszulSign (i * m) •
            φ (castObj A _ (A.d (-(i + 1 + -m)) (-(i + -m)) _ x)))) =
          koszulSign ((i + 1) * m) • ((-koszulSign i) •
            φ (koszulSign m • A.d (-(i + 1) + m) (-i + m) _ (castObj A _ x)))
        rw [d_cast A (show -(i + 1 + -m) = -(i + 1) + m by omega)
          (show -(i + -m) = -i + m by omega) (by omega), map_zsmul, smul_smul, smul_smul,
          smul_smul, smul_smul, sign1c] }
    (fun i => precomp (koszulSign (i * m)) (castObj A (show -i + m = -(i + -m) by omega)))
    (fun i (φ : A.obj (-i + m) →ₗ[k] k) => LinearMap.ext fun (x : A.obj (-i + m)) => by
      change koszulSign (i * m) • (koszulSign (i * m) • φ (castObj A _ (castObj A _ x))) = φ x
      rw [X322D.cast_cast, cast_rfl, ks_smul_ks])
    (fun i (φ : A.obj (-(i + -m)) →ₗ[k] k) => LinearMap.ext fun (x : A.obj (-(i + -m))) => by
      change koszulSign (i * m) • (koszulSign (i * m) • φ (castObj A _ (castObj A _ x))) = φ x
      rw [X322D.cast_cast, cast_rfl, ks_smul_ks])

lemma noHtp {X : CochainComplex k} {m : ℤ} (ω : ChainMap X (sphereComplex k m)) (n : ℤ)
    (hn : n + m = 0) (x : X.obj n) (hx : X.d n (n + 1) rfl x = 0)
    (hω : ω.f n x ⟨hn⟩ = 1) [Nontrivial k] :
    IsEmpty (ChainHomotopy ω (zeroChainMap _ _)) := ⟨fun H => by
  have e := H.homotopy n (n - 1) (n + 1) (by omega) rfl x
  rw [hx, map_zero, add_zero] at e
  have e2 := congrFun e ⟨hn⟩
  change ω.f n x ⟨hn⟩ - 0 = 0 at e2
  rw [hω, sub_zero] at e2
  exact one_ne_zero e2⟩

def omega7a (n : ℤ) : ChainMap (cofib (zeroChainMap (zeroComplex k) (sphereComplex k (-n))))
    (sphereComplex k (-n)) where
  f i := LinearMap.fst k _ _
  comm i j h x := by
    rw [cofib_d_eq]
    funext p
    show (0 : k) = 0 + 0
    rw [add_zero]

lemma part7a [Nontrivial k] (n : ℤ) :
    ∃ ω : ChainMap (cofib (zeroChainMap (zeroComplex k) (sphereComplex k (-n))))
        (sphereComplex k (-n)),
      IsEmpty (ChainHomotopy ω (zeroChainMap _ _)) ∧
      IsEmpty (ChainHomotopy (compChainMap ω (cofibInl _)) (zeroChainMap _ _)) := by
  refine ⟨omega7a n, ?_, ?_⟩
  · refine noHtp _ n (by omega) (one (-n) n, 0) ?_ rfl
    rw [cofib_d_mk]
    apply Prod.ext
    · funext p
      show (0 : k) + 0 = 0
      rw [add_zero]
    · exact zc_eq _ _
  · exact noHtp _ n (by omega) (one (-n) n) rfl rfl

lemma part7b (n : ℤ)
    (ξ : ChainMap (sphereComplex k (n - 1)) (dualComplex (sphereComplex k (-n)))) :
    ξ = zeroChainMap _ _ := by
  apply cm_ext
  intro i x
  by_cases hi : i + (n - 1) = 0
  · apply LinearMap.ext
    intro v
    rw [sph_zero (show -i + -n ≠ 0 by omega) v]
    exact (LinearMap.map_zero _).trans (LinearMap.map_zero _).symm
  · rw [sph_zero hi x, map_zero, map_zero]

lemma part7c (n : ℤ)
    (ω : ChainMap (cofib (zeroChainMap (sphereComplex k (-n)) (zeroComplex k)))
        (sphereComplex k (-n))) : ω = zeroChainMap _ _ := by
  apply cm_ext
  intro i x
  by_cases hi : i + -n = 0
  · have hx : x = 0 := Prod.ext (zc_eq _ _) (sph_zero (show i + 1 + -n ≠ 0 by omega) _)
    rw [hx, map_zero, map_zero]
  · exact sph_zero hi _

lemma part7d [Nontrivial k] (n : ℤ) :
    ∃ ω : ChainMap (fib (zeroChainMap (sphereComplex k (-n)) (zeroComplex k)))
        (sphereComplex k (-n)),
      IsEmpty (ChainHomotopy ω (zeroChainMap _ _)) :=
  ⟨fibProj _, noHtp _ n (by omega) (0, one (-n) n) (Prod.ext (zc_eq _ _) rfl) rfl⟩

end X328

namespace X328

open X322D

variable {k : Type} [CommRing k]

lemma nks_smul_eq_zero {M : Type} [AddCommGroup M] (a : ℤ) (v : M) :
    (-koszulSign a) • v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have := congrArg (fun w => (-koszulSign a) • w) h
    simp only [smul_smul, neg_mul_neg, ks_mul_self, one_smul, smul_zero] at this
    exact this
  · intro h; rw [h, smul_zero]

lemma ks_smul_eq_zero {M : Type} [AddCommGroup M] (a : ℤ) (v : M) :
    koszulSign a • v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have := congrArg (fun w => koszulSign a • w) h
    simp only [ks_smul_ks, smul_zero] at this
    exact this
  · intro h; rw [h, smul_zero]

def part2a (n : ℤ) (A : CochainComplex k) :
    ChainMap A (sphereComplex k (-n)) ≃ ChainMap (sphereComplex k n) (dualComplex A) :=
  (homToSph' A (-n) (-(-n + 1)) (-(-n)) (by omega) (by omega)).trans <|
  (Equiv.subtypeEquivRight (fun (g : A.obj (-(-n)) →ₗ[k] k) => by
    change _ ↔ (-koszulSign (-n)) • g.comp (A.d (-(-n + 1)) (-(-n)) _) = 0
    rw [nks_smul_eq_zero, LinearMap.ext_iff]
    exact Iff.rfl)).trans <|
  (homFromSph' (dualComplex A) n (-n) (-n + 1) rfl (by omega)).symm

def shiftHom (X : CochainComplex k) (s m m' : ℤ) (hm : m' = m - s) :
    ChainMap (shiftComplex X s) (sphereComplex k m) ≃ ChainMap X (sphereComplex k m') :=
  (homToSph' (shiftComplex X s) m (-m - 1) (-m) (by omega) (by omega)).trans <|
  (Equiv.subtypeEquivRight (fun (g : X.obj (-m + s) →ₗ[k] k) => by
    change (∀ x, g (koszulSign s • X.d (-m - 1 + s) (-m + s) _ x) = 0) ↔ _
    refine forall_congr' fun x => ?_
    rw [map_zsmul, ks_smul_eq_zero])).trans <|
  (homToSph' X m' (-m - 1 + s) (-m + s) _ (by omega)).symm

end X328

namespace X328

open X322D

variable {k : Type} [CommRing k]

lemma nks_smul_nks {M : Type} [AddCommGroup M] (a : ℤ) (v : M) :
    (-koszulSign a) • (-koszulSign a) • v = v := by
  rw [smul_smul, neg_mul_neg, ks_mul_self, one_smul]

lemma split_pair {M N : Type} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (g : M × N →ₗ[k] k) (u : M) (v : N) : g (u, v) = g (u, 0) + g (0, v) := by
  rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]

def mid2 (n : ℤ) (A B : CochainComplex k) (f : ChainMap A B) :
    {g : B.obj (-(-n)) × A.obj (-(-n) + 1) →ₗ[k] k //
        ∀ x : B.obj (-(-n + 1)) × A.obj (-(-n + 1) + 1),
          g ((cofib f).d (-(-n + 1)) (-(-n)) (by omega) x) = 0} ≃
      Σ y : {y : B.obj (-(-n)) →ₗ[k] k // (dualComplex B).d (-n) (-n + 1) rfl y = 0},
        {z : A.obj (-(-n - 1)) →ₗ[k] k //
          (dualComplex A).d (-n - 1) (-n) (by omega) z = (dualMap f).f (-n) y.1} where
  toFun g := ⟨⟨g.1.comp (LinearMap.inl k _ _), by
      change (-koszulSign (-n)) • LinearMap.comp _ (B.d (-(-n + 1)) (-(-n)) _) = 0
      rw [nks_smul_eq_zero]
      apply LinearMap.ext
      intro b
      have := g.2 (b, 0)
      rw [cofib_d_mk] at this
      simp only [map_zero, add_zero, neg_zero] at this
      exact this⟩,
    ⟨(-koszulSign (-n - 1)) • (g.1.comp
        (LinearMap.inr k _ _)).comp (castObj A (show -(-n - 1) = -(-n) + 1 by omega)), by
      apply LinearMap.ext
      intro y
      change (-koszulSign (-n - 1)) • ((-koszulSign (-n - 1)) •
          g.1
            (0, castObj A _ (A.d (-(-n)) (-(-n - 1)) _ y))) =
        g.1 (f.f (-(-n)) y, 0)
      rw [nks_smul_nks]
      have := g.2 (0, castObj A (show -(-n) = -(-n + 1) + 1 by omega) y)
      rw [cofib_d_mk, X322D.cast_cast, cast_rfl, map_zero, zero_add, split_pair] at this
      rw [← d_cast A (rfl : -(-n) = -(-n)) (show -(-n - 1) = -(-n) + 1 by omega)
        (show -(-n) + 1 = -(-n - 1) by omega) (rfl : -(-n) + 1 = -(-n) + 1), cast_rfl]
      have h2 : ((0 : B.obj (-(-n))), -A.d (-(-n)) (-(-n) + 1) rfl y) =
          -((0 : B.obj (-(-n))), A.d (-(-n)) (-(-n) + 1) rfl y) := by
        rw [Prod.neg_mk, neg_zero]
      rw [h2, map_neg] at this
      exact (eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact this)).symm⟩⟩
  invFun p := ⟨p.1.1.coprod ((-koszulSign (-n - 1)) •
      p.2.1.comp
        (castObj A (show -(-n) + 1 = -(-n - 1) by omega))), by
      rintro ⟨b, a⟩
      have hβ := p.1.2
      change (-koszulSign (-n)) • LinearMap.comp _ (B.d (-(-n + 1)) (-(-n)) _) = 0 at hβ
      rw [nks_smul_eq_zero] at hβ
      have hz := LinearMap.congr_fun p.2.2 (castObj A (show -(-n + 1) + 1 = -(-n) by omega) a)
      change (-koszulSign (-n - 1)) • p.2.1
        (A.d (-(-n)) (-(-n - 1)) _ (castObj A _ a)) =
        p.1.1 (f.f (-(-n)) (castObj A _ a)) at hz
      have hb : p.1.1 (B.d (-(-n + 1)) (-(-n)) (by omega) b) = 0 := LinearMap.congr_fun hβ b
      rw [cofib_d_mk, LinearMap.coprod_apply, map_add, hb, zero_add, ← hz]
      change _ + (-koszulSign (-n - 1)) • p.2.1
        (castObj A _ (-A.d (-(-n)) (-(-n) + 1) rfl (castObj A _ a))) = 0
      rw [map_neg, map_neg, smul_neg, ← d_cast A (rfl : -(-n) = -(-n))
        (show -(-n) + 1 = -(-n - 1) by omega) (rfl : -(-n) + 1 = -(-n) + 1)
        (show -(-n) + 1 = -(-n - 1) by omega), cast_rfl, add_neg_cancel]⟩
  left_inv g := by
    apply Subtype.ext
    apply LinearMap.prod_ext
    · exact LinearMap.coprod_inl _ _
    · rw [LinearMap.coprod_inr]
      apply LinearMap.ext
      intro v
      change (-koszulSign (-n - 1)) • (-koszulSign (-n - 1)) •
        g.1 (0, castObj A _ (castObj A _ v)) = _
      rw [nks_smul_nks, X322D.cast_cast, cast_rfl]
      rfl
  right_inv p := by
    apply Sigma.subtype_ext
    · apply Subtype.ext
      exact LinearMap.coprod_inl _ _
    · apply LinearMap.ext
      intro v
      change (-koszulSign (-n - 1)) • ((p.1.1.coprod ((-koszulSign (-n - 1)) •
        p.2.1.comp (castObj A _))) (0, castObj A _ v)) = p.2.1 v
      rw [LinearMap.coprod_apply, map_zero, zero_add, LinearMap.smul_apply, LinearMap.comp_apply,
        nks_smul_nks, X322D.cast_cast, cast_rfl]

def L2 (m n : ℤ) (hm : m + n = 0) (A B : CochainComplex k) (f : ChainMap A B) :
    ChainMap (cofib f) (sphereComplex k m) ≃
      Σ ξ : ChainMap (sphereComplex k n) (dualComplex B),
        ChainHomotopy (compChainMap (dualMap f) ξ)
          (zeroChainMap (sphereComplex k n) (dualComplex A)) :=
  (homToSph' (cofib f) m (-(-n + 1)) (-(-n)) (by omega) (by omega)).trans <|
  (mid2 n A B f).trans <|
  (Equiv.sigmaCongr (homFromSph' (dualComplex B) n (-n) (-n + 1) rfl (by omega))
    (fun ξ => (htpFromSph' (dualComplex A) n (-n) (-n - 1) (by omega) (by omega)
      (compChainMap (dualMap f) ξ)).trans (Equiv.subtypeEquivRight (fun z => by
        rw [homFromSph'_val]; rfl)))).symm

end X328

namespace X328

open X322D

variable {k : Type} [CommRing k]

lemma dual_cast (X : CochainComplex k) {i j : ℤ} (h : i = j) (χ : X.obj (-i) →ₗ[k] k)
    (x : X.obj (-j)) :
    DFunLike.coe (F := X.obj (-j) →ₗ[k] k) (castObj (dualComplex X) h χ) x =
      χ (castObj X (by omega) x) := by
  subst h; rfl

lemma ks_pred (a : ℤ) : koszulSign (a - 1) = - koszulSign a := by
  unfold koszulSign; split_ifs <;> omega

def precomp0 {M N : Type} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (g : M →ₗ[k] N) : (N →ₗ[k] k) →ₗ[k] (M →ₗ[k] k) where
  toFun φ := φ.comp g
  map_add' φ ψ := rfl
  map_smul' r φ := rfl

lemma neg_pair {M N : Type} [AddCommGroup M] [AddCommGroup N] (v : N) :
    ((0 : M), -v) = -((0 : M), v) := by
  rw [Prod.neg_mk, neg_zero]

def e1aF {A B : CochainComplex k} (f : ChainMap A B) (i : ℤ) :
    (B.obj (-i) × A.obj (-i + 1) →ₗ[k] k) →ₗ[k]
      ((A.obj (-(i - 1)) →ₗ[k] k) × (B.obj (-i) →ₗ[k] k)) :=
  LinearMap.prod (precomp (-koszulSign i)
      ((LinearMap.inr k (B.obj (-i)) (A.obj (-i + 1))).comp
        (castObj A (show -(i - 1) = -i + 1 by omega))))
    (precomp0 (LinearMap.inl k (B.obj (-i)) (A.obj (-i + 1))))

def e1aG {A B : CochainComplex k} (i : ℤ) :
    ((A.obj (-(i - 1)) →ₗ[k] k) × (B.obj (-i) →ₗ[k] k)) →ₗ[k]
      (B.obj (-i) × A.obj (-i + 1) →ₗ[k] k) where
  toFun p := p.2.coprod (precomp (-koszulSign i) (castObj A (show -i + 1 = -(i - 1) by omega)) p.1)
  map_add' p q := by
    apply LinearMap.prod_ext <;> apply LinearMap.ext <;> intro x <;>
      simp only [Prod.snd_add, Prod.fst_add, map_add, LinearMap.comp_apply, LinearMap.coprod_inl,
        LinearMap.coprod_inr, LinearMap.add_apply, LinearMap.coprod_apply, LinearMap.inl_apply,
        LinearMap.inr_apply] <;> simp
  map_smul' c p := by
    apply LinearMap.prod_ext <;> apply LinearMap.ext <;> intro x <;>
      simp only [Prod.smul_snd, Prod.smul_fst, map_smul, LinearMap.comp_apply,
        LinearMap.smul_apply, LinearMap.coprod_apply, LinearMap.inl_apply,
        LinearMap.inr_apply, RingHom.id_apply] <;> simp

def part1aMap {A B : CochainComplex k} (f : ChainMap A B) :
    ChainMap (dualComplex (cofib f)) (fib (dualMap f)) where
  f i := e1aF f i
  comm i j h (φ : B.obj (-i) × A.obj (-i + 1) →ₗ[k] k) := by
    subst h
    apply Prod.ext
    · apply LinearMap.ext
      intro (x : A.obj (-(i + 1 - 1)))
      change -((-koszulSign (i - 1)) • ((-koszulSign i) •
          φ (0, castObj A _ (A.d (-(i + 1 - 1)) (-(i - 1)) _ x)))) -
          DFunLike.coe (F := A.obj (-(i + 1 - 1)) →ₗ[k] k)
            (castObj (dualComplex A) (show i = i + 1 - 1 by omega)
              ((φ.comp (LinearMap.inl k _ _)).comp (f.f (-i)))) x =
        (-koszulSign (i + 1)) • ((-koszulSign i) •
          φ ((cofib f).d (-(i + 1)) (-i) (by omega) (0, castObj A _ x)))
      rw [dual_cast, cofib_d_mk, X322D.cast_cast, map_zero, zero_add,
        d_cast A (show -(i + 1 - 1) = -i by omega) (show -(i - 1) = -i + 1 by omega) (by omega),
        split_pair φ (f.f (-i) _), neg_pair, map_neg, ks_pred, ks_succ]
      change -((- -koszulSign i) • ((-koszulSign i) • φ (0, castObj A _ _))) -
        φ (f.f (-i) (castObj A _ x), 0) = _
      have hs := ks_mul_self i
      generalize koszulSign i = s at *
      have hs' : ((s : k)) * s = 1 := by rw [← Int.cast_mul, hs, Int.cast_one]
      simp only [zsmul_eq_mul]
      push_cast
      linear_combination (φ (f.f (-i) (castObj A (show -(i + 1 - 1) = -i by omega) x), 0)) * hs'
    · apply LinearMap.ext
      intro (b : B.obj (-(i + 1)))
      change (-koszulSign i) • φ (B.d (-(i + 1)) (-i) _ b, 0) =
        ((-koszulSign i) • φ ((cofib f).d (-(i + 1)) (-i) (by omega) (b, 0)))
      rw [cofib_d_mk]
      simp only [map_zero, neg_zero, add_zero]

lemma part1a (A B : CochainComplex k) (f : ChainMap A B) :
    ∃ e : ChainIso (dualComplex (cofib f)) (fib (dualMap f)),
      ∀ i φ, (fibProj (dualMap f)).f i (e.toFun.f i φ) = (dualMap (cofibInl f)).f i φ := by
  refine ⟨ofInv (part1aMap f) (fun i => e1aG (A := A) (B := B) i) ?_ ?_, ?_⟩
  · intro i (φ : B.obj (-i) × A.obj (-i + 1) →ₗ[k] k)
    apply LinearMap.prod_ext
    · apply LinearMap.ext; intro b
      change ((φ.comp (LinearMap.inl k _ _)).coprod (precomp (-koszulSign i) (castObj A _)
        (precomp (-koszulSign i) ((LinearMap.inr k _ _).comp (castObj A _)) φ))) (b, 0) = φ (b, 0)
      rw [LinearMap.coprod_apply, map_zero, add_zero]; rfl
    · apply LinearMap.ext; intro a
      change ((φ.comp (LinearMap.inl k _ _)).coprod (precomp (-koszulSign i) (castObj A _)
        (precomp (-koszulSign i) ((LinearMap.inr k _ _).comp (castObj A _)) φ))) (0, a) = φ (0, a)
      rw [LinearMap.coprod_apply]
      show φ 0 + (-koszulSign i) • ((-koszulSign i) • φ (0, castObj A _ (castObj A _ a))) = φ (0, a)
      rw [map_zero, zero_add, nks_smul_nks, X322D.cast_cast, cast_rfl]
  · intro i (p : (A.obj (-(i - 1)) →ₗ[k] k) × (B.obj (-i) →ₗ[k] k))
    apply Prod.ext
    · apply LinearMap.ext; intro a
      change (-koszulSign i) • (p.2.coprod (precomp (-koszulSign i) (castObj A _) p.1))
        (0, castObj A _ a) = p.1 a
      rw [LinearMap.coprod_apply, map_zero, zero_add, precomp_apply, nks_smul_nks,
        X322D.cast_cast, cast_rfl]
    · apply LinearMap.ext; intro b
      change (p.2.coprod (precomp (-koszulSign i) (castObj A _) p.1)) (b, 0) = p.2 b
      rw [LinearMap.coprod_apply, map_zero, add_zero]
  · intro i φ
    rfl

end X328

namespace X328

open X322D

section P6

variable {k R : Type} [CommRing k] [Ring R] [Algebra k R]

lemma hc_q {M N : CochainComplex R} {i : ℤ}
    (φ : ∀ (p q : ℤ), PLift (p + i = q) → M.obj p →ₗ[R] N.obj q) (p q q' j : ℤ) (e : q = q')
    (h1 : q + 1 = j) (h2 : q' + 1 = j) (hq : PLift (p + i = q)) (hq' : PLift (p + i = q'))
    (x : M.obj p) : N.d q j h1 (φ p q hq x) = N.d q' j h2 (φ p q' hq' x) := by
  subst e; cases hq; cases hq'; rfl

lemma hc_p {M N : CochainComplex R} {i : ℤ}
    (φ : ∀ (p q : ℤ), PLift (p + i = q) → M.obj p →ₗ[R] N.obj q) (a p p' j : ℤ) (e : p = p')
    (h1 : a + 1 = p) (h2 : a + 1 = p') (hp : PLift (p + i = j)) (hp' : PLift (p' + i = j))
    (x : M.obj a) : φ p j hp (M.d a p h1 x) = φ p' j hp' (M.d a p' h2 x) := by
  subst e; cases hp; cases hp'; rfl

lemma hc_cast {M N : CochainComplex R} {i : ℤ}
    (φ : ∀ (p q : ℤ), PLift (p + i = q) → M.obj p →ₗ[R] N.obj q) (p p' q : ℤ) (e : p = p')
    (h : PLift (p + i = q)) (h' : PLift (p' + i = q)) (x : M.obj p) :
    φ p' q h' (castObj M e x) = φ p q h x := by
  subst e; cases h; cases h'; rfl

def mk6 (M N : CochainComplex R) (m : ℤ)
    (ψ : ∀ (p q : ℤ), PLift (p + -m = q) → M.obj p →ₗ[R] N.obj q)
    (hψ : ∀ (p q : ℤ) (h : PLift (p + (-m + 1) = q)) (x : M.obj p),
      N.d (p + -m) q (by have := h.down; omega) (ψ p (p + -m) ⟨rfl⟩ x) -
        koszulSign (-m) • ψ (p + 1) q ⟨by have := h.down; omega⟩ (M.d p (p + 1) rfl x) = 0) :
    ChainMap (shiftComplex M m) N where
  f i := ψ (i + m) i ⟨by omega⟩
  comm i j h (x : M.obj (i + m)) := by
    have e := hψ (i + m) j ⟨by omega⟩ x
    change N.d i j h (ψ (i + m) i _ x) = ψ (j + m) j _ (koszulSign m • M.d (i + m) (j + m) _ x)
    rw [hc_q ψ (i + m) (i + m + -m) i j (by omega) _ h, hc_p ψ (i + m) (i + m + 1) (j + m) j
      (by omega) rfl (by omega), ks_neg, sub_eq_zero] at e
    rw [e]
    exact (map_zsmul (ψ (j + m) j _) _ _).symm

def adj6 (M N : CochainComplex R) (m : ℤ) :
    {φ : (homComplex k M N).obj (-m) // (homComplex k M N).d (-m) (-m + 1) rfl φ = 0} ≃
      ChainMap (shiftComplex M m) N where
  toFun φ := mk6 M N m φ.1 (fun p q h x =>
    LinearMap.congr_fun (congrFun (congrFun (congrFun φ.2 p) q) h) x)
  invFun F := ⟨fun p q h => (F.f q).comp (castObj M (show p = q + m by have := h.down; omega)),
    by
      funext p q hpq
      apply LinearMap.ext
      intro x
      change N.d (p + -m) q _ (F.f (p + -m) (castObj M _ x)) -
        koszulSign (-m) • F.f q (castObj M _ (M.d p (p + 1) rfl x)) = 0
      have hc := F.comm (p + -m) q (by have := hpq.down; omega) (castObj M (show p = p + -m + m by omega) x)
      change N.d (p + -m) q _ (F.f (p + -m) (castObj M _ x)) =
        F.f q (koszulSign m • M.d (p + -m + m) (q + m) _ (castObj M _ x)) at hc
      rw [hc, ks_neg, d_cast M _ (show p + 1 = q + m by have := hpq.down; omega) rfl]
      exact sub_eq_zero.mpr (map_zsmul (F.f q) _ _)⟩
  left_inv φ := by
    apply Subtype.ext
    funext p q h
    apply LinearMap.ext
    intro x
    have key : ∀ ψ : (∀ (p q : ℤ), PLift (p + -m = q) → M.obj p →ₗ[R] N.obj q),
        ((ψ (q + m) q ⟨by omega⟩).comp (castObj M (show p = q + m by have := h.down; omega))) x =
          ψ p q h x := fun ψ => hc_cast ψ p (q + m) q _ _ _ x
    exact key φ.1
  right_inv F := cm_ext _ _ fun i (x : M.obj (i + m)) => by
    change F.f i (castObj M (rfl : i + m = i + m) x) = F.f i x
    rfl

def part6 (M N : CochainComplex R) (m : ℤ) :
    ChainMap (sphereComplex k m) (homComplex k M N) ≃ ChainMap (shiftComplex M m) N :=
  (homFromSph' (homComplex k M N) m (-m) (-m + 1) rfl (by omega)).trans (adj6 M N m)

end P6

end X328

theorem OMA.solution : type_of% @OMA.S_mo_511026.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k _ A B f
    exact ⟨X328.part1a A B f, ⟨X328.part1b f⟩, fun m => ⟨X328.part1c A m⟩⟩
  · intro k _ n A B f
    exact ⟨⟨X328.part2a n A⟩, ⟨X328.L2 (-n) n (by omega) A B f⟩⟩
  · intro k _ n A B f
    exact ⟨⟨(X328.isoToEquivPre (X328.part1b f)).trans
        ((X328.shiftHom (cofib f) (-1) (-n) (1 - n) (by omega)).trans
          (X328.L2 (1 - n) (n - 1) (by omega) A B f))⟩,
      ⟨X328.L2 (1 - n) (n - 1) (by omega) A B f⟩⟩
  · intro k _ n A f₀
    exact ⟨⟨X328.part4a A f₀⟩, ⟨X328.part4b n A f₀⟩, ⟨X328.part4c A f₀⟩,
      ⟨X328.isoToEquivPre (X328.part4c A f₀)⟩⟩
  · intro k _ n A B f g₀
    exact ⟨⟨X328.part5a n A B f⟩, ⟨X328.part5b B g₀⟩⟩
  · intro k R _ _ _ M N m
    exact ⟨X328.part6 M N m⟩
  · intro k _ _ n
    exact ⟨X328.part7a n, X328.part7b n, X328.part7c n, X328.part7d n⟩
