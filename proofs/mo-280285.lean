import OMAStatements.S_mo_280285
import Mathlib.Tactic.Abel

open OMA.S_mo_280285

namespace DGProof

variable {B C : Type} [AddCommGroup B] [AddCommGroup C] {g : B → C}

lemma az (h : ∀ x y, g (x + y) = g x + g y) : g 0 = 0 :=
  map_zero (AddMonoidHom.mk' g h)

lemma an (h : ∀ x y, g (x + y) = g x + g y) (x : B) : g (-x) = -g x :=
  map_neg (AddMonoidHom.mk' g h) x

lemma asub (h : ∀ x y, g (x + y) = g x + g y) (x y : B) :
    g (x - y) = g x - g y :=
  map_sub (AddMonoidHom.mk' g h) x y

variable {A : Type} [Ring A] {D : DGAlg A} {M N E : DGMod D}

lemma ac (e : IsAcyclic E) : IsAcyclic (shiftDG E) := by
  intro x hx
  change -E.d x = 0 at hx
  obtain ⟨y, hy⟩ := e x (neg_eq_zero.mp hx)
  refine ⟨-y, ?_⟩
  change -E.d (-y) = x
  erw [an E.d_add, neg_neg, hy]

lemma ps (p : IsKProjective D M) : IsKProjective D (shiftDG M) := by
  intro E e f
  let F : DGMor D M (shiftDG E) :=
    ⟨f.toFun, f.map_add, by
      intro a x
      have t := f.map_smul (D.ε a) x
      change f.toFun (M.smul (D.ε (D.ε a)) x) = _ at t
      erw [D.ε_invol] at t
      exact t, by
      intro x
      have t := f.map_d x
      change f.toFun (-M.d x) = E.d _ at t
      erw [an f.map_add] at t
      exact neg_eq_iff_eq_neg.mp t⟩
  obtain ⟨h, H⟩ := p _ (ac e) F
  refine ⟨⟨fun x => -h.toFun x, ?_, ?_⟩, ?_⟩
  · intro x y
    erw [h.map_add, neg_add]
    rfl
  · intro a x
    change -h.toFun (M.smul (D.ε a) x) = E.smul (D.ε a) (-h.toFun x)
    erw [h.map_smul, D.ε_invol, an (E.smul_add _)]
    rfl
  · intro x
    change f.toFun x = E.d (-h.toFun x) + -id (α := E.carrier) (h.toFun (-M.d x))
    erw [an E.d_add, an h.map_add, neg_neg]
    exact H x

lemma ins (i : IsKInjective D M) : IsKInjective D (shiftDG M) := by
  intro E e f
  let F : DGMor D (shiftDG E) M :=
    ⟨f.toFun, f.map_add, by
      intro a x
      have t := f.map_smul (D.ε a) x
      change _ = M.smul (D.ε (D.ε a)) _ at t
      erw [D.ε_invol] at t
      exact t, by
      intro x
      change f.toFun (-E.d x) = M.d _
      erw [an f.map_add, f.map_d]
      exact neg_neg (M.d (f.toFun x))⟩
  obtain ⟨h, H⟩ := i _ (ac e) F
  refine ⟨⟨fun x => -h.toFun x, ?_, ?_⟩, ?_⟩
  · intro x y
    erw [h.map_add, neg_add]
    rfl
  · intro a x
    have t := h.map_smul (D.ε a) x
    change h.toFun (E.smul (D.ε (D.ε a)) x) = _ at t
    erw [D.ε_invol] at t
    change -h.toFun (E.smul a x) = M.smul (D.ε (D.ε a)) (-h.toFun x)
    erw [D.ε_invol, t, an (M.smul_add _)]
  · intro x
    have t := H x
    change f.toFun x = M.d (h.toFun x) + h.toFun (-E.d x) at t
    change f.toFun x = -M.d (-h.toFun x) + -h.toFun (E.d x)
    erw [an h.map_add] at t
    erw [an M.d_add, neg_neg, t]

def inc (q : DGMor D M N) : DGMor D N (coneDG q) :=
  ⟨fun y => (0, y), fun _ _ => Prod.ext (zero_add _).symm rfl,
    fun a _ => Prod.ext (az (M.smul_add (D.ε a))).symm rfl, by
      intro y
      change ((0 : M.carrier), N.d y) = (-M.d 0, q.toFun 0 + N.d y)
      erw [az M.d_add, neg_zero, az q.map_add, zero_add]⟩

def proj (q : DGMor D M N) : DGMor D (coneDG q) (shiftDG M) :=
  ⟨fun z => z.1, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

lemma pc (q : DGMor D M N) (p : IsKProjective D M) (r : IsKProjective D N) :
    IsKProjective D (coneDG q) := by
  intro E e f
  obtain ⟨h, H⟩ := r E e (compDGMor f (inc q))
  change ∀ y, f.toFun (0, y) = E.d (h.toFun y) + h.toFun (N.d y) at H
  have split (x : M.carrier) (y : N.carrier) :
      f.toFun (x, y) = f.toFun (x, 0) + f.toFun (0, y) := by
    erw [← f.map_add]
    change f.toFun (x, y) = f.toFun (x + 0, 0 + y)
    rw [add_zero, zero_add]
  let F : DGMor D (shiftDG M) E :=
    ⟨fun x => f.toFun (x, 0) - h.toFun (q.toFun x), by
      intro x y
      have t := f.map_add (x, 0) (y, 0)
      change f.toFun (x + y, (0 : N.carrier) + 0) = _ at t
      erw [add_zero] at t
      erw [t, q.map_add, h.map_add]
      abel, by
      intro a x
      have t := f.map_smul a (x, 0)
      change f.toFun (M.smul (D.ε a) x, N.smul a 0) = _ at t
      rw [az (N.smul_add a)] at t
      change f.toFun (M.smul (D.ε a) x, 0) - h.toFun (q.toFun (M.smul (D.ε a) x)) = _
      erw [t, q.map_smul, h.map_smul, D.ε_invol, asub (E.smul_add a)], by
      intro x
      have t := f.map_d (x, 0)
      change f.toFun (-M.d x, q.toFun x + N.d 0) = _ at t
      erw [az N.d_add, add_zero, split, H] at t
      change f.toFun (-M.d x, 0) - h.toFun (q.toFun (-M.d x)) = _
      erw [asub E.d_add, ← t, an q.map_add, an h.map_add, q.map_d]
      abel⟩
  obtain ⟨k, K⟩ := ps p E e F
  refine ⟨⟨fun z => k.toFun z.1 + h.toFun z.2, ?_, ?_⟩, ?_⟩
  · intro x y
    exact (congrArg₂ (· + ·) (k.map_add x.1 y.1) (h.map_add x.2 y.2)).trans
      (add_add_add_comm _ _ _ _)
  · intro a z
    exact (congrArg₂ (· + ·) (k.map_smul a z.1) (h.map_smul a z.2)).trans
      (E.smul_add _ _ _).symm
  · rintro ⟨x, y⟩
    have t := K x
    change f.toFun (x, 0) - h.toFun (q.toFun x) = E.d (k.toFun x) + k.toFun (-M.d x) at t
    change f.toFun (x, y) = E.d (k.toFun x + h.toFun y) +
      (k.toFun (-M.d x) + h.toFun (q.toFun x + N.d y))
    rw [split, H, sub_eq_iff_eq_add.mp t, E.d_add, h.map_add]
    abel

lemma ic (q : DGMor D M N) (i : IsKInjective D M) (j : IsKInjective D N) :
    IsKInjective D (coneDG q) := by
  intro E e f
  obtain ⟨h, H⟩ := ins i E e (compDGMor (proj q) f)
  let b : E.carrier → M.carrier := h.toFun
  have ba : ∀ x y, b (x + y) = b x + b y := h.map_add
  have bs (a : A) (x : E.carrier) : b (E.smul a x) = M.smul a (b x) := by
    have t := h.map_smul a x
    change b (E.smul a x) = M.smul (D.ε (D.ε a)) (b x) at t
    rw [D.ε_invol] at t
    exact t
  change ∀ x, (f.toFun x).1 = -M.d (b x) + b (E.d x) at H
  let F : DGMor D E N :=
    ⟨fun x => (f.toFun x).2 - q.toFun (b x), by
      intro x y
      rw [f.map_add, ba, q.map_add]
      exact add_sub_add_comm _ _ _ _, by
      intro a x
      rw [f.map_smul, bs, q.map_smul, asub (N.smul_add _)]
      rfl, by
      intro x
      rw [f.map_d, asub N.d_add, ← q.map_d]
      change q.toFun (f.toFun x).1 + N.d (f.toFun x).2 - _ = _
      rw [H, q.map_add, an q.map_add]
      abel⟩
  obtain ⟨k, K⟩ := j E e F
  refine ⟨⟨fun x => (b x, k.toFun x), fun x y => Prod.ext (ba x y) (k.map_add x y),
    ?_⟩, ?_⟩
  · intro a x
    exact Prod.ext (h.map_smul a x) (k.map_smul a x)
  · intro x
    refine Prod.ext (H x) ?_
    change (f.toFun x).2 = q.toFun (b x) + N.d (k.toFun x) + k.toFun (E.d x)
    have t := K x
    change (f.toFun x).2 - q.toFun (b x) = _ at t
    rw [sub_eq_iff_eq_add.mp t]
    abel

lemma liftMap (q : DGMor D M N) (u : DGMor D E N)
    (p : IsKProjective D E) (e : IsQuasiIso q) :
    ∃ v : DGMor D E M, Homotopic u (compDGMor q v) := by
  obtain ⟨h, H⟩ := p _ e (compDGMor (inc q) u)
  let v : DGMor D E M :=
    ⟨fun x => (h.toFun x).1, fun x y => congrArg Prod.fst (h.map_add x y), by
      intro a x
      rw [h.map_smul]
      change M.smul (D.ε (D.ε a)) _ = _
      rw [D.ε_invol], by
      intro x
      have t := congrArg Prod.fst (H x)
      change (0 : M.carrier) = -M.d (h.toFun x).1 + (h.toFun (E.d x)).1 at t
      exact (neg_add_eq_zero.mp t.symm).symm⟩
  refine ⟨v, ⟨fun x => (h.toFun x).2, fun x y => congrArg Prod.snd (h.map_add x y),
    fun a x => congrArg Prod.snd (h.map_smul a x)⟩, ?_⟩
  intro x
  have t := congrArg Prod.snd (H x)
  change u.toFun x = q.toFun (h.toFun x).1 + N.d (h.toFun x).2 + (h.toFun (E.d x)).2 at t
  change u.toFun x - q.toFun (h.toFun x).1 = N.d (h.toFun x).2 + (h.toFun (E.d x)).2
  rw [t]
  abel

lemma extendMap (q : DGMor D M N) (u : DGMor D M E)
    (i : IsKInjective D E) (e : IsQuasiIso q) :
    ∃ v : DGMor D N E, Homotopic u (compDGMor v q) := by
  let F : DGMor D (coneDG q) (shiftDG E) :=
    ⟨fun z => u.toFun z.1, fun x y => u.map_add x.1 y.1,
      fun a z => u.map_smul (D.ε a) z.1, by
        intro z
        change u.toFun (-M.d z.1) = -E.d (u.toFun z.1)
        rw [an u.map_add, u.map_d]⟩
  obtain ⟨h, H⟩ := ins i _ e F
  let b : M.carrier × N.carrier → E.carrier := h.toFun
  have ba : ∀ x y, b (x + y) = b x + b y := h.map_add
  have bs (a : A) (x : M.carrier) (y : N.carrier) :
      b (M.smul (D.ε a) x, N.smul a y) = E.smul a (b (x, y)) := by
    have t := h.map_smul a (x, y)
    change b (M.smul (D.ε a) x, N.smul a y) = E.smul (D.ε (D.ε a)) (b (x, y)) at t
    rw [D.ε_invol] at t
    exact t
  change ∀ z : M.carrier × N.carrier,
    u.toFun z.1 = -E.d (b z) + b (-M.d z.1, q.toFun z.1 + N.d z.2) at H
  let v : DGMor D N E :=
    ⟨fun y => b (0, y), by
      intro x y
      rw [← ba, Prod.mk_add_mk, zero_add], by
      intro a y
      rw [← bs, az (M.smul_add _)], by
      intro y
      have t := H (0, y)
      dsimp only at t
      rw [az u.map_add, az M.d_add, neg_zero, az q.map_add, zero_add] at t
      exact (neg_add_eq_zero.mp t.symm).symm⟩
  have add (x y : M.carrier) : b (x + y, 0) = b (x, 0) + b (y, 0) := by
    rw [← ba, Prod.mk_add_mk, zero_add]
  refine ⟨v, ⟨fun x => -b (x, 0), ?_, ?_⟩, ?_⟩
  · intro x y
    rw [add, neg_add]
  · intro a x
    rw [an (E.smul_add _), ← bs, D.ε_invol, az (N.smul_add _)]
  · intro x
    have t := H (x, 0)
    dsimp only at t
    have s := ba (-M.d x, 0) (0, q.toFun x)
    rw [Prod.mk_add_mk, add_zero, zero_add, an (g := fun w => b (w, 0)) add] at s
    rw [az N.d_add, add_zero, s] at t
    change u.toFun x - b (0, q.toFun x) = E.d (-b (x, 0)) + -b (M.d x, 0)
    rw [t, an E.d_add]
    abel

lemma collapse {n : Nat} (h : HasKProjConeLen D M n) : IsKProjective D M := by
  induction h with
  | base p => exact p
  | cone q _ _ p r => exact pc q p r

variable (R : Type) [CommRing R]

lemma free : IsKProjective (ringDGA R) (freeDG R) := by
  intro E e f
  have t := f.map_d (1 : R)
  change f.toFun (0 : R) = E.d (f.toFun (1 : R)) at t
  erw [az f.map_add] at t
  obtain ⟨y, hy⟩ := e _ t.symm
  have z : E.smul (0 : R) y = 0 := az (g := fun a => E.smul a y) (fun a b => E.add_smul a b y)
  refine ⟨⟨fun x => E.smul x y, fun x w => E.add_smul x w y,
    fun a x => E.mul_smul a x y⟩, ?_⟩
  intro x
  change f.toFun x = E.d (E.smul x y) + E.smul (0 : R) y
  erw [E.d_smul, hy, z, add_zero]
  change f.toFun x = 0 + E.smul x (f.toFun (1 : R))
  erw [zero_add, ← f.map_smul]
  change f.toFun x = f.toFun (id (α := R) x * 1)
  erw [mul_one]
  rfl

lemma lengthProof (fs : List R) :
    HasKProjConeLen (ringDGA R) (koszulDG R fs) fs.length := by
  induction fs with
  | nil => exact .base (free R)
  | cons f fs ih => exact .cone (smulEndo f (koszulDG R fs)) ih ih

lemma regular (f : R) (hf : ∀ x : R, f * x = 0 → x = 0)
    (z : (koszulDG R [f]).carrier) (hz : (koszulDG R [f]).d z = 0) : z.1 = 0 := by
  apply hf
  have t := congrArg Prod.snd hz
  change f * id (α := R) z.1 + (0 : R) = 0 at t
  rw [add_zero] at t
  exact t

end DGProof

open DGProof

theorem OMA.solution : type_of% @OMA.S_mo_280285.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A _ D P Q q p r
    exact ⟨ps p, pc q p r⟩
  · intro A _ D I J q i j
    exact ⟨ins i, ic q i j⟩
  · intro A _ D P X Y q u
    exact liftMap q u
  · intro A _ D I X Y q u
    exact extendMap q u
  · intro A _ D M n h
    exact collapse h
  · intro R _ fs
    exact ⟨lengthProof R fs, collapse (lengthProof R fs)⟩
  · intro R _ f
    exact regular R f
