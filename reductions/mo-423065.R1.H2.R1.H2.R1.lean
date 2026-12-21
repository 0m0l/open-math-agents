import OMAReductions.R_mo_423065_R1_H2_R1

-- Reduction mo-423065.R1.H2.R1.H2.R1
-- Credit: @NotAnonymous33

namespace OMA.R_mo_423065_R1_H2_R1_H2_R1

/-!
# A finite common overgroup with conjugacy of all embeddings

For each positive degree m a single finite group E works simultaneously for
every finite A of order dividing m with no nontrivial abelian normal subgroup.
This includes the proposed test pair of MathOverflow 423065, A₅ and A₅ × A₅.

Start with S = Sym(X), where X has m points. For each nonidentity t fixing
a point, let n = ord(t) and label each right t-cycle in S by d in Z/n so
d(xt) = d(x) + 1. Lift each s in S by a family of functions c_t on S with
values in Z/n², constant on those right cycles and reducing to d(sx) - d(x).
The multiplication is c(gh,x) = c(g,p(h)x) + c(h,x), where p projects to S.

The kernel is abelian, so any copy of A projects injectively. A lift g of t
cannot have g^n = 1, as its translation at the identity is 1 modulo n and
accumulates n times without changing along the cycle. Thus every projected
copy of A acts freely. Free actions of A on X exist and are conjugate.
For any such action choose left orbit coordinates e(x) in A on S by inspecting
the image under x of a point fixed by t. They are right t-invariant. With
b(x) = e(x)⁻¹ x, lift d(x) - d(b(x)) to a right-invariant potential modulo n².
Taking differences gives a homomorphic lift. The same coordinates integrate
the difference of two lifts, giving conjugacy by an element of the kernel.

This constructs a finite group without assuming anything about the unknown
cases where a nontrivial abelian normal subgroup can disappear in projection.
-/

/-- In a finite group, the right cycles of multiplication by t admit compatible labels. -/
lemma label {S : Type} [Group S] [Finite S] (t : S) :
    ∃ d : S → ZMod (orderOf t), ∀ x, d (x * t) = d x + 1 := by
  classical
  let Q := S ⧸ Subgroup.zpowers t
  let q : S → Q := QuotientGroup.mk
  have hs (x : S) : ∃ k : ℤ, (q x).out * t ^ k = x := by
    have he : q (q x).out = q x := Quotient.out_eq _
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (QuotientGroup.eq.mp he)
    exact ⟨k, by rw [hk, mul_inv_cancel_left]⟩
  choose k hk using hs
  refine ⟨fun x => (k x : ZMod (orderOf t)), fun x => ?_⟩
  have hq : q (x * t) = q x := by
    symm
    apply QuotientGroup.eq.mpr
    rw [inv_mul_cancel_left]
    exact Subgroup.mem_zpowers _
  have e : t ^ k (x * t) = t ^ (k x + 1) := by
    apply mul_left_cancel (a := (q x).out)
    rw [← hq, hk, hq, zpow_add_one, ← mul_assoc, hk]
  rw [← Int.cast_one, ← Int.cast_add, ZMod.intCast_eq_intCast_iff]
  exact zpow_eq_zpow_iff_modEq.mp e

lemma no_lift {n : ℕ} (hn : 1 < n) (r : ZMod (n ^ 2) →+* ZMod n)
    (b : ZMod (n ^ 2)) (hr : r b = 1) (hb : n • b = 0) : False := by
  have : NeZero n := ⟨by omega⟩
  have hd : n * n ∣ n * b.val := by
    rw [← sq, ← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val,
      ← nsmul_eq_mul]
    exact hb
  have hz : (b.val : ZMod n) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mul_dvd_mul_left (by omega) hd)
  have h1 : (b.val : ZMod n) = 1 := by
    rw [← map_natCast r, ZMod.natCast_zmod_val, hr]
  rw [h1, ← Nat.cast_one, ZMod.natCast_eq_zero_iff, Nat.dvd_one] at hz
  omega

/-- All functions can be used as translations in the ambient finite wreath product. -/
lemma ambient (S I : Type) [Group S] [Finite S] [Finite I]
    (M : I → Type) [∀ i, AddCommGroup (M i)] [∀ i, Finite (M i)] :
    ∃ (W : Type) (_ : Group W) (_ : Finite W) (p : W →* S)
      (c : W → ∀ i, S → M i),
      (∀ g h i x, c (g*h) i x = c g i (p h * x) + c h i x) ∧
      (∀ g h, p g = p h → (∀ i x, c g i x = c h i x) → g = h) ∧
      (∀ s f, ∃ g, p g = s ∧ c g = f) := by
  let W := S × (∀ i, S → M i)
  let : Group W := {
    mul := fun g h => (g.1 * h.1, fun i x => g.2 i (h.1 * x) + h.2 i x)
    one := (1, fun _ _ => 0)
    inv := fun g => (g.1⁻¹, fun i x => -g.2 i (g.1⁻¹ * x))
    mul_assoc := by
      intro a b c
      apply Prod.ext (mul_assoc a.1 b.1 c.1)
      funext i x
      change a.2 i (b.1 * (c.1 * x)) + b.2 i (c.1 * x) + c.2 i x =
        a.2 i (b.1 * c.1 * x) + (b.2 i (c.1 * x) + c.2 i x)
      rw [mul_assoc, add_assoc]
    one_mul := by
      intro a
      apply Prod.ext (one_mul a.1)
      exact funext fun i => funext fun x => zero_add (a.2 i x)
    mul_one := by
      intro a
      apply Prod.ext (mul_one a.1)
      funext i x
      change a.2 i (1 * x) + 0 = a.2 i x
      rw [one_mul, add_zero]
    inv_mul_cancel := by
      intro a
      apply Prod.ext (inv_mul_cancel a.1)
      funext i x
      change -a.2 i (a.1⁻¹ * (a.1 * x)) + a.2 i x = 0
      rw [inv_mul_cancel_left, neg_add_cancel]
  }
  let p : W →* S := { toFun := Prod.fst, map_one' := rfl, map_mul' := by intros; rfl }
  exact ⟨W, inferInstance, inferInstanceAs (Finite (S × (∀ i, S → M i))),
    p, Prod.snd, fun _ _ _ _ => rfl, fun _ _ h e => Prod.ext h (funext fun i => funext (e i)),
    fun s f => ⟨(s, f), rfl, rfl⟩⟩


section Cover
variable {S I : Type} [Group S] (t : I → S) (n : I → ℕ)
  (r : ∀ i, ZMod (n i ^ 2) →+* ZMod (n i)) (d : ∀ i, S → ZMod (n i))

/-- Impose right invariance and reduction modulo n on each coordinate. -/
lemma build [Finite S] [Finite I] [∀ i, NeZero (n i)] :
    ∃ (E : Type) (_ : Group E) (_ : Finite E) (p : E →* S)
      (c : E → ∀ i, S → ZMod (n i ^ 2)),
      (∀ g h i x, c (g*h) i x = c g i (p h * x) + c h i x) ∧
      (∀ g h, p g = p h → (∀ i x, c g i x = c h i x) → g = h) ∧
      (∀ g i x, c g i (x * t i) = c g i x) ∧
      (∀ g i x, r i (c g i x) = d i (p g * x) - d i x) ∧
      (∀ s (f : ∀ i, S → ZMod (n i ^ 2)), (∀ i x, f i (x * t i) = f i x) →
        (∀ i x, r i (f i x) = d i (s * x) - d i x) → ∃ g, p g = s ∧ c g = f) := by
  obtain ⟨W, gw, fw, p, c, mul, ext, full⟩ := ambient S I (fun i => ZMod (n i ^ 2))
  have zero (i : I) (x : S) : c 1 i x = 0 := by
    have h := mul 1 1 i x
    simpa using h
  have inv (g : W) (i : I) (x : S) : c g⁻¹ i x = -c g i (p g⁻¹ * x) := by
    have h := mul g g⁻¹ i x
    rw [mul_inv_cancel, zero] at h
    exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h.symm)
  let H : Subgroup W := {
    carrier := {g | (∀ i x, c g i (x * t i) = c g i x) ∧
      ∀ i x, r i (c g i x) = d i (p g * x) - d i x}
    one_mem' := by simp [zero]
    mul_mem' := by
      intro g h hg hh
      constructor
      · intro i x
        rw [mul, mul, ← mul_assoc, hg.1, hh.1]
      · intro i x
        rw [mul, map_add, hg.2, hh.2, map_mul, mul_assoc]
        abel
    inv_mem' := by
      intro g hg
      constructor
      · intro i x
        rw [inv, inv, ← mul_assoc, hg.1]
      · intro i x
        rw [inv, map_neg, hg.2, map_inv, mul_inv_cancel_left, neg_sub]
  }
  refine ⟨H, inferInstance, inferInstance, p.comp H.subtype, fun g => c g.val,
    fun g h => mul g h, fun g h e f => Subtype.ext (ext g h e f),
    fun g => g.property.1, fun g => g.property.2, ?_⟩
  intro s f hf hr
  obtain ⟨g, h, j⟩ := full s f
  subst s f
  exact ⟨⟨g,hf,hr⟩,rfl,rfl⟩


variable {E : Type} [Group E] (p : E →* S) (c : E → ∀ i, S → ZMod (n i ^ 2))
  (mul : ∀ g h i x, c (g*h) i x = c g i (p h * x) + c h i x)
  (ext : ∀ g h, p g = p h → (∀ i x, c g i x = c h i x) → g = h)
  (inv : ∀ g i x, c g i (x * t i) = c g i x)
  (red : ∀ g i x, r i (c g i x) = d i (p g * x) - d i x)
  (full : ∀ s (f : ∀ i, S → ZMod (n i ^ 2)), (∀ i x, f i (x * t i) = f i x) →
    (∀ i x, r i (f i x) = d i (s * x) - d i x) → ∃ g, p g = s ∧ c g = f)

include mul ext in
lemma ker_comm (g h : E) (hg : p g = 1) (hh : p h = 1) : g * h = h * g := by
  apply ext
  · simp [hg, hh]
  intro i x
  rw [mul, mul, hg, hh, one_mul, add_comm]

include mul inv red in
lemma forbid (i : I) (hn : 1 < n i) (hd : ∀ x, d i (x * t i) = d i x + 1)
    (g : E) (hg : p g = t i) : g ^ n i ≠ 1 := by
  have accum (k : ℕ) : c (g ^ k) i 1 = k • c g i 1 := by
    induction k with
    | zero =>
      have h := mul 1 1 i 1
      simpa using h
    | succ k ih =>
      rw [pow_succ g k, mul, hg, mul_one, ← one_mul (t i), inv, ih, succ_nsmul]
  intro h
  have hz := accum (n i)
  rw [h, ← pow_zero g, accum, zero_smul] at hz
  apply no_lift hn (r i) (c g i 1) _ hz.symm
  rw [red, hg, mul_one, ← one_mul (t i), hd, add_sub_cancel_left]


variable {A : Type} [Group A] (u : A →* S) (e : I → S → A)
  (left : ∀ i a x, e i (u a * x) = a * e i x)
  (right : ∀ i x, e i (x * t i) = e i x)

/- Choose a basepoint on each left orbit, compatibly with all right cycles.
Lifting a potential rather than a cocycle makes the multiplication law automatic. -/
include mul ext full left right in
lemma lift_free [∀ i, NeZero (n i)] (hd : ∀ i x, d i (x * t i) = d i x + 1) : ∃ f : A →* E, ∀ a, p (f a) = u a := by
  let b (i : I) (x : S) := (u (e i x))⁻¹ * x
  have bl (i : I) (a : A) (x : S) : b i (u a * x) = b i x := by
    simp only [b, left, map_mul, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  have br (i : I) (x : S) : b i (x * t i) = b i x * t i := by
    simp only [b, right, mul_assoc]
  let v (i : I) (x : S) := d i x - d i (b i x)
  let w (i : I) (x : S) : ZMod (n i ^ 2) := (v i x).val
  have rwv (i : I) (x : S) : r i (w i x) = v i x := by
    simp only [w, map_natCast, ZMod.natCast_zmod_val]
  have wr (i : I) (x : S) : w i (x * t i) = w i x := by
    have := hd i
    simp only [w, v, br, this, add_sub_add_right_eq_sub]
  have find (a : A) : ∃ g, p g = u a ∧ c g = fun i x => w i (u a * x) - w i x := by
    apply full
    · intro i x
      rw [← mul_assoc, wr, wr]
    · intro i x
      rw [map_sub, rwv, rwv]
      simp only [v, bl, sub_sub_sub_cancel_right]
  choose f fp fc using find
  have fe (a : A) (i : I) (x : S) : c (f a) i x = w i (u a * x) - w i x := by rw [fc]
  have fm (a b : A) : f (a*b) = f a * f b := by
    apply ext
    · rw [map_mul p, fp, fp, fp, map_mul]
    intro i x
    rw [mul, fp, fe, fe, fe, map_mul, mul_assoc]
    abel
  exact ⟨MonoidHom.mk' f fm, fp⟩

/- Any two lifts of the same free action are conjugate by an element in the kernel.
The difference of their cocycles is integrated along the free orbits. -/
include mul ext full left right red inv in
lemma unique_lift (f g : A →* E) (hf : ∀ a, p (f a) = u a) (hg : ∀ a, p (g a) = u a) :
    ∃ k : E, ∀ a, k * f a = g a * k := by
  let b (i : I) (x : S) := (u (e i x))⁻¹ * x
  have bl (i : I) (a : A) (x : S) : b i (u a * x) = b i x := by
    simp only [b, left, map_mul, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  have br (i : I) (x : S) : b i (x * t i) = b i x * t i := by
    simp only [b, right, mul_assoc]
  let w (i : I) (x : S) := c (g (e i x)) i (b i x) - c (f (e i x)) i (b i x)
  have wr (i : I) (x : S) : w i (x * t i) = w i x := by
    simp only [w, right, br, inv]
  have wz (i : I) (x : S) : r i (w i x) = d i (1 * x) - d i x := by
    simp only [w, map_sub, red, hf, hg, sub_self, one_mul]
  obtain ⟨k, pk, ck⟩ := full 1 w wr wz
  refine ⟨k, fun a => ext _ _ (by simp [hf,hg,pk]) ?_⟩
  intro i x
  rw [mul, mul, hf, pk, one_mul, ck]
  have he : u (e i x) * b i x = x := mul_inv_cancel_left _ _
  simp only [w, left, bl, map_mul, mul, hf, hg, he]
  abel


include full in
lemma onto [∀ i, NeZero (n i)] (hd : ∀ i x, d i (x * t i) = d i x + 1) :
    Function.Surjective p := by
  intro s
  let w (i : I) (x : S) : ZMod (n i ^ 2) := (d i (s*x) - d i x).val
  have wr (i : I) (x : S) : w i (x * t i) = w i x := by
    simp only [w, ← mul_assoc, hd, add_sub_add_right_eq_sub]
  have wz (i : I) (x : S) : r i (w i x) = d i (s * x) - d i x := by
    simp only [w, map_natCast, ZMod.natCast_zmod_val]
  obtain ⟨g, hg, _⟩ := full s w wr wz
  exact ⟨g, hg⟩

end Cover


section Free
open Equiv
variable {X A : Type} [Group A] [Finite X] (u : A →* Perm X)

/-- Coordinates on a free finite action. -/
lemma coordinates (hu : ∀ a x, u a x = x → a = 1) :
    ∃ (Y : Type) (_ : Finite Y) (v : X ≃ A × Y),
      ∀ a x, v (u a x) = (a * (v x).1, (v x).2) := by
  let orbit (x : X) := Set.range fun a => u a x
  let Y := Set.range orbit
  have rep (y : Y) : ∃ x, orbit x = y.val := y.property
  choose b hb using rep
  have orb (a : A) (x : X) : orbit (u a x) = orbit x := by
    ext z
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨h*a, by simp only [map_mul, Perm.mul_apply]⟩
    · rintro ⟨h, rfl⟩
      exact ⟨h*a⁻¹, by simp [map_mul]⟩
  let f : A × Y → X := fun z => u z.1 (b z.2)
  have inj : Function.Injective f := by
    rintro ⟨a,y⟩ ⟨c,z⟩ e
    change u a (b y) = u c (b z) at e
    have he := congrArg orbit e
    rw [orb, orb, hb, hb] at he
    obtain rfl : y = z := Subtype.ext he
    have ha := hu (c⁻¹ * a) (b y) (by simp [map_mul, e])
    rw [inv_mul_eq_one] at ha
    rw [ha]
  have sur : Function.Surjective f := by
    intro x
    let y : Y := ⟨orbit x, x, rfl⟩
    have hx : x ∈ orbit (b y) := by
      rw [hb]
      exact ⟨1, by simp⟩
    obtain ⟨a, ha⟩ := hx
    exact ⟨(a,y), ha⟩
  let w := Equiv.ofBijective f ⟨inj,sur⟩
  refine ⟨Y, inferInstanceAs (Finite (Set.range orbit)), w.symm, ?_⟩
  intro a x
  apply w.injective
  rw [apply_symm_apply]
  have h : f (w.symm x) = x := w.apply_symm_apply x
  change u a x = u (a * (w.symm x).1) (b (w.symm x).2)
  rw [map_mul, Perm.mul_apply]
  exact congrArg (u a) h.symm

lemma free_conjugate [Finite A] (v : A →* Perm X)
    (hu : ∀ a x, u a x = x → a = 1) (hv : ∀ a x, v a x = x → a = 1) :
    ∃ σ : Perm X, ∀ a, σ * u a = v a * σ := by
  obtain ⟨Y, fy, f, hf⟩ := coordinates u hu
  obtain ⟨Z, fz, g, hg⟩ := coordinates v hv
  have hc : Nat.card (A × Y) = Nat.card (A × Z) := Nat.card_congr (f.symm.trans g)
  rw [Nat.card_prod, Nat.card_prod] at hc
  have hyz := Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := A)) hc
  let _ := Fintype.ofFinite Y
  let _ := Fintype.ofFinite Z
  let j : Y ≃ Z := Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using hyz)
  let σ := (f.trans (Equiv.prodCongr (Equiv.refl A) j)).trans g.symm
  refine ⟨σ, fun a => ?_⟩
  ext x
  apply g.injective
  rw [Perm.mul_apply, Perm.mul_apply, hg]
  simp [σ, hf]

omit [Finite X] in
lemma free_example {Y : Type} (e : X ≃ A × Y) :
    ∃ u : A →* Perm X, ∀ a x, u a x = x → a = 1 := by
  let f (a : A) : Perm X := (e.trans (Equiv.prodCongr (Equiv.mulLeft a) (Equiv.refl Y))).trans e.symm
  have hm (a b : A) : f (a*b) = f a * f b := by
    ext x
    simp [f, Prod.map]
  refine ⟨MonoidHom.mk' f hm, fun a x h => ?_⟩
  change f a x = x at h
  have := congrArg (fun z => (e z).1) h
  simpa [f] using this

end Free


section Permutations
open Equiv

/-- A single finite cover works for every free subgroup of the symmetric group. -/
lemma universal_cover (X : Type) [Finite X] :
    ∃ (E : Type) (_ : Group E) (_ : Finite E) (p : E →* Perm X),
      Function.Surjective p ∧
      (∀ g h, p g = 1 → p h = 1 → g * h = h * g) ∧
      (∀ g x, p g x = x → g ^ orderOf (p g) = 1 → p g = 1) ∧
      ∀ (A : Type) [Group A] (u : A →* Perm X), (∀ a x, u a x = x → a = 1) →
        (∃ f : A →* E, ∀ a, p (f a) = u a) ∧
        (∀ f g : A →* E, (∀ a, p (f a) = u a) → (∀ a, p (g a) = u a) →
          ∃ k : E, ∀ a, k * f a = g a * k) := by
  classical
  let I := {s : Perm X // s ≠ 1 ∧ ∃ x, s x = x}
  let t : I → Perm X := Subtype.val
  let n (i : I) := orderOf (t i)
  have hn (i : I) : 1 < n i := by
    have h : orderOf (t i) ≠ 1 := mt orderOf_eq_one_iff.mp i.property.1
    exact lt_of_le_of_ne (orderOf_pos _) h.symm
  have : ∀ i, NeZero (n i) := fun i => ⟨(Nat.zero_lt_of_lt (hn i)).ne'⟩
  let r (i : I) := ZMod.castHom (dvd_pow_self (n i) (show 2 ≠ 0 by decide)) (ZMod (n i))
  choose d hd using fun i => label (t i)
  obtain ⟨E, ge, fe, p, c, mul, ext, inv, red, full⟩ := build t n r d
  refine ⟨E, ge, fe, p, onto t n r d p c full hd, ker_comm n p c mul ext, ?_, ?_⟩
  · intro g x hx he
    by_contra hne
    let i : I := ⟨p g,hne,x,hx⟩
    exact forbid t n r d p c mul inv red i (hn i) (hd i) g rfl he
  intro A _ u hu
  obtain ⟨Y, _, v, hv⟩ := coordinates u hu
  choose y hy using fun i : I => i.property.2
  let e (i : I) (s : Perm X) := (v (s (y i))).1
  have left (i : I) (a : A) (s : Perm X) : e i (u a * s) = a * e i s := by
    simp only [e, Perm.mul_apply, hv]
  have right (i : I) (s : Perm X) : e i (s * t i) = e i s := by
    simp only [e, Perm.mul_apply, t, hy]
  exact ⟨lift_free t n r d p c mul ext full u e left right hd,
    unique_lift t n r d p c mul ext inv red full u e left right⟩

end Permutations


open Equiv

/-- A single finite ambient group for all finite groups with no nontrivial
abelian normal subgroup whose orders divide the degree. Even the embeddings
of each such group are conjugate, with no change of generators. -/
theorem universal (X : Type) [Finite X] [Nonempty X] :
    ∃ (E : Type) (_ : Group E) (_ : Finite E),
      ∀ (A : Type) [Group A] [Finite A],
      (∀ N : Subgroup A, N.Normal → (∀ x ∈ N, ∀ y ∈ N, x*y = y*x) → N = ⊥) →
      Nat.card A ∣ Nat.card X →
      ∃ f : A →* E, Function.Injective f ∧
        ∀ g : A →* E, Function.Injective g → ∃ k : E, ∀ a, k * f a = g a * k := by
  obtain ⟨E,ge,fe,p,sur,comm,block,lift⟩ := universal_cover X
  refine ⟨E,ge,fe,?_⟩
  intro A _ _ sem ha
  obtain ⟨m,hm⟩ := ha
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite A
  let j : X ≃ A × Fin m := Fintype.equivOfCardEq (by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin] using hm)
  obtain ⟨u,hu⟩ := free_example j
  obtain ⟨f,hf⟩ := (lift A u hu).1
  have fi : Function.Injective f := by
    apply (injective_iff_map_eq_one f).mpr
    intro a he
    apply hu a (Classical.arbitrary X)
    rw [← hf, he, map_one]
    rfl
  refine ⟨f,fi,?_⟩
  intro g gi
  let v := p.comp g
  have vi : Function.Injective v := by
    apply v.ker_eq_bot_iff.mp
    apply sem v.ker (inferInstance)
    intro x hx y hy
    apply gi
    rw [map_mul, map_mul]
    exact comm _ _ hx hy
  have hv (a : A) (x : X) (ha : v a x = x) : a = 1 := by
    have he : p (g a) = 1 := by
      apply block (g a) x ha
      change g a ^ orderOf (v a) = 1
      rw [← map_pow, orderOf_injective v vi, pow_orderOf_eq_one, map_one]
    exact vi (he.trans (map_one v).symm)
  obtain ⟨s,hs⟩ := free_conjugate u v hu hv
  obtain ⟨k,hk⟩ := sur s
  let f' := (MulAut.conj k).toMonoidHom.comp f
  have hf' (a : A) : p (f' a) = v a := by
    change p (k * f a * k⁻¹) = _
    rw [map_mul, map_mul, map_inv, hk, hf, hs, mul_inv_cancel_right]
  obtain ⟨l,hl⟩ := (lift A v hv).2 f' g hf' (fun _ => rfl)
  refine ⟨l*k, fun a => ?_⟩
  have h := hl a
  change l * (k * f a * k⁻¹) = g a * l at h
  rw [mul_assoc l k, ← mul_assoc (g a), ← h, mul_assoc, inv_mul_cancel_right]


lemma semisimple_prod {A B : Type} [Group A] [Group B]
    (sa : ∀ N : Subgroup A, N.Normal → (∀ x ∈ N, ∀ y ∈ N, x*y = y*x) → N = ⊥)
    (sb : ∀ N : Subgroup B, N.Normal → (∀ x ∈ N, ∀ y ∈ N, x*y = y*x) → N = ⊥) :
    ∀ N : Subgroup (A × B), N.Normal → (∀ x ∈ N, ∀ y ∈ N, x*y = y*x) → N = ⊥ := by
  intro N hN comm
  have kill {D : Type} [Group D]
      (sd : ∀ H : Subgroup D, H.Normal → (∀ x ∈ H, ∀ y ∈ H, x*y = y*x) → H = ⊥)
      (p : A × B →* D) (hp : Function.Surjective p) (z : A × B) (hz : z ∈ N) : p z = 1 := by
    have h : p z ∈ N.map p := ⟨z,hz,rfl⟩
    suffices hn : N.map p = ⊥ by simpa [hn] using h
    apply sd _ (hN.map p hp)
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [← map_mul, ← map_mul, comm x hx y hy]
  apply eq_bot_iff.mpr
  intro z hz
  exact Prod.ext (kill sa (MonoidHom.fst A B) (fun a => ⟨(a,1),rfl⟩) z hz)
    (kill sb (MonoidHom.snd A B) (fun b => ⟨(1,b),rfl⟩) z hz)

lemma alternating_semisimple (k : ℕ) (hk : 5 ≤ k) :
    ∀ N : Subgroup (alternatingGroup (Fin k)), N.Normal →
      (∀ x ∈ N, ∀ y ∈ N, x*y = y*x) → N = ⊥ := by
  have : IsSimpleGroup (alternatingGroup (Fin k)) :=
    alternatingGroup.isSimpleGroup (by simpa using hk)
  intro N hN comm
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal N hN with h|h
  · exact h
  apply eq_bot_iff.mpr
  intro x hx
  rw [← alternatingGroup.center_eq_bot (α := Fin k) (by simpa using le_trans (by decide : 4 ≤ 5) hk)]
  exact Subgroup.mem_center_iff.mpr (fun y => comm y (by simp [h]) x hx)

/-- The suggested pair from the discussion works even with conjugacy of embeddings. -/
theorem alternating_square (k : ℕ) (hk : 5 ≤ k) :
    let A := alternatingGroup (Fin k)
    ∃ (E : Type) (_ : Group E) (_ : Finite E),
      (∃ f : A →* E, Function.Injective f ∧
        ∀ g : A →* E, Function.Injective g → ∃ l : E, ∀ a, l * f a = g a * l) ∧
      (∃ f : A × A →* E, Function.Injective f ∧
        ∀ g : A × A →* E, Function.Injective g → ∃ l : E, ∀ a, l * f a = g a * l) := by
  let A := alternatingGroup (Fin k)
  obtain ⟨E,ge,fe,h⟩ := universal (A × A)
  have sa := alternating_semisimple k hk
  exact ⟨E,ge,fe,h A sa (by rw [Nat.card_prod]; exact dvd_mul_right _ _),
    h (A × A) (semisimple_prod sa sa) dvd_rfl⟩


/- Generalize the coprime product argument of @LordMike to vanishing
of both sets of cross-homomorphisms. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/mo-423065.R1.H1.lean#L8-L29 (via LTS Wiki)
lemma mo423065_eq_range {A B G : Type} [Group A] [Group B] [Group G] [Finite G] [Finite A]
    (f : A →* G) (hf : Function.Injective f) (p : G →* B)
    (hp : ∀ x : G, p x = 1 → x ∈ f.range) (hc : ∀ u : A →* B, ∀ a, u a = 1)
    (K : Subgroup G) (hK : Nonempty (K ≃* A)) : K = f.range := by
  obtain ⟨e⟩ := hK
  have hKc : Nat.card K = Nat.card A := Nat.card_congr e.toEquiv
  have hle : K ≤ f.range := by
    intro x hx
    apply hp
    let u := (p.comp K.subtype).comp e.symm.toMonoidHom
    have h := hc u (e ⟨x,hx⟩)
    change p ((e.symm (e ⟨x,hx⟩)).val) = 1 at h
    rwa [e.symm_apply_apply] at h
  refine Subgroup.eq_of_le_of_card_ge hle ?_
  rw [hKc]
  exact le_of_eq (Nat.card_congr (MonoidHom.ofInjective hf).toEquiv).symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/mo-423065.R1.H1.lean#L31-L34 (via LTS Wiki)
lemma mo423065_conj_one {G : Type} [Group G] (H : Subgroup G) :
    H = H.map (MulAut.conj (1 : G)).toMonoidHom := by
  ext x
  simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/mo-423065.R1.H1.lean#L36-L38 (via LTS Wiki)
lemma mo423065_inl (A B : Type) [Group A] [Group B] :
    Function.Injective (MonoidHom.inl A B) :=
  fun a b h => by simpa using congrArg Prod.fst h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/mo-423065.R1.H1.lean#L40-L42 (via LTS Wiki)
lemma mo423065_inr (A B : Type) [Group A] [Group B] :
    Function.Injective (MonoidHom.inr A B) :=
  fun a b h => by simpa using congrArg Prod.snd h

open OMA.S_mo_423065

lemma cross {A B : Type} [Group A] [Group B] [Finite A] [Finite B]
    (ab : ∀ u : A →* B, ∀ a, u a = 1) (ba : ∀ u : B →* A, ∀ b, u b = 1) :
    UniqueClass (A × B) A ∧ UniqueClass (A × B) B := by
  constructor
  · refine ⟨(MonoidHom.inl A B).range, ⟨(MonoidHom.ofInjective (mo423065_inl A B)).symm⟩,
      fun K hK => ⟨1, ?_⟩⟩
    rw [← mo423065_conj_one]
    refine mo423065_eq_range (MonoidHom.inl A B) (mo423065_inl A B) (MonoidHom.snd A B)
      ?_ ab K hK
    intro x hx
    exact ⟨x.1, Prod.ext rfl (by simpa using hx.symm)⟩
  · refine ⟨(MonoidHom.inr A B).range, ⟨(MonoidHom.ofInjective (mo423065_inr A B)).symm⟩,
      fun K hK => ⟨1, ?_⟩⟩
    rw [← mo423065_conj_one]
    refine mo423065_eq_range (MonoidHom.inr A B) (mo423065_inr A B) (MonoidHom.fst A B)
      ?_ ba K hK
    intro x hx
    exact ⟨x.2, Prod.ext (by simpa using hx.symm) rfl⟩

/-- A nontrivial cross-map gives a graph that cannot be conjugate to the factor. -/
lemma cross_necessary {A B : Type} [Group A] [Group B] (h : UniqueClass (A × B) A)
    (f : A →* B) (a : A) : f a = 1 := by
  obtain ⟨H,_,hh⟩ := h
  let j := (MonoidHom.id A).prod f
  have hj : Function.Injective j := fun _ _ he => congrArg Prod.fst he
  obtain ⟨k,hk⟩ := hh (MonoidHom.inl A B).range ⟨(MonoidHom.ofInjective (mo423065_inl A B)).symm⟩
  obtain ⟨l,hl⟩ := hh j.range ⟨(MonoidHom.ofInjective hj).symm⟩
  have hx : j a ∈ j.range := ⟨a,rfl⟩
  rw [hl] at hx
  obtain ⟨x,hx,e⟩ := hx
  have hy : MulAut.conj k x ∈ (MonoidHom.inl A B).range := by
    rw [hk]
    exact ⟨x,hx,rfl⟩
  obtain ⟨y,hy⟩ := hy
  have h2 : x.2 = 1 := by
    have ht := congrArg Prod.snd hy
    change 1 = k.2 * x.2 * k.2⁻¹ at ht
    have ht' := congrArg (fun b => k.2⁻¹ * b * k.2) ht
    simpa [mul_assoc] using ht'.symm
  have he := congrArg Prod.snd e
  change l.2 * x.2 * l.2⁻¹ = f a at he
  simpa [h2] using he.symm

lemma realize {E A : Type} [Group E] [Group A]
    (h : ∃ f : A →* E, Function.Injective f ∧
        ∀ g : A →* E, Function.Injective g → ∃ l : E, ∀ a, l * f a = g a * l) :
    UniqueClass E A := by
  obtain ⟨f,hf,h⟩ := h
  refine ⟨f.range, ⟨(MonoidHom.ofInjective hf).symm⟩, ?_⟩
  rintro K ⟨e⟩
  let g := K.subtype.comp e.symm.toMonoidHom
  have hg : Function.Injective g := Subtype.val_injective.comp e.symm.injective
  obtain ⟨l,hl⟩ := h g hg
  have conv (a : A) : (MulAut.conj l).toMonoidHom (f a) = g a := by
    change l * f a * l⁻¹ = g a
    rw [hl, mul_inv_cancel_right]
  refine ⟨l, ?_⟩
  ext x
  constructor
  · intro hx
    refine ⟨f (e ⟨x,hx⟩), ⟨_,rfl⟩, ?_⟩
    rw [conv]
    exact congrArg Subtype.val (e.symm_apply_apply ⟨x,hx⟩)
  · rintro ⟨_,⟨a,rfl⟩,rfl⟩
    rw [conv]
    exact (e.symm a).property

theorem alternating_pair (k : ℕ) (hk : 5 ≤ k) :
    let A := alternatingGroup (Fin k)
    ∃ (E : Type) (_ : Group E) (_ : Finite E), UniqueClass E A ∧ UniqueClass E (A × A) := by
  obtain ⟨E,ge,fe,a,b⟩ := alternating_square k hk
  exact ⟨E,ge,fe,realize a,realize b⟩

/-- Only the second group has a nontrivial abelian normal subgroup. -/
def H1 : Prop :=
  ∀ (A B : Type) [Group A] [Group B] [Finite A] [Finite B], IsEmpty (A ≃* B) →
    ¬ Nat.Coprime (Nat.card A) (Nat.card B) →
    (¬ ∃ p : ℕ, p.Prime ∧ IsPGroup p A ∧ IsPGroup p B) →
    ((∃ u : A →* B, ∃ a, u a ≠ 1) ∨ (∃ v : B →* A, ∃ b, v b ≠ 1)) →
    (∀ N : Subgroup A, N.Normal → (∀ x ∈ N, ∀ y ∈ N, x*y = y*x) → N = ⊥) →
    (∃ N : Subgroup B, N.Normal ∧ (∀ x ∈ N, ∀ y ∈ N, x*y = y*x) ∧ N ≠ ⊥) →
      ∃ (G : Type) (_ : Group G) (_ : Finite G), UniqueClass G A ∧ UniqueClass G B

/-- Both groups have a nontrivial abelian normal subgroup. -/
def H2 : Prop :=
  ∀ (A B : Type) [Group A] [Group B] [Finite A] [Finite B], IsEmpty (A ≃* B) →
    ¬ Nat.Coprime (Nat.card A) (Nat.card B) →
    (¬ ∃ p : ℕ, p.Prime ∧ IsPGroup p A ∧ IsPGroup p B) →
    ((∃ u : A →* B, ∃ a, u a ≠ 1) ∨ (∃ v : B →* A, ∃ b, v b ≠ 1)) →
    (∃ N : Subgroup A, N.Normal ∧ (∀ x ∈ N, ∀ y ∈ N, x*y = y*x) ∧ N ≠ ⊥) →
    (∃ N : Subgroup B, N.Normal ∧ (∀ x ∈ N, ∀ y ∈ N, x*y = y*x) ∧ N ≠ ⊥) →
      ∃ (G : Type) (_ : Group G) (_ : Finite G), UniqueClass G A ∧ UniqueClass G B

theorem main : H1 → H2 → OMA.R_mo_423065_R1_H2_R1.H2 := by
  intro h1 h2 A B _ _ _ _ ne nc np
  by_cases hc : (∃ u : A →* B, ∃ a, u a ≠ 1) ∨ (∃ v : B →* A, ∃ b, v b ≠ 1)
  · by_cases sa : ∀ N : Subgroup A, N.Normal → (∀ x ∈ N, ∀ y ∈ N, x*y = y*x) → N = ⊥
    · by_cases sb : ∀ N : Subgroup B, N.Normal → (∀ x ∈ N, ∀ y ∈ N, x*y = y*x) → N = ⊥
      · obtain ⟨E,ge,fe,h⟩ := universal (A × B)
        exact ⟨E,ge,fe,realize (h A sa (by rw [Nat.card_prod]; exact dvd_mul_right _ _)),
          realize (h B sb (by rw [Nat.card_prod]; exact dvd_mul_left _ _))⟩
      · push Not at sb
        exact h1 A B ne nc np hc sa sb
    · push Not at sa
      by_cases sb : ∀ N : Subgroup B, N.Normal → (∀ x ∈ N, ∀ y ∈ N, x*y = y*x) → N = ⊥
      · have rev : IsEmpty (B ≃* A) := ⟨fun e => ne.false e.symm⟩
        obtain ⟨G,gg,fg,b,a⟩ := h1 B A rev (fun h => nc h.symm)
          (fun ⟨p,hp,hb,ha⟩ => np ⟨p,hp,ha,hb⟩) hc.symm sb sa
        exact ⟨G,gg,fg,a,b⟩
      · push Not at sb
        exact h2 A B ne nc np hc sa sb
  · push Not at hc
    exact ⟨A × B, inferInstance, inferInstance, cross hc.1 hc.2⟩

end OMA.R_mo_423065_R1_H2_R1_H2_R1
