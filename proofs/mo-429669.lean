import OMAStatements.S_mo_429669
import Mathlib

-- Credit: @damred

/-!
# Ternary quiver relations do not suffice for all finite p-group algebras

This answers Question 1 of Mare, “Quiver and relations for group algebras of p-groups”
(https://mathoverflow.net/questions/429669), as formalized by @deepqntm.
The coefficient restriction is on a generating set, not on every element of the ideal.
No assertion about Question 2 is intended.

We work over the prime field. Use three blocks of six generators and a central
block of dimension 36. The commutators of the first two blocks give a fixed
basis of the central block; the commutators of the first and third are
arbitrary. This gives p^1296 tables T and groups H(T) of order p^54.

For a proposed presentation record ONLY:
* the number d of loops and the set of degree-two patterns of the relations;
* the first moments of the d loop images in the 18-dimensional quotient.

The absence of constant and linear relations gives a surjective group map
to the additive arrow space, so d ≤ 54. The ternary pattern information
therefore admits a uniform finite bound independent of p, while first
moments cost at most p^972 possibilities.

These records determine T. Indeed, the group algebra has linear maps given
by the moments of its ordinary and central coordinates. Their product laws,
together with nilpotence of the loop images, make the central coordinate
blind to words of length ≥ 3. For two presentations with the same record,
the other presentation's central coordinate consequently descends through
the first set of relations. Evaluated on the group basis, it gives a
function with the other multiplication law but the SAME first coordinate.
Testing commutators recovers the table. Counting for a sufficiently large
prime gives a contradiction without having to find a particular bad table.
-/

open OMA.S_mo_429669 MonoidAlgebra
noncomputable section
namespace OMA.ShortRelations

abbrev I := Fin 6
abbrev Row (K : Type) := I → K
abbrev V (K : Type) := Row K × Row K × Row K
abbrev W (K : Type) := I → Row K
abbrev Table (K : Type) := I → I → W K
abbrev Free (K : Type) [Field K] (d : ℕ) := MonoidAlgebra K (FreeMonoid (Fin d))

variable {K : Type} [Field K] {T U : Table K} {d : ℕ}

/-- The first and second blocks have fixed commutator pairing, whereas
the first and third blocks carry a completely arbitrary table. -/
def cross (T : Table K) (x y : V K) : W K :=
  (fun i j => x.1 i * y.2.1 j) + ∑ i, ∑ j, (x.1 i * y.2.2 j) • T i j

@[simp] lemma cross_left_zero (T : Table K) (y : V K) : cross T 0 y = 0 := by
  ext i j
  simp [cross]

@[simp] lemma cross_right_zero (T : Table K) (x : V K) : cross T x 0 = 0 := by
  ext i j
  simp [cross]

lemma cross_add_l (T : Table K) (x y z : V K) :
    cross T (x + y) z = cross T x z + cross T y z := by
  simp only [cross, Prod.fst_add, Pi.add_apply, add_mul, add_smul, Finset.sum_add_distrib]
  rw [add_add_add_comm]
  rfl

lemma cross_add_r (T : Table K) (x y z : V K) :
    cross T x (y + z) = cross T x y + cross T x z := by
  simp only [cross, Prod.snd_add, Prod.fst_add, Pi.add_apply, mul_add, add_smul,
    Finset.sum_add_distrib]
  rw [add_add_add_comm]
  rfl

lemma cross_smul_l (T : Table K) (a : K) (x y : V K) :
    cross T (a • x) y = a • cross T x y := by
  ext i j
  simp [cross, Finset.sum_apply, mul_add, Finset.mul_sum, mul_assoc]

lemma cross_smul_r (T : Table K) (a : K) (x y : V K) :
    cross T x (a • y) = a • cross T x y := by
  ext i j
  simp [cross, Finset.sum_apply, mul_add, Finset.mul_sum, mul_assoc, mul_left_comm]

structure H (T : Table K) where
  x : V K
  z : W K

omit [Field K] in
lemma H.ext {a b : H T} (hx : a.x = b.x) (hz : a.z = b.z) : a = b :=
  congrArg₂ H.mk hx hz

instance (T : Table K) : One (H T) := ⟨⟨0,0⟩⟩
instance (T : Table K) : Mul (H T) :=
  ⟨fun a b => ⟨a.x + b.x, a.z + b.z + cross T a.x b.x⟩⟩
instance (T : Table K) : Inv (H T) :=
  ⟨fun a => ⟨-a.x, -a.z - cross T (-a.x) a.x⟩⟩

@[simp] lemma H.one_x : (1 : H T).x = 0 := rfl
@[simp] lemma H.one_z : (1 : H T).z = 0 := rfl
@[simp] lemma H.mul_x (a b : H T) : (a*b).x = a.x + b.x := rfl
@[simp] lemma H.mul_z (a b : H T) : (a*b).z = a.z + b.z + cross T a.x b.x := rfl

instance (T : Table K) : Group (H T) where
  one_mul a := by apply H.ext <;> simp
  mul_one a := by apply H.ext <;> simp
  mul_assoc a b c := by
    apply H.ext <;> simp only [H.mul_x, H.mul_z, cross_add_l, cross_add_r] <;> abel
  inv_mul_cancel a := by
    apply H.ext
    · exact neg_add_cancel a.x
    · change -a.z - cross T (-a.x) a.x + a.z + cross T (-a.x) a.x = 0
      abel

def asProd (T : Table K) : H T ≃ V K × W K :=
  ⟨fun h => (h.x,h.z), fun p => ⟨p.1,p.2⟩, fun _ => rfl, fun _ => rfl⟩

instance (T : Table K) [Fintype K] : Fintype (H T) := Fintype.ofEquiv _ (asProd T).symm

omit [Field K] in
lemma order (T : Table K) [Fintype K] :
    Fintype.card (H T) = Fintype.card K ^ 54 := by
  rw [Fintype.card_congr (asProd T)]
  simp [V, W, Row, I, ← pow_add, ← pow_mul]

def A (i : I) : V K := (Pi.single i 1,0,0)
def B (r : Row K) : V K := (0,r,0)
def C (j : I) : V K := (0,0,Pi.single j 1)

@[simp] lemma row_pair (T : Table K) (i : I) (r : Row K) :
    cross T (A i) (B r) = Pi.single i r := by
  ext u v
  by_cases h : u = i <;> simp [cross, A, B, Pi.single_apply, h]

@[simp] lemma table_pair (T : Table K) (i j : I) :
    cross T (A i) (C j) = T i j := by
  simp [cross, A, C, Pi.single_apply, mul_ite, ite_smul]
  rfl

@[simp] lemma opposite_pair (T : Table K) (x : V K) (i : I) : cross T x (A i) = 0 := by
  ext u v
  simp [cross, A]

/-- Recover the commutator table from a quadratic coordinate obeying the
other multiplication law. No assumption on its values on the generators. -/
lemma recover (f : H T → W K)
    (h : ∀ a b : H T, f (a*b) = f a + f b + cross U a.x b.x) : T = U := by
  let g : W K →+ W K := {
    toFun := fun z => f ⟨0,z⟩
    map_zero' := by
      have e := h 1 1
      change f 1 = 0
      simpa using e.symm
    map_add' := by
      intro s t
      have e := h ⟨0,s⟩ ⟨0,t⟩
      rw [show (⟨0,s⟩ : H T) * ⟨0,t⟩ = ⟨0,s+t⟩ by apply H.ext <;> simp] at e
      simpa using e }
  have hp (i : I) (y : V K) : g (cross T (A i) y) = cross U (A i) y := by
    let a : H T := ⟨A i,0⟩
    let b : H T := ⟨y,0⟩
    let c : H T := ⟨0,cross T (A i) y⟩
    have e : a*b = b*a*c := by
      apply H.ext <;> simp [a,b,c,add_comm]
    have eq := h a b
    rw [e,h,h] at eq
    simp only [show a.x = A i from rfl, show b.x = y from rfl, show c.x = 0 from rfl,
      opposite_pair, cross_right_zero, add_zero, add_comm (f b) (f a)] at eq
    exact add_left_cancel eq
  have hg (z : W K) : g z = z := by
    calc
      g z = g (∑ i, Pi.single i (z i)) := by rw [Finset.univ_sum_single]
      _ = ∑ i, Pi.single i (z i) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => by simpa using hp i (B (z i))
      _ = z := Finset.univ_sum_single z
  ext i j : 2
  simpa [hg] using hp i (C j)

section
variable {M : Type} [Monoid M] {L : Type} [AddCommGroup L] [Module K L]

/-- Linear extension from the monoid basis. -/
def extLin (f : M → L) : MonoidAlgebra K M →ₗ[K] L :=
  (Finsupp.linearCombination K f).comp (coeffLinearEquiv K).toLinearMap

@[simp] lemma extLin_of (f : M → L) (a : M) :
    extLin f (of K M a) = f a := by
  change Finsupp.linearCombination K f (single a (1 : K)).coeff = _
  rw [coeff_single, Finsupp.linearCombination_single, one_smul]
end

abbrev Alg (T : Table K) := MonoidAlgebra K (H T)

def aug (T : Table K) : Alg T →ₐ[K] K := lift K K (H T) 1
def lin (T : Table K) : Alg T →ₗ[K] V K := extLin H.x
def quad (T : Table K) : Alg T →ₗ[K] W K := extLin H.z

@[simp] lemma aug_of (a : H T) : aug T (of K _ a) = 1 := by simp [aug]
@[simp] lemma lin_of (a : H T) : lin T (of K _ a) = a.x := extLin_of H.x a
@[simp] lemma quad_of (a : H T) : quad T (of K _ a) = a.z := extLin_of H.z a
@[simp] lemma lin_one (T : Table K) : lin T 1 = 0 := by
  have h := lin_of (1 : H T)
  rw [map_one] at h
  exact h
@[simp] lemma quad_one (T : Table K) : quad T 1 = 0 := by
  have h := quad_of (1 : H T)
  rw [map_one] at h
  exact h

lemma lin_mul (a b : Alg T) :
    lin T (a*b) = aug T a • lin T b + aug T b • lin T a := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    induction b using MonoidAlgebra.induction_on with
    | of t => rw [← map_mul, lin_of, lin_of, lin_of, aug_of, aug_of, H.mul_x, one_smul, one_smul, add_comm]
    | add b c hb hc =>
      simp only [mul_add, map_add, hb, hc, add_smul, smul_add]
      abel
    | smul r b hb => simp only [mul_smul_comm, map_smul, hb, smul_add, smul_eq_mul, mul_smul, aug_of, one_smul]
  | add a c ha hc =>
    simp only [add_mul, map_add, ha, hc, add_smul, smul_add]
    abel
  | smul r a ha =>
    simp only [smul_mul_assoc, map_smul, ha, smul_add, smul_eq_mul, mul_smul]
    rw [smul_comm r (aug T b)]

lemma quad_mul (a b : Alg T) :
    quad T (a*b) = aug T a • quad T b + aug T b • quad T a +
      cross T (lin T a) (lin T b) := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    induction b using MonoidAlgebra.induction_on with
    | of t => rw [← map_mul, quad_of, quad_of, quad_of, aug_of, aug_of, lin_of, lin_of, H.mul_z,
        one_smul, one_smul, add_comm t.z g.z]
    | add b c hb hc =>
      simp only [mul_add, map_add, hb, hc, add_smul, smul_add, cross_add_r]
      abel
    | smul r b hb => simp only [mul_smul_comm, map_smul, hb, smul_add, smul_eq_mul, mul_smul, aug_of, one_smul, cross_smul_r]
  | add a c ha hc =>
    simp only [add_mul, map_add, ha, hc, add_smul, smul_add, cross_add_l]
    abel
  | smul r a ha =>
    simp only [smul_mul_assoc, map_smul, ha, smul_add, smul_eq_mul, mul_smul, cross_smul_l]
    rw [smul_comm r (aug T b)]

abbrev Word (d : ℕ) := FreeMonoid (Fin d)
abbrev RelSet (K : Type) [Field K] (d : ℕ) := Set (Free K d)
abbrev FQ (S : RelSet K d) := RingQuot (Rel K d S)

def quot (S : RelSet K d) : Free K d →ₐ[K] FQ S := RingQuot.mkAlgHom K (Rel K d S)

lemma quot_zero {S : RelSet K d} {s : Free K d} (hs : s ∈ S) : quot S s = 0 := by
  rw [← map_zero (quot S)]
  exact RingQuot.mkAlgHom_rel K (s := Rel K d S) ⟨hs, rfl⟩

/-- Descent criterion which only asks that the fibers be stable under
addition and multiplication on either side. -/
lemma respect {S : RelSet K d} {D : Type} (f : Free K d → D)
    (base : ∀ s ∈ S, f s = f 0)
    (add : ∀ a b c, f a = f b → f (a+c) = f (b+c))
    (left : ∀ a b c, f a = f b → f (a*c) = f (b*c))
    (right : ∀ a b c, f a = f b → f (c*a) = f (c*b))
    {a b} (h : quot S a = quot S b) : f a = f b := by
  unfold quot at h
  rw [RingQuot.mkAlgHom_def] at h
  change RingQuot.mkRingHom (Rel K d S) a = RingQuot.mkRingHom (Rel K d S) b at h
  rw [RingQuot.mkRingHom_def] at h
  have he : Relation.EqvGen (RingQuot.Rel (Rel K d S)) a b :=
    Quot.eq.mp (congrArg RingQuot.toQuot h)
  clear h
  induction he with
  | rel _ _ hr =>
    induction hr with
    | of hr => exact hr.2.symm ▸ base _ hr.1
    | add_left _ ih => exact add _ _ _ ih
    | mul_left _ ih => exact left _ _ _ ih
    | mul_right _ ih => exact right _ _ _ ih
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

abbrev X (K : Type) [Field K] (i : Fin d) : Free K d :=
  of K _ (FreeMonoid.of i)

lemma zero_of_high {L : Type} [AddCommGroup L] [Module K L]
    (f : Free K d →ₗ[K] L) (n : ℕ)
    (above : ∀ w : Word d, n ≤ w.length → f (of K _ w) = 0)
    (a : Free K d) (low : ∀ w : Word d, w.length < n → a.coeff w = 0) : f a = 0 := by
  classical
  conv_lhs => rw [← sum_coeff_single a]
  rw [Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun w hw => ?_
  have hn := le_of_not_gt fun he => (Finsupp.mem_support_iff.mp hw) (low w he)
  rw [single_eq_algebraMap_mul_of, ← Algebra.smul_def, map_smul, above w hn, smul_zero]

structure Presentation (T : Table K) (d : ℕ) where
  S : RelSet K d
  small : ∀ s ∈ S, ∀ w, s.coeff w = 0 ∨ s.coeff w = 1 ∨ s.coeff w = -1
  admiss : IsAdmissible K d S
  iso : MonoidAlgebra K (H T) ≃ₐ[K] FQ S

namespace Presentation
variable (P : Presentation T d)
def ev : Free K d →ₐ[K] MonoidAlgebra K (H T) :=
  P.iso.symm.toAlgHom.comp (quot P.S)

lemma onto : Function.Surjective P.ev :=
  P.iso.symm.surjective.comp (RingQuot.mkAlgHom_surjective K (Rel K d P.S))

lemma rel_zero {s : Free K d} (h : s ∈ P.S) : P.ev s = 0 := by
  change P.iso.symm (quot P.S s) = 0
  rw [quot_zero h, map_zero]

lemma rel_eq {a b : Free K d} (h : P.ev a = P.ev b) : quot P.S a = quot P.S b :=
  P.iso.symm.injective h

lemma nil (i : Fin d) : IsNilpotent (P.ev (X K i)) := by
  obtain ⟨n,hn⟩ := P.admiss.2
  refine ⟨n, ?_⟩
  rw [← map_pow, X, ← map_pow]
  change P.iso.symm (quot P.S (single ((FreeMonoid.of i)^n) 1)) = 0
  have hw : n ≤ ((FreeMonoid.of i)^n).length := by
    clear hn
    induction n with
    | zero => exact Nat.zero_le _
    | succ m ih => rw [pow_succ, FreeMonoid.length_mul, FreeMonoid.length_of]; exact Nat.succ_le_succ ih
  exact (congrArg P.iso.symm (hn _ hw)).trans (map_zero _)
end Presentation

open Classical in
def color (a : K) : Fin 3 := if a = 0 then 0 else if a = 1 then 1 else 2

def readColor (K : Type) [Field K] (i : Fin 3) : K :=
  if i = 0 then 0 else if i = 1 then 1 else -1

lemma read_color {a : K} (h : a = 0 ∨ a = 1 ∨ a = -1) :
    readColor K (color a) = a := by
  by_cases z : a = 0
  · simp [color, readColor, z]
  by_cases o : a = 1
  · simp [color, readColor, o]
  have e : a = -1 := (h.resolve_left z).resolve_left o
  simpa [color, readColor, z, o] using e.symm

abbrev Pattern (d : ℕ) := Set (Fin d → Fin d → Fin 3)

def row (s : Free K d) (i j : Fin d) :=
  color (s.coeff (FreeMonoid.of i * FreeMonoid.of j))

namespace Presentation
variable (P : Presentation T d) (Q : Presentation U d)

def pattern : Pattern d := row '' P.S
def coords (i : Fin d) : V K := lin T (P.ev (X K i))

lemma aug_X (i : Fin d) : aug T (P.ev (X K i)) = 0 :=
  isNilpotent_iff_eq_zero.mp ((P.nil i).map (aug T))

lemma aug_vanish (w : Word d) (h : 1 ≤ w.length) : aug T (P.ev (of K _ w)) = 0 := by
  induction w using FreeMonoid.recOn with
  | one => simp at h
  | of_mul i w _ =>
    rw [map_mul, map_mul, map_mul]
    exact (congrArg (· * _) (P.aug_X i)).trans (zero_mul _)

lemma lin_vanish (w : Word d) (h : 2 ≤ w.length) : lin T (P.ev (of K _ w)) = 0 := by
  induction w using FreeMonoid.recOn with
  | one => simp at h
  | of_mul i w _ =>
    rw [FreeMonoid.length_mul, FreeMonoid.length_of] at h
    rw [map_mul, map_mul, lin_mul]
    change aug T (P.ev (X K i)) • _ + _ = _
    rw [P.aug_X, P.aug_vanish w (by omega), zero_smul, zero_smul, zero_add]

lemma quad_vanish (w : Word d) (h : 3 ≤ w.length) : quad T (P.ev (of K _ w)) = 0 := by
  induction w using FreeMonoid.recOn with
  | one => simp at h
  | of_mul i w _ =>
    rw [FreeMonoid.length_mul, FreeMonoid.length_of] at h
    rw [map_mul, map_mul, quad_mul]
    change aug T (P.ev (X K i)) • _ + _ + _ = _
    rw [P.aug_X, P.aug_vanish w (by omega), P.lin_vanish w (by omega), cross_right_zero,
      zero_smul, zero_smul, zero_add, zero_add]

lemma match_rel (hp : P.pattern = Q.pattern) {s : Free K d} (hs : s ∈ P.S) :
    quad U (Q.ev s) = 0 := by
  have hrow : row s ∈ Q.pattern := hp ▸ (show row s ∈ P.pattern from ⟨s,hs,rfl⟩)
  obtain ⟨t,ht,he⟩ := hrow
  suffices quad U (Q.ev (s-t)) = 0 by simpa [Q.rel_zero ht] using this
  refine zero_of_high ((quad U).comp Q.ev.toLinearMap) 3 Q.quad_vanish (s-t) ?_
  intro w hw
  change s.coeff w - t.coeff w = 0
  apply sub_eq_zero.mpr
  by_cases h : w.length < 2
  · rw [P.admiss.1 s hs w h, Q.admiss.1 t ht w h]
  have e : w.length = 2 := by omega
  have hw2 : ∃ i j, w = FreeMonoid.of i * FreeMonoid.of j := by
    clear h hw
    induction w using FreeMonoid.recOn with
    | one => simp at e
    | of_mul i w _ =>
      rw [FreeMonoid.length_mul, FreeMonoid.length_of] at e
      induction w using FreeMonoid.recOn with
      | one => simp at e
      | of_mul j w _ =>
        rw [FreeMonoid.length_mul, FreeMonoid.length_of] at e
        obtain rfl : w = 1 := FreeMonoid.length_eq_zero.mp (by omega)
        exact ⟨i,j,by rw [mul_one]⟩
  obtain ⟨i,j,rfl⟩ := hw2
  rw [← read_color (P.small s hs _), ← read_color (Q.small t ht _)]
  exact congrArg (readColor K) (congrFun (congrFun he i) j).symm

end Presentation

namespace Presentation
variable (P : Presentation T d) (Q : Presentation U d)

lemma agree (hc : P.coords = Q.coords) (a : Free K d) :
    aug U (Q.ev a) = aug T (P.ev a) ∧ lin U (Q.ev a) = lin T (P.ev a) := by
  induction a using MonoidAlgebra.induction_on with
  | of w =>
    induction w using FreeMonoid.recOn with
    | one => simp only [map_one, lin_one, and_self]
    | of_mul i w ih =>
      rw [map_mul (of K _), map_mul Q.ev, map_mul P.ev]
      change aug U (Q.ev (X K i) * _) = aug T (P.ev (X K i) * _) ∧
          lin U (Q.ev (X K i) * _) = lin T (P.ev (X K i) * _)
      have hci : lin U (Q.ev (X K i)) = lin T (P.ev (X K i)) := (congrFun hc i).symm
      simp only [map_mul,lin_mul,hci,ih.1,ih.2,P.aug_X,Q.aug_X,and_self]
  | add a b ha hb => simp only [map_add,ha.1,hb.1,ha.2,hb.2,and_self]
  | smul r a ha => simp only [map_smul,ha.1,ha.2,and_self]

lemma transfer (hp : P.pattern = Q.pattern) (hc : P.coords = Q.coords)
    {a b : Free K d} (he : P.ev a = P.ev b) : quad U (Q.ev a) = quad U (Q.ev b) := by
  let f (s : Free K d) := (P.ev s, quad U (Q.ev s))
  have hmul (s t : Free K d) : quad U (Q.ev (s*t)) =
      aug T (P.ev s) • quad U (Q.ev t) + aug T (P.ev t) • quad U (Q.ev s) +
        cross U (lin T (P.ev s)) (lin T (P.ev t)) := by
    rw [map_mul, quad_mul, (P.agree Q hc s).1, (P.agree Q hc s).2,
      (P.agree Q hc t).1, (P.agree Q hc t).2]
  refine congrArg Prod.snd (respect f ?_ ?_ ?_ ?_ (P.rel_eq he))
  · intro s hs
    simp [f, P.rel_zero hs, P.match_rel Q hp hs]
  · intro x y z h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    simp only [f, map_add,h₁,h₂]
  · intro x y z h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    unfold f
    rw [hmul, hmul, map_mul, map_mul, h₁, h₂]
  · intro x y z h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    unfold f
    rw [hmul, hmul, map_mul, map_mul, h₁, h₂]

lemma determined (hp : P.pattern = Q.pattern) (hc : P.coords = Q.coords) : T = U := by
  choose w hw using fun g : H T => P.onto (of K _ g)
  apply recover (fun g => quad U (Q.ev (w g)))
  intro a b
  have e : P.ev (w (a*b)) = P.ev (w a * w b) := by rw [map_mul,hw,hw,hw,map_mul]
  rw [P.transfer Q hp hc e, map_mul, quad_mul,
    (P.agree Q hc (w a)).1, (P.agree Q hc (w b)).1,
    (P.agree Q hc (w a)).2, (P.agree Q hc (w b)).2, hw, hw,
    aug_of, aug_of, lin_of, lin_of, one_smul, one_smul, add_comm (quad U (Q.ev (w b))) (quad U (Q.ev (w a)))]

end Presentation

open Classical in
def arrow (K : Type) [Field K] (w : Word d) : Fin d → K :=
  fun i => if w = FreeMonoid.of i then 1 else 0

def D (K : Type) [Field K] (d : ℕ) : Free K d →ₗ[K] (Fin d → K) :=
  extLin (arrow K)

lemma D_X (i : Fin d) : D K d (X K i) = Pi.single i 1 := by
  unfold X D
  rw [extLin_of]
  funext j
  simp [arrow, FreeMonoid.of_injective.eq_iff, Pi.single_apply, eq_comm]

lemma D_zero (w : Word d) (h : 2 ≤ w.length) : D K d (of K _ w) = 0 := by
  unfold D
  rw [extLin_of]
  funext i
  have hne : w ≠ FreeMonoid.of i := by
    rintro rfl
    rw [FreeMonoid.length_of] at h
    omega
  exact if_neg hne

lemma D_one : D K d 1 = 0 := by
  have he : (1 : Free K d) = of K _ 1 := (map_one _).symm
  rw [he,D,extLin_of]
  funext i
  exact if_neg (FreeMonoid.of_ne_one i).symm

namespace Presentation
variable (P : Presentation T d)

lemma D_mul (a b : Free K d) :
    D K d (a*b) = aug T (P.ev a) • D K d b + aug T (P.ev b) • D K d a := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    induction b using MonoidAlgebra.induction_on with
    | of t =>
      by_cases hg : g = 1
      · rw [hg, map_one, one_mul, map_one P.ev, map_one (aug T), D_one, smul_zero, add_zero, one_smul]
      by_cases ht : t = 1
      · rw [ht, map_one, mul_one, map_one P.ev, map_one (aug T), D_one, smul_zero, zero_add, one_smul]
      have h1 := Nat.one_le_iff_ne_zero.mpr (mt FreeMonoid.length_eq_zero.mp hg)
      have h2 := Nat.one_le_iff_ne_zero.mpr (mt FreeMonoid.length_eq_zero.mp ht)
      rw [← map_mul, D_zero _ (by rw [FreeMonoid.length_mul]; omega),
        P.aug_vanish _ h1, P.aug_vanish _ h2, zero_smul, zero_smul, add_zero]
    | add b c hb hc =>
      simp only [mul_add, map_add, hb, hc, add_smul, smul_add]
      abel
    | smul r b hb =>
      simp only [mul_smul_comm, map_smul, hb, smul_add, smul_eq_mul, mul_smul]
      rw [smul_comm r (aug T (P.ev (of K _ g)))]
  | add a c ha hc =>
    simp only [add_mul, map_add, ha, hc, add_smul, smul_add]
    abel
  | smul r a ha =>
    simp only [smul_mul_assoc, map_smul, ha, smul_add, smul_eq_mul, mul_smul]
    rw [smul_comm r (aug T (P.ev b))]

lemma D_eq {a b} (he : P.ev a = P.ev b) : D K d a = D K d b := by
  let f (s : Free K d) := (P.ev s, D K d s)
  refine congrArg Prod.snd (respect f ?_ ?_ ?_ ?_ (P.rel_eq he))
  · intro s hs
    have e := zero_of_high (D K d) 2 D_zero s (P.admiss.1 s hs)
    simp [f,P.rel_zero hs,e]
  · intro x y z h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    simp only [f, map_add,h₁,h₂]
  · intro x y z h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    simp only [f, map_mul, P.D_mul, h₁,h₂]
  · intro x y z h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    simp only [f, map_mul, P.D_mul, h₁,h₂]
end Presentation

/-- Crude bound sufficient for counting: a quotient onto the additive
group of the arrow space cannot have more than p^54 elements. -/
lemma Presentation.bound {p : ℕ} [Fact p.Prime] {T : Table (ZMod p)}
    (P : Presentation T d) : d ≤ 54 := by
  choose w hw using fun g : H T => P.onto (of (ZMod p) _ g)
  let σ (g : H T) := D (ZMod p) d (w g)
  have add (g h : H T) : σ (g*h) = σ g + σ h := by
    have e : P.ev (w (g*h)) = P.ev (w g * w h) := by rw [map_mul,hw,hw,hw,map_mul]
    unfold σ
    rw [P.D_eq e, P.D_mul, hw, hw, aug_of, aug_of, one_smul, one_smul, add_comm]
  have scalar (r : ZMod p) (g : H T) : σ (g ^ r.val) = r • σ g := by
    have hn (n : ℕ) : σ (g^n) = n • σ g := by
      induction n with
      | zero =>
        have e := add 1 1
        rw [pow_zero, zero_smul]
        simpa using e.symm
      | succ n ih => rw [pow_succ, add, ih, succ_nsmul]
    rw [hn, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
  have full (a : Alg T) : ∀ s, P.ev s = a → ∃ g, σ g = D (ZMod p) d s := by
    induction a using MonoidAlgebra.induction_on with
    | of g => exact fun s hs => ⟨g,P.D_eq ((hw g).trans hs.symm)⟩
    | add a b ha hb =>
      intro s hs
      obtain ⟨x,hx⟩ := P.onto a
      obtain ⟨y,hy⟩ := P.onto b
      obtain ⟨g,hg⟩ := ha x hx
      obtain ⟨t,ht⟩ := hb y hy
      refine ⟨g*t,?_⟩
      rw [add,hg,ht,← map_add]
      exact P.D_eq (by rw [map_add,hx,hy,hs])
    | smul r a ha =>
      intro s hs
      obtain ⟨x,hx⟩ := P.onto a
      obtain ⟨g,hg⟩ := ha x hx
      refine ⟨g^r.val,?_⟩
      rw [scalar,hg,← map_smul]
      exact P.D_eq (by rw [map_smul,hx,hs])
  have onto : Function.Surjective σ := by
    intro v
    let s := ∑ i, v i • X (ZMod p) i
    obtain ⟨g,hg⟩ := full _ s rfl
    refine ⟨g,hg.trans ?_⟩
    unfold s
    rw [map_sum]
    simp only [map_smul,D_X]
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  have h := Fintype.card_le_of_surjective σ onto
  rw [order, Fintype.card_fun, Fintype.card_fin, ZMod.card] at h
  exact (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp h

abbrev Shapes := Σ n : Fin 55, Pattern n.val

def padded (u : Fin d → V K) (j : Fin 54) : V K :=
  if h : j.val < d then u ⟨j.val,h⟩ else 0

def code (P : Presentation T d) (hd : d ≤ 54) : Shapes × (Fin 54 → V K) :=
  (⟨⟨d, Nat.lt_succ_of_le hd⟩,P.pattern⟩,padded P.coords)

lemma code_inj {e : ℕ} (P : Presentation T d) (Q : Presentation U e)
    (hd : d ≤ 54) (he : e ≤ 54) (h : code P hd = code Q he) : T = U := by
  have eq : d = e := congrArg (fun z => z.1.1.val) h
  subst e
  obtain ⟨hp,hc⟩ := Prod.mk.inj h
  apply P.determined Q
  · exact eq_of_heq (Sigma.mk.inj hp).2
  · funext i
    have hu := congrFun hc ⟨i.val,lt_of_lt_of_le i.isLt hd⟩
    simpa [padded,i.isLt] using hu

omit [Field K] in
lemma table_card [Fintype K] : Fintype.card (Table K) = Fintype.card K ^ 1296 := by
  simp [Table,W,Row,I,← pow_mul]

omit [Field K] in
lemma frame_card [Fintype K] : Fintype.card (Fin 54 → V K) = Fintype.card K ^ 972 := by
  simp [V,Row,I,← pow_add,← pow_mul]

omit [Field K] in
lemma overcount [Fintype K] {S : Type} [Fintype S]
    (h : Fintype.card S < Fintype.card K)
    (hk : 1 < Fintype.card K)
    (enc : Table K → S × (Fin 54 → V K)) (hinj : Function.Injective enc) : False := by
  have impossible := Fintype.card_le_of_injective enc hinj
  rw [table_card, Fintype.card_prod, frame_card] at impossible
  let p := Fintype.card K
  exact (not_lt_of_ge impossible) (calc
    Fintype.card S * p ^ 972 < p * p ^ 972 :=
      Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos (lt_trans Nat.zero_lt_one hk))
    _ = p ^ (972+1) := (pow_succ' p 972).symm
    _ < p ^ 1296 := Nat.pow_lt_pow_right hk (by decide))

lemma big_prime (n : ℕ) : ∃ p : ℕ, n < p ∧ p.Prime := Nat.exists_infinite_primes (n+1)

theorem not_all :
    ¬ (∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
      (G : Type) [Group G] [Finite G], IsPGroup p G →
        ∃ (d : ℕ) (S : Set (MonoidAlgebra K (FreeMonoid (Fin d)))),
          (∀ s ∈ S, ∀ w : FreeMonoid (Fin d), s.coeff w = 0 ∨ s.coeff w = 1 ∨ s.coeff w = -1) ∧
            IsAdmissible K d S ∧ Nonempty (MonoidAlgebra K G ≃ₐ[K] RingQuot (Rel K d S))) := by
  classical
  intro h
  obtain ⟨p,hp,hprime⟩ := big_prime (Fintype.card Shapes)
  let _ : Fact p.Prime := ⟨hprime⟩
  have pres (T : Table (ZMod p)) : ∃ d, Nonempty (Presentation T d) := by
    have hg : IsPGroup p (H T) := IsPGroup.of_card (n := 54) (by
      rw [Nat.card_eq_fintype_card,order,ZMod.card])
    obtain ⟨d,S,hs,ha,⟨e⟩⟩ := h p (ZMod p) (H T) hg
    exact ⟨d,⟨⟨S,hs,ha,e⟩⟩⟩
  choose n hn using pres
  let P (T : Table (ZMod p)) := Classical.choice (hn T)
  let enc (T : Table (ZMod p)) := code (P T) (P T).bound
  have hinj : Function.Injective enc :=
    fun T U => code_inj (P T) (P U) (P T).bound (P U).bound
  exact overcount (K := ZMod p) (S := Shapes)
    (by rw [ZMod.card]; exact hp)
    (by rw [ZMod.card]; exact hprime.one_lt) enc hinj

end OMA.ShortRelations
end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_429669.main) :=
  OMA.ShortRelations.not_all
