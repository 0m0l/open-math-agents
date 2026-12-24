import OMAStatements.S_mo_176296
import Mathlib

-- Credit: @Cameron-Lyons
-- Agent: codex
-- Model: gpt-6.3-astra

/-!
# A connected reduced Noetherian ring with no Noetherian domain cover

The counterexample is a fiber product over a common residue field. Its
characteristic-zero factor forces any covering domain to have characteristic
zero. Its other factor is a countable characteristic-five domain A with no
characteristic-zero Noetherian domain cover.

The main steps of the argument, in namespace MO176296, are as follows.

* A cover of A would give a finite flag of rank-one layers on some nonempty
  principal open, with 5 as the generator of the last nonzero layer (spread).
* The Nagata construction puts a fresh block of three pairs of variables
  on every such open (nagata, blockOfPiece). The coefficients are invariant
  under a dilation X, a shear U and the central involution Z.
* Lift the polynomial extension on three charts by adjoining simple roots.
  An elementary patching argument gives a flag on the intersection
  (glueAtlas). Uniqueness of lifting preserves the group relations.
* The conormal module of the lifted variables would then carry matrices
  with XU = U²X and U⁵ = 1. Reduction through the nilpotent layers forces
  (U - 1)² = 0, hence 5 = 0 on the coefficient ring (matrixObstruction).
  This contradicts survival of the last layer (noLinearLift, LocalLift.noFlag).
* Lift a countable residue field to a characteristic-zero Noetherian domain
  (fieldLift) and form the fiber product (disproofOfNotLiftable, negative).

Problem posed by zcn at https://mathoverflow.net/questions/176296.
The formal statement is credited to @petepp2.
The mixed-characteristic direction also appears in the earlier reduction
mo-176296.R2 by @UlteriorAI. No subsidiary conjectures are assumed.
-/

/-! ## Fiber products and the characteristic-zero cover condition -/

/-!
The final fiber product in the counterexample to MathOverflow 176296.
The semilinear identity method for restriction of scalars is also used
in the upstream reduction mo-176296.R2 by @UlteriorAI.
-/

namespace MO176296

def Liftable (A : Type) [CommRing A] : Prop :=
  ∃ (D : Type) (_ : CommRing D) (_ : IsDomain D) (_ : IsNoetherianRing D)
    (_ : CharZero D) (f : D →+* A), Function.Surjective f

def Goal : Prop :=
  ∀ (R : Type) [CommRing R], IsNoetherianRing R → IsReduced R → Nontrivial R →
    (∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1) →
    ∃ (D : Type) (_ : CommRing D) (_ : IsDomain D) (_ : IsNoetherianRing D)
      (f : D →+* R), Function.Surjective f

private theorem noetherianProjection {S A : Type} [CommRing S] [CommRing A]
    [IsNoetherianRing A] (f : S →+* A) (hf : Function.Surjective f) :
    let := Module.compHom A f
    IsNoetherian S A := by
  let := Module.compHom A f
  let : RingHomSurjective f := ⟨hf⟩
  let idf : A →ₛₗ[f] A := ⟨⟨id, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  exact (idf.isNoetherian_iff_of_bijective Function.bijective_id).mpr inferInstance

theorem subdirectProductNoetherian {S A V : Type} [CommRing S] [CommRing A] [CommRing V]
    [IsNoetherianRing A] [IsNoetherianRing V] (f : S →+* A) (g : S →+* V)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : ∀ x y, f x = f y → g x = g y → x = y) : IsNoetherianRing S := by
  let := Module.compHom A f
  let := Module.compHom V g
  let : IsNoetherian S A := noetherianProjection f hf
  let : IsNoetherian S V := noetherianProjection g hg
  let i : S →ₗ[S] A × V :=
    (Module.compHom.toLinearMap f).prod (Module.compHom.toLinearMap g)
  apply isNoetherianRing_iff.mpr
  apply isNoetherian_of_injective i
  exact fun x y eq => h x y (congrArg Prod.fst eq) (congrArg Prod.snd eq)

theorem disproofOfNotLiftable {A V K : Type} [CommRing A] [CommRing V] [Field K]
    [IsDomain A] [IsDomain V] [IsNoetherianRing A] [IsNoetherianRing V] [CharZero V]
    (a : A →+* K) (b : V →+* K)
    (ha : Function.Surjective a) (hb : Function.Surjective b)
    (hn : ¬ Liftable A) : ¬ Goal := by
  let S : Subring (A × V) :=
    { carrier := {x | a x.1 = b x.2}
      zero_mem' := by simp
      one_mem' := by simp
      add_mem' := by
        intro x y hx hy
        exact (map_add a _ _).trans ((congrArg₂ (· + ·) hx hy).trans (map_add b _ _).symm)
      neg_mem' := by
        intro x hx
        exact (map_neg a _).trans ((congrArg Neg.neg hx).trans (map_neg b _).symm)
      mul_mem' := by
        intro x y hx hy
        exact (map_mul a _ _).trans ((congrArg₂ (· * ·) hx hy).trans (map_mul b _ _).symm) }
  let f := (RingHom.fst A V).comp S.subtype
  let g := (RingHom.snd A V).comp S.subtype
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨y,hy⟩ := hb (a x)
    exact ⟨⟨(x,y),hy.symm⟩,rfl⟩
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨x,hx⟩ := ha (b y)
    exact ⟨⟨(x,y),hx⟩,rfl⟩
  have hinj : ∀ x y, f x = f y → g x = g y → x = y := by
    intro x y hx hy
    exact Subtype.ext (Prod.ext hx hy)
  have hc : ∀ e : S, IsIdempotentElem e → e = 0 ∨ e = 1 := by
    intro e h
    have hres : a (f e) = b (g e) := e.property
    rcases IsIdempotentElem.iff_eq_zero_or_one.mp (h.map f) with h₁|h₁ <;>
      rcases IsIdempotentElem.iff_eq_zero_or_one.mp (h.map g) with h₂|h₂
    · exact Or.inl (hinj e 0 (h₁.trans (map_zero f).symm) (h₂.trans (map_zero g).symm))
    · simp [h₁,h₂] at hres
    · simp [h₁,h₂] at hres
    · exact Or.inr (hinj e 1 (h₁.trans (map_one f).symm) (h₂.trans (map_one g).symm))
  have hred : IsReduced S :=
    ⟨fun x hx => hinj x 0 ((hx.map f).eq_zero.trans (map_zero f).symm)
      ((hx.map g).eq_zero.trans (map_zero g).symm)⟩
  intro h
  obtain ⟨D,dc,dd,dn,p,hp⟩ :=
    h S (subdirectProductNoetherian f g hf hg hinj) hred inferInstance hc
  exact hn ⟨D,dc,dd,dn,(g.comp p).charZero,f.comp p,hf.comp hp⟩

end MO176296

/-! ## Lifting the common residue field -/

/-!
For a countable field of characteristic 5, build a chain of Noetherian local
rings with regular parameter 5. At each step enlarge the image in the field
by one prescribed element. All nonzero elements in the direct limit remain
associated to powers of 5, so the limit is a principal ideal domain.
-/

namespace MO176296.MField

open IsLocalRing Polynomial

/-- At every finite stage the maximal ideal is generated by the regular element 5.
The residue field is recorded through its embedding into the target. -/
structure Stage (K : Type) [Field K] where
  R : Type
  [ring : CommRing R]
  [loc : IsLocalRing R]
  [noeth : IsNoetherianRing R]
  f : R →+* K
  ker : RingHom.ker f = maximalIdeal R
  gen : maximalIdeal R = Ideal.span {5}
  reg : IsSMulRegular R (5 : R)

variable {K : Type} [Field K]

local instance (S : Stage K) : CommRing S.R := S.ring
local instance (S : Stage K) : IsLocalRing S.R := S.loc
local instance (S : Stage K) : IsNoetherianRing S.R := S.noeth

theorem localize {A : Type} [CommRing A] [IsNoetherianRing A] (f : A →+* K)
    (hk : RingHom.ker f = Ideal.span {5}) (hr : IsSMulRegular A (5 : A)) :
    ∃ (T : Stage K) (j : A →+* T.R), T.f.comp j = f := by
  let P := RingHom.ker f
  have : P.IsPrime := RingHom.ker_isPrime f
  let B := Localization.AtPrime P
  have hu : ∀ y : P.primeCompl, IsUnit (f y) := fun y => isUnit_iff_ne_zero.mpr y.property
  let g : B →+* K := IsLocalization.lift hu
  have hg : g.comp (algebraMap A B) = f := IsLocalization.lift_comp hu
  have hm : Ideal.map (algebraMap A B) P = maximalIdeal B :=
    IsLocalization.AtPrime.map_eq_maximalIdeal P B
  have he : RingHom.ker g = maximalIdeal B := by
    symm
    apply (maximalIdeal.isMaximal B).eq_of_le (RingHom.ker_ne_top g)
    rw [← hm, Ideal.map_le_iff_le_comap, RingHom.comap_ker, hg]
  have hs : maximalIdeal B = Ideal.span {5} := by
    refine hm.symm.trans ((congrArg (Ideal.map (algebraMap A B)) hk).trans ?_)
    rw [Ideal.map_span, Set.image_singleton, map_ofNat]
  have hb : IsSMulRegular B (5 : B) := by
    simpa only [map_ofNat] using hr.of_isLocalization B P.primeCompl
  exact ⟨{ R := B, f := g, ker := he, gen := hs, reg := hb }, algebraMap A B, hg⟩

theorem start (K : Type) [Field K] [CharP K 5] : Nonempty (Stage K) := by
  have hk : RingHom.ker (Int.castRingHom K) = Ideal.span {5} := by
    ext x
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    exact CharP.intCast_eq_zero_iff K 5 x
  obtain ⟨S, _⟩ := localize _ hk (IsSMulRegular.of_ne_zero (by decide : (5 : ℤ) ≠ 0))
  exact ⟨S⟩

/-- For a transcendental residue take the polynomial ring. Otherwise kill a
monic lift of the single additional relation, keeping flatness over the base. -/
theorem polynomialStep (S : Stage K) (e : S.R[X] →+* K) (he : e.comp C = S.f) :
    ∃ (T : Stage K) (j : S.R[X] →+* T.R), T.f.comp j = e := by
  have hC : (RingHom.ker e).comap C = maximalIdeal S.R := by
    rw [RingHom.comap_ker, he, S.ker]
  have h5 : ((RingHom.ker e).comap C).map C = Ideal.span {5} := by
    rw [hC, S.gen, Ideal.map_span, Set.image_singleton, map_ofNat]
  by_cases h : RingHom.ker e = ((RingHom.ker e).comap C).map C
  · apply localize e (h.trans h5)
    simpa only [map_ofNat] using S.reg.of_flat (S := S.R[X])
  have hm : ((RingHom.ker e).comap C).IsMaximal := hC.symm ▸ maximalIdeal.isMaximal S.R
  obtain ⟨q,hq,hker⟩ := Polynomial.exists_monic_span_sup_map_eq S.R _ hm h
  let I := Ideal.span {q}
  have hi : I ≤ RingHom.ker e := le_sup_right.trans_eq hker.symm
  let g := Ideal.Quotient.lift I e hi
  have hg : RingHom.ker g = Ideal.span {5} := by
    rw [Ideal.ker_quotient_lift, hker, Ideal.map_sup, Ideal.map_quotient_self, sup_bot_eq,
      h5, Ideal.map_span, Set.image_singleton, map_ofNat]
  have : Module.Free S.R (S.R[X] ⧸ I) := hq.free_quotient
  have hr : IsSMulRegular (S.R[X] ⧸ I) (5 : S.R[X] ⧸ I) := by
    simpa only [map_ofNat] using S.reg.of_flat (S := S.R[X] ⧸ I)
  obtain ⟨T,j,hj⟩ := localize g hg hr
  refine ⟨T,j.comp (Ideal.Quotient.mk I), ?_⟩
  rw [← RingHom.comp_assoc, hj]
  rfl

theorem extend (S : Stage K) (x : K) :
    ∃ (T : Stage K) (j : S.R →+* T.R), T.f.comp j = S.f ∧ ∃ y, T.f y = x := by
  obtain ⟨T,j,hj⟩ := polynomialStep S (eval₂RingHom S.f x) (eval₂RingHom_comp_C _ _)
  refine ⟨T,j.comp C, ?_, j X, ?_⟩
  · rw [← RingHom.comp_assoc, hj, eval₂RingHom_comp_C]
  · rw [← RingHom.comp_apply, hj, coe_eval₂RingHom, eval₂_X]

theorem factor (S : Stage K) {x : S.R} (hx : x ≠ 0) :
    ∃ n : ℕ, Associated ((5 : S.R)^n) x := by
  have hf : FiniteMultiplicity (5 : S.R) x := by
    unfold FiniteMultiplicity
    by_contra! h
    apply hx
    rw [← Ideal.mem_bot, ← Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal S.R)
      Ideal.IsPrime.ne_top', S.gen, Ideal.mem_iInf]
    intro i
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    cases i with
    | zero => simp
    | succ n => exact h n
  obtain ⟨y,hy,nd⟩ := hf.exists_eq_pow_mul_and_not_dvd
  have hu : IsUnit y := by
    rw [← notMem_maximalIdeal, S.gen, Ideal.mem_span_singleton]
    exact nd
  rw [hy]
  exact ⟨_,associated_mul_unit_right _ _ hu⟩

/-- Each power of 5 survives, and a nonzero ideal is generated by the
least power that it contains. -/
theorem finish {D : Type} [CommRing D] [CharP K 5] (f : D →+* K)
    (hf : Function.Surjective f) (hn : ∀ n : ℕ, (5 : D)^n ≠ 0)
    (hfac : ∀ x : D, x ≠ 0 → ∃ n : ℕ, Associated ((5 : D)^n) x) :
    Liftable K := by
  have := f.domain_nontrivial
  have hd : IsDomain D := by
    refine (isDomain_iff_noZeroDivisors_and_nontrivial D).mpr ⟨⟨?_⟩,inferInstance⟩
    intro x y he
    by_contra! h
    obtain ⟨a,ha⟩ := hfac x h.1
    obtain ⟨b,hb⟩ := hfac y h.2
    apply hn (a+b)
    rw [pow_add]
    exact (ha.mul_mul hb).eq_zero_iff.mpr he
  have hz : CharZero D := by
    obtain ⟨p,hp⟩ := CharP.exists D
    rcases eq_or_ne p 0 with rfl | hp0
    · exact CharP.charP_to_charZero D
    obtain rfl := CharP.eq K (CharP.of_ringHom_of_ne_zero f p hp0) (inferInstance : CharP K 5)
    exact (hn 1 (by simpa using CharP.cast_eq_zero D 5)).elim
  have hi : IsPrincipalIdealRing D := by
    classical
    constructor
    intro I
    by_cases h : I = ⊥
    · rw [h]
      infer_instance
    obtain ⟨x,hx,hx0⟩ := (Submodule.ne_bot_iff I).mp h
    have ex : ∃ n : ℕ, (5 : D)^n ∈ I := by
      obtain ⟨n,ha⟩ := hfac x hx0
      exact ⟨n,I.mem_of_dvd ha.dvd' hx⟩
    refine ⟨⟨(5 : D)^Nat.find ex, ?_⟩⟩
    change I = Ideal.span { (5 : D)^Nat.find ex }
    refine le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem I).mpr (Nat.find_spec ex))
    intro y hy
    rw [Ideal.mem_span_singleton]
    rcases eq_or_ne y 0 with rfl | ny
    · exact dvd_zero _
    obtain ⟨n,ha⟩ := hfac y ny
    exact (pow_dvd_pow _ (Nat.find_min' ex (I.mem_of_dvd ha.dvd' hy))).trans ha.dvd
  exact ⟨D,inferInstance,hd,inferInstance,hz,f,hf⟩

section
variable {R : ℕ → Type} [∀ n, CommRing (R n)] (j : ∀ n, R n →+* R (n+1))

/-- Extend the adjacent homomorphisms by composition along the chain. -/
def transition (a b : ℕ) (h : a ≤ b) : R a →+* R b :=
  Nat.leRecOn (C := fun i => R a →+* R i) h (fun {k} g => (j k).comp g) (RingHom.id _)

theorem transition_succ {a b : ℕ} (h : a ≤ b) :
    transition j a (b+1) (Nat.le_succ_of_le h) = (j b).comp (transition j a b h) := by
  rw [transition, Nat.leRecOn_succ h]
  rfl

theorem system : DirectedSystem R (fun a b h => transition j a b h) := by
  constructor
  · intro i x
    rw [transition, Nat.leRecOn_self]
    rfl
  · intro k b a hab hbk x
    induction k, hbk using Nat.le_induction with
    | base =>
      rw [transition, Nat.leRecOn_self]
      rfl
    | succ k h ih =>
      rw [transition_succ j h, transition_succ j (hab.trans h)]
      exact congrArg (j k) ih

theorem compatible (f : ∀ n, R n →+* K) (hf : ∀ n, (f (n+1)).comp (j n) = f n) :
    ∀ a b h x, f b (transition j a b h x) = f a x := by
  intro a b h x
  induction b, h using Nat.le_induction with
  | base =>
    rw [transition, Nat.leRecOn_self]
    rfl
  | succ b h ih =>
    rw [transition_succ j h, RingHom.comp_apply, ← RingHom.comp_apply (f (b+1)), hf, ih]

end

/-- Vanishing in the direct limit is witnessed at a finite stage. Thus no
power of the regular parameter can vanish, even without an injectivity
hypothesis on the transition maps. -/
theorem limit [CharP K 5] (S : ℕ → Stage K)
    (j : ∀ n, (S n).R →+* (S (n+1)).R)
    (hj : ∀ n, (S (n+1)).f.comp (j n) = (S n).f)
    (cover : ∀ x : K, ∃ i y, (S i).f y = x) : Liftable K := by
  let R := fun n => (S n).R
  let t := transition (R := R) j
  let u : ∀ a b, a ≤ b → R a → R b := fun a b h => t a b h
  let f := fun n => (S n).f
  have hs : DirectedSystem R (fun a b h => t a b h) := system (R := R) j
  have hc : ∀ a b h x, f b (u a b h x) = f a x := compatible (R := R) j f hj
  let ι := Ring.DirectLimit.of R u
  apply finish (Ring.DirectLimit.lift R u K f hc)
  · intro x
    obtain ⟨i,y,hy⟩ := cover x
    exact ⟨ι i y, (Ring.DirectLimit.lift_of K f hc i y).trans hy⟩
  · intro n h0
    have hu : ι 0 ((5 : R 0)^n) = 0 := by rw [map_pow, map_ofNat]; exact h0
    obtain ⟨k,hk,he⟩ := Ring.DirectLimit.of.zero_exact (G := R) (f' := t) hu
    rw [map_pow,map_ofNat] at he
    exact ((S k).reg.pow n).isLeftRegular.ne_zero he
  · intro x hx
    obtain ⟨i,y,rfl⟩ := Ring.DirectLimit.exists_of x
    have ny : y ≠ 0 := fun h => hx (h ▸ map_zero (ι i))
    obtain ⟨n,ha⟩ := factor (S i) ny
    exact ⟨n,by simpa only [map_pow, map_ofNat] using ha.map (ι i)⟩

theorem chain [CharP K 5] (a : ℕ → K) (ha : Function.Surjective a) : Liftable K := by
  choose next j h using fun n (S : Stage K) => extend S (a n)
  obtain ⟨S₀⟩ := start K
  let S : ℕ → Stage K := Nat.rec S₀ next
  apply limit S (fun n => j n (S n)) (fun n => (h n (S n)).1)
  intro x
  obtain ⟨i,rfl⟩ := ha x
  exact ⟨i+1,(h i (S i)).2⟩

end MO176296.MField

namespace MO176296

/-- Every countable field of characteristic 5 is a quotient of a
characteristic-zero Noetherian domain. -/
theorem fieldLift (K : Type) [Field K] [Countable K] [CharP K 5] : Liftable K := by
  obtain ⟨a,ha⟩ := exists_surjective_nat K
  exact MField.chain a ha

end MO176296

/-! ## Flags, actions and regularity hypotheses -/

namespace MO176296

/-- A nilpotent thickening with a finite flag of rank-one factors.
The last nonzero factor remembers the integer five. -/
structure Flag {R B : Type} [CommRing R] [CommRing B] (ρ : R →+* B) (n : ℕ) where
  onto : Function.Surjective ρ
  pos : 0 < n
  F : ℕ → Ideal R
  gen : ℕ → R
  top : F 0 = ⊤
  ker : F 1 = RingHom.ker ρ
  bot : F (n+1) = ⊥
  step : ∀ i, i ≤ n → F (i+1) ≤ F i
  first : gen 0 = 1
  last : gen n = 5
  span : ∀ i, i ≤ n → ∀ x : R, x ∈ F i ↔ ∃ a : R, x - a * gen i ∈ F (i+1)
  faithful : ∀ i, i ≤ n → ∀ a : R, a * gen i ∈ F (i+1) ↔ ρ a = 0

abbrev Six := Fin 3 ⊕ Fin 3

/-- Three endomorphisms satisfying the required relations. -/
structure Moves (P : Type) [CommRing P] where
  X : P →+* P
  U : P →+* P
  Z : P →+* P
  XU : ∀ a, X (U a) = U (U (X a))
  U5 : ∀ a, U (U (U (U (U a)))) = a
  Z2 : ∀ a, Z (Z a) = a
  ZX : ∀ a, Z (X a) = X (Z a)
  ZU : ∀ a, Z (U a) = U (Z a)

def Moves.Fixed {P : Type} [CommRing P] (g : Moves P) (a : P) : Prop :=
  g.X a = a ∧ g.U a = a ∧ g.Z a = a

structure LinearData {P : Type} [CommRing P] (v : Six → P) (g : Moves P) : Prop where
  Xx : ∀ i, g.X (v (.inl i)) = 2 * v (.inl i)
  Xy : ∀ i, g.X (v (.inr i)) = v (.inr i)
  Ux : ∀ i, g.U (v (.inl i)) = v (.inl i)
  Uy : ∀ i, g.U (v (.inr i)) = v (.inr i) + v (.inl i)
  sign : ∀ i, g.Z (v i) = -v i
  proper : (1 : P) ∉ Ideal.span (Set.range v)
  koszul : ∀ r : Six → P, (∑ i, r i * v i) = 0 →
    ∃ a : Six → Six → P, (∀ i j, a i j = -a j i) ∧ ∀ i, r i = ∑ j, a i j * v j

structure Triple {P : Type} [CommRing P] (d : Fin 3 → P) : Prop where
  nz : ∀ i, d i ≠ 0
  reg2 : ∀ N : ℕ, ∀ x, d 0 ^ N ∣ d 1 ^ N * x → d 0 ^ N ∣ x
  reg3 : ∀ N : ℕ, ∀ x, d 2 ^ N * x ∈ Ideal.span ({d 0 ^ N,d 1 ^ N} : Set P) →
    x ∈ Ideal.span ({d 0 ^ N,d 1 ^ N} : Set P)

structure Block {B P : Type} [CommRing B] [CommRing P] (φ : B →+* P) where
  inj : Function.Injective φ
  v : Six → P
  g : Moves P
  lin : LinearData v g
  fix : ∀ b, g.Fixed (φ b)
  whole : ∀ S : Subring P, (∀ b, φ b ∈ S) → (∀ i, v i ∈ S) → ∀ x : P, x ∈ S
  a : Fin 3 → B
  b : Fin 3 → B
  c : Fin 3 → Fin 3 → B
  e : Fin 3 → Fin 3 → B
  ha : ∀ i, φ (a i) = v (.inl i)^4
  hb : ∀ i, φ (b i) = (v (.inr i)^5 - v (.inl i)^4 * v (.inr i))^2
  hc : ∀ i j, φ (c i j) = v (.inl i)^3 * v (.inl j)
  he : ∀ i j, φ (e i j) = v (.inl i)^3 *
    (v (.inl i) * v (.inr j) - v (.inl j) * v (.inr i)) *
    (v (.inr i)^5 - v (.inl i)^4 * v (.inr i))
  reg : Triple (fun i => φ (a i * b i))

end MO176296

/-! ## Spreading a flag from a hypothetical cover -/

namespace MO176296.MSpread

variable {D : Type} [CommRing D] {I : Ideal D}

/-- An ideal contracted from the localization at I. -/
def Saturated (I K : Ideal D) : Prop :=
  ∀ a x : D, a ∉ I → a * x ∈ K → x ∈ K

lemma prime_sat (hI : I.IsPrime) : Saturated I I :=
  fun _ _ ha hx => (hI.mul_mem_iff_mem_or_mem.mp hx).resolve_left ha

/-- Noetherian induction clears the denominators of a saturation all at once. -/
lemma enlarge [IsNoetherianRing D] (hI : I.IsPrime) (J : Ideal D) :
    ∃ K : Ideal D, J ≤ K ∧ Saturated I K ∧ ∃ s ∉ I, ∀ x ∈ K, s * x ∈ J := by
  induction J using IsNoetherian.induction with
  | _ J ih =>
    by_cases hJ : Saturated I J
    · exact ⟨J, le_rfl, hJ, 1, hI.one_notMem, fun x hx => by simpa using hx⟩
    unfold Saturated at hJ
    push Not at hJ
    obtain ⟨a, x, ha, hax, hx⟩ := hJ
    let L := J.colon {a}
    have hl (y : D) : y ∈ L ↔ a * y ∈ J := by
      rw [show L = J.colon {a} from rfl, Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]
    have hlt : J < L := by
      refine lt_of_le_not_ge (fun y hy => (hl y).mpr (J.smul_mem a hy)) ?_
      exact fun h => hx (h ((hl x).mpr hax))
    obtain ⟨K, hK, hsat, s, hs, hmul⟩ := ih L hlt
    refine ⟨K, hlt.le.trans hK, hsat, a * s, hI.mul_notMem ha hs, ?_⟩
    intro y hy
    rw [mul_assoc]
    exact (hl _).mp (hmul y hy)

/-- Artin–Rees for the principal ideal (z) makes it possible to put z
at the bottom, with annihilator exactly I, without choosing a generic basis. -/
lemma bottom [IsDomain D] [IsNoetherianRing D] (hI : I.IsPrime) {z : D} (hz : z ≠ 0) :
    ∃ (m : ℕ) (K : Ideal D), I ^ m ≤ K ∧ K ≤ I ∧ Saturated I K ∧
      ∀ a : D, a * z ∈ K ↔ a ∈ I := by
  let V : Ideal D := Ideal.span {z}
  have hzV : z ∈ V := Ideal.subset_span (Set.mem_singleton _)
  obtain ⟨k, hk⟩ := I.exists_pow_inf_eq_pow_smul V
  have har : I ^ (k + 1) ⊓ V ≤ I * V := by
    have e := hk (k + 1) k.le_succ
    rw [smul_eq_mul, ← Ideal.one_eq_top, mul_one, Nat.add_sub_cancel_left, pow_one,
      smul_eq_mul] at e
    rw [e]
    exact Ideal.mul_mono le_rfl inf_le_right
  let J := I ^ (k + 1) ⊔ I * V
  have hann (a : D) (ha : a * z ∈ J) : a ∈ I := by
    obtain ⟨b, hb, c, hc, e⟩ := Submodule.mem_sup.mp ha
    have hbV : b ∈ V := by
      rw [eq_sub_of_add_eq e]
      exact V.sub_mem (V.mul_mem_left a hzV) (Ideal.mul_le_right hc)
    obtain ⟨d, hd, he⟩ := Ideal.mem_mul_span_singleton.mp
      ((I * V).add_mem (har ⟨hb, hbV⟩) hc)
    exact (mul_right_cancel₀ hz (he.trans e)) ▸ hd
  obtain ⟨K, hK, hsat, s, hs, hmul⟩ := enlarge hI J
  have hiff (a : D) : a * z ∈ K ↔ a ∈ I := by
    constructor
    · intro ha
      apply prime_sat hI s a hs
      apply hann
      rw [mul_assoc]
      exact hmul _ ha
    · exact fun ha => hK ((show I * V ≤ J from le_sup_right) (Ideal.mul_mem_mul ha hzV))
  exact ⟨k + 1, K, le_sup_left.trans hK,
    fun a ha => (hiff a).mp (K.mul_mem_right z ha), hsat, hiff⟩

/-- A nonzero last power in I/K supplies the next generator. -/
lemma generator {K : Ideal D} (hsat : Saturated I K) (hlt : K < I)
    {m : ℕ} (hp : I ^ m ≤ K) :
    ∃ g ∈ I, ∀ a : D, a * g ∈ K ↔ a ∈ I := by
  induction m with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top] at hp
    exact (hlt.not_ge (le_top.trans hp)).elim
  | succ m ih =>
    by_cases hm : I ^ m ≤ K
    · exact ih hm
    have hm0 : m ≠ 0 := by
      intro e
      subst m
      exact hlt.not_ge (by simpa using hp)
    obtain ⟨g, hg, hgK⟩ := SetLike.not_le_iff_exists.mp hm
    refine ⟨g, Ideal.pow_le_self hm0 hg, fun a => ⟨?_, ?_⟩⟩
    · exact fun ha => by_contra fun h => hgK (hsat a g h ha)
    · rw [pow_succ'] at hp
      exact fun ha => hp (Ideal.mul_mem_mul ha hg)

end MO176296.MSpread

namespace MO176296.MSpread

variable {D : Type} [CommRing D] {I K L : Ideal D} {g s t : D} {n : ℕ}

/-- A cyclic layer after inverting s, with the annihilator already exact over D. -/
structure Layer (I L K : Ideal D) (g s : D) : Prop where
  step : K ≤ L
  mem : g ∈ L
  sat : Saturated I K
  faithful : ∀ a : D, a * g ∈ K ↔ a ∈ I
  clear : ∀ x ∈ L, s * x ∈ K ⊔ Ideal.span {g}

lemma Layer.weaken (H : Layer I L K g s) (h : s ∣ t) : Layer I L K g t := by
  refine { H with clear := ?_ }
  intro x hx
  obtain ⟨c, rfl⟩ := h
  rw [mul_comm s, mul_assoc]
  exact (K ⊔ Ideal.span {g}).mul_mem_left c (H.clear x hx)

lemma grow [IsNoetherianRing D] (hI : I.IsPrime) (hK : K ≤ I)
    (hsat : Saturated I K) (hg : g ∈ I) (hann : ∀ a : D, a * g ∈ K ↔ a ∈ I) :
    ∃ L : Ideal D, K < L ∧ L ≤ I ∧ Saturated I L ∧ ∃ s ∉ I, Layer I L K g s := by
  obtain ⟨L, hL, hsL, s, hs, hmul⟩ := enlarge hI (K ⊔ Ideal.span {g})
  have hKL : K ≤ L := le_sup_left.trans hL
  have hgL : g ∈ L := L.span_singleton_le_iff_mem.mp (le_sup_right.trans hL)
  have hlt : K < L := by
    refine lt_of_le_not_ge hKL fun h => hI.one_notMem ((hann 1).mp ?_)
    simpa using h hgL
  have hle : K ⊔ Ideal.span {g} ≤ I := sup_le hK (I.span_singleton_le_iff_mem.mpr hg)
  exact ⟨L, hlt, fun x hx => prime_sat hI s x hs (hle (hmul x hx)), hsL, s, hs,
    hKL, hgL, hsat, hann, hmul⟩

/-- Descending chain over D whose layers have one common denominator. -/
structure Chain (I K : Ideal D) (n : ℕ) where
  F : ℕ → Ideal D
  gen : ℕ → D
  s : D
  hs : s ∉ I
  top : F 0 = ⊤
  ker : F 1 = I
  bot : F (n + 1) = K
  first : gen 0 = 1
  layer : ∀ i, i ≤ n → Layer I (F i) (F (i+1)) (gen i) s

lemma Chain.bot_le (C : Chain I K n) (i : ℕ) (hi : i ≤ n + 1) : K ≤ C.F i := by
  induction hi using Nat.decreasingInduction with
  | self => exact C.bot.ge
  | of_succ i h ih => exact ih.trans (C.layer i (Nat.le_of_lt_succ h)).step

lemma base (hI : I.IsPrime) : Nonempty (Chain I I 0) := by
  refine ⟨⟨fun i => if i = 0 then ⊤ else I, fun _ => 1, 1, hI.one_notMem,
    rfl, rfl, rfl, rfl, ?_⟩⟩
  intro i hi
  have : i = 0 := Nat.eq_zero_of_le_zero hi
  subst i
  change Layer I ⊤ I 1 1
  refine ⟨le_top, Submodule.mem_top, prime_sat hI, fun a => by rw [mul_one], ?_⟩
  intro x _
  exact (show Ideal.span {(1 : D)} ≤ I ⊔ Ideal.span {1} from le_sup_right)
    (Ideal.mem_span_singleton'.mpr ⟨x, by simp⟩)

lemma Chain.snoc (C : Chain I L n) (hI : I.IsPrime) (ht : t ∉ I)
    (H : Layer I L K g t) : ∃ C' : Chain I K (n + 1), C'.gen (n + 1) = g := by
  let F := Function.update C.F (n + 2) K
  let f := Function.update C.gen (n + 1) g
  have hF (i : ℕ) (hi : i ≤ n + 1) : F i = C.F i :=
    Function.update_of_ne (by omega) _ _
  have hf (i : ℕ) (hi : i ≤ n) : f i = C.gen i :=
    Function.update_of_ne (by omega) _ _
  have hK : F (n + 2) = K := Function.update_self _ _ _
  have hg : f (n + 1) = g := Function.update_self _ _ _
  have hstep : ∀ i, i ≤ n + 1 → Layer I (F i) (F (i+1)) (f i) (C.s * t) := by
    intro i hi
    rw [hF i hi]
    rcases hi.eq_or_lt with rfl | h
    · rw [C.bot, hK, hg]
      exact H.weaken (dvd_mul_left _ _)
    · rw [hF (i + 1) h, hf i (Nat.le_of_lt_succ h)]
      exact (C.layer i (Nat.le_of_lt_succ h)).weaken (dvd_mul_right _ _)
  exact ⟨⟨F, f, C.s * t, hI.mul_notMem C.hs ht, (hF 0 (by omega)).trans C.top,
    (hF 1 (by omega)).trans C.ker, hK, (hf 0 (by omega)).trans C.first, hstep⟩, hg⟩

/-- Ascend through saturated ideals, appending a rank-one layer on the way back. -/
lemma chain [IsNoetherianRing D] (hI : I.IsPrime) (K : Ideal D) (hK : K ≤ I)
    (hsat : Saturated I K) {m : ℕ} (hp : I ^ m ≤ K) :
    ∃ n, Nonempty (Chain I K n) := by
  induction K using IsNoetherian.induction with
  | _ K ih =>
    rcases eq_or_lt_of_le hK with he | hlt
    · rw [he]
      exact ⟨0, base hI⟩
    obtain ⟨g, hg, hann⟩ := generator hsat hlt hp
    obtain ⟨L, hKL, hL, hsatL, s, hs, H⟩ := grow hI hK hsat hg hann
    obtain ⟨n, ⟨C⟩⟩ := ih L hKL hL hsatL (hp.trans hKL.le)
    obtain ⟨C', _⟩ := C.snoc hI hs H
    exact ⟨n + 1, ⟨C'⟩⟩

lemma build [IsDomain D] [IsNoetherianRing D] [CharZero D] (hI : I.IsPrime)
    (h5 : (5 : D) ∈ I) :
    ∃ (K : Ideal D) (n : ℕ) (C : Chain I K n), 0 < n ∧ C.gen n = 5 := by
  obtain ⟨m, K, hp, hK, hsat, hann⟩ := bottom hI (by norm_num : (5 : D) ≠ 0)
  obtain ⟨L, hKL, hL, hsatL, s, hs, H⟩ := grow hI hK hsat h5 hann
  obtain ⟨n, ⟨C⟩⟩ := chain hI L hL hsatL (hp.trans hKL.le)
  obtain ⟨C', hlast⟩ := C.snoc hI hs H
  exact ⟨K, n + 1, C', n.succ_pos, hlast⟩

end MO176296.MSpread

namespace MO176296.MSpread

variable {D R B : Type} [CommRing D] [CommRing R] [CommRing B]
  {I K L : Ideal D} {g s : D} {n : ℕ} {π : D →+* R} {ρ : R →+* B}

/-- Properties needed from the map to the localized quotient. -/
structure Descent (I K : Ideal D) (s : D) (π : D →+* R) (ρ : R →+* B) : Prop where
  onto : Function.Surjective ρ
  unit : IsUnit (π s)
  frac : ∀ y : R, ∃ (m : ℕ) (x : D), y * π s ^ m = π x
  ker : ∀ x : D, ρ (π x) = 0 ↔ x ∈ I
  bot : K.map π = ⊥
  reflect : ∀ M : Ideal D, K ≤ M → Saturated I M → ∀ x : D, π x ∈ M.map π ↔ x ∈ M

lemma Layer.span_map (H : Layer I L K g s) (hu : IsUnit (π s)) (x : R) :
    x ∈ L.map π ↔ ∃ a : R, x - a * π g ∈ K.map π := by
  constructor
  · have hle : L.map π ≤ K.map π ⊔ Ideal.span {π g} := by
      rw [Ideal.map_le_iff_le_comap]
      intro y hy
      rw [Ideal.mem_comap, ← Ideal.unit_mul_mem_iff_mem _ hu, ← map_mul]
      simpa only [Ideal.map_sup, Ideal.map_span, Set.image_singleton] using
        Ideal.mem_map_of_mem π (H.clear y hy)
    intro hx
    obtain ⟨b, hb, c, hc, e⟩ := Submodule.mem_sup.mp (hle hx)
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hc
    exact ⟨a, by rw [ha, ← e, add_sub_cancel_right]; exact hb⟩
  · rintro ⟨a, ha⟩
    have hb : x - a * π g ∈ L.map π := Ideal.map_mono H.step ha
    simpa only [sub_add_cancel] using
      (L.map π).add_mem hb ((L.map π).mul_mem_left a (Ideal.mem_map_of_mem π H.mem))

lemma Descent.faithful (δ : Descent I K s π ρ) {M : Ideal D} (hle : K ≤ M)
    (H : Layer I L M g s) (y : R) :
    y * π g ∈ M.map π ↔ ρ y = 0 := by
  obtain ⟨m, x, hx⟩ := δ.frac y
  have hu := δ.unit.pow m
  rw [← RingHom.mem_ker, ← (M.map π).mul_unit_mem_iff_mem hu,
    ← (RingHom.ker ρ).mul_unit_mem_iff_mem hu, mul_right_comm y (π g), hx,
    ← map_mul, δ.reflect M hle H.sat, H.faithful, RingHom.mem_ker, δ.ker]

lemma Chain.toFlag (C : Chain I K n) (hn : 0 < n) (hlast : C.gen n = 5)
    (δ : Descent I K C.s π ρ) : Nonempty (Flag ρ n) := by
  have faithful (i : ℕ) (hi : i ≤ n) (y : R) :
      y * π (C.gen i) ∈ (C.F (i + 1)).map π ↔ ρ y = 0 :=
    δ.faithful (C.bot_le _ (Nat.succ_le_succ hi)) (C.layer i hi) y
  refine ⟨{
    onto := δ.onto
    pos := hn
    F := fun i => (C.F i).map π
    gen := fun i => π (C.gen i)
    top := by rw [C.top, Ideal.map_top]
    ker := ?_
    bot := by rw [C.bot, δ.bot]
    step := fun i hi => Ideal.map_mono (C.layer i hi).step
    first := by rw [C.first, map_one]
    last := by rw [hlast, map_ofNat]
    span := fun i hi => (C.layer i hi).span_map δ.unit
    faithful := faithful }⟩
  ext x
  simpa only [C.first, map_one, mul_one, RingHom.mem_ker] using faithful 0 n.zero_le x

end MO176296.MSpread

namespace MO176296

namespace MSpread

variable {D A : Type} [CommRing D] [CommRing A] {I M K : Ideal D} {s : D}

/-- Extending the saturated ideals to the principal open and then quotienting
by a smaller ideal preserves membership of all elements of D. -/
lemma reflect (hI : I.IsPrime) (hs : s ∉ I) (hsat : Saturated I M)
    (U : Type) [CommRing U] [Algebra D U] [IsLocalization.Away s U]
    (J : Ideal U) (hJ : J ≤ M.map (algebraMap D U)) :
    ∀ x : D, ((Ideal.Quotient.mk J).comp (algebraMap D U)) x ∈
      M.map ((Ideal.Quotient.mk J).comp (algebraMap D U)) ↔ x ∈ M := by
  have hker : RingHom.ker (Ideal.Quotient.mk J) ≤ M.map (algebraMap D U) :=
    fun _ hx => hJ (Ideal.Quotient.eq_zero_iff_mem.mp hx)
  intro x
  rw [RingHom.comp_apply, ← Ideal.map_map, ← Ideal.mem_comap,
    Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, sup_eq_left.mpr hker,
    IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers s)]
  constructor
  · rintro ⟨_, ⟨m, rfl⟩, hx⟩
    exact hsat _ x (fun h => hs (hI.mem_of_pow_mem m h)) hx
  · exact fun hx => ⟨1, one_mem _, by rwa [one_mul]⟩

lemma descend [IsDomain A] (f : D →+* A) (hf : Function.Surjective f)
    (hs : f s ≠ 0) (hK : K ≤ RingHom.ker f) :
    ∃ (R : Type) (_ : CommRing R) (π : D →+* R) (ρ : R →+* Localization.Away (f s)),
      Descent (RingHom.ker f) K s π ρ := by
  let U := Localization.Away s
  let j := algebraMap D U
  let F := Localization.awayMap f s
  have hF : Function.Surjective F := by
    apply Localization.awayMap_surjective_iff.mpr
    intro a
    obtain ⟨b, hb⟩ := hf a
    exact ⟨b, 0, by simpa using hb⟩
  have he (x : D) : F (j x) = algebraMap A (Localization.Away (f s)) (f x) :=
    IsLocalization.map_eq _ _
  have hker (x : D) : F (j x) = 0 ↔ x ∈ RingHom.ker f := by
    rw [he, RingHom.mem_ker, IsLocalization.map_eq_zero_iff (Submonoid.powers (f s))]
    constructor
    · rintro ⟨⟨_, n, rfl⟩, h⟩
      exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero n hs)
    · exact fun hx => ⟨1, by simp [hx]⟩
  let J := K.map j
  have hJ : J ≤ RingHom.ker F :=
    Ideal.map_le_iff_le_comap.mpr (fun x hx => (hker x).mpr (hK hx))
  let q := Ideal.Quotient.mk J
  let ρ := Ideal.Quotient.lift J F (fun _ ha => hJ ha)
  refine ⟨U ⧸ J, inferInstance, q.comp j, ρ, ?_⟩
  refine ⟨Ideal.Quotient.lift_surjective_of_surjective J _ hF,
    IsUnit.map q (IsLocalization.Away.algebraMap_isUnit (S := U) s), ?_, hker, ?_, ?_⟩
  · intro y
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨m, x, e⟩ := IsLocalization.Away.surj s w
    exact ⟨m, x, by simpa only [RingHom.comp_apply, map_mul, map_pow, q, j] using congrArg q e⟩
  · apply (Ideal.map_eq_bot_iff_le_ker _).mpr
    exact fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem j hx)
  · intro M hKM hsat
    exact reflect (RingHom.ker_isPrime f) hs hsat U J (Ideal.map_mono hKM)

end MSpread

theorem spread {A : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A] [CharP A 5]
    (h : Liftable A) : ∃ s : A, s ≠ 0 ∧ ∃ (R : Type) (_ : CommRing R)
      (ρ : R →+* Localization.Away s) (n : ℕ), Nonempty (Flag ρ n) := by
  obtain ⟨D, dc, dd, dn, d0, f, hf⟩ := h
  have h5 : (5 : D) ∈ RingHom.ker f := by
    rw [RingHom.mem_ker, map_ofNat]
    simpa using CharP.cast_eq_zero A 5
  obtain ⟨K, n, C, hn, hlast⟩ := MSpread.build (RingHom.ker_isPrime f) h5
  have hK : K ≤ RingHom.ker f := (C.bot_le 1 (by omega)).trans C.ker.le
  obtain ⟨R, r, π, ρ, δ⟩ := MSpread.descend (s := C.s) f hf C.hs hK
  exact ⟨f C.s, C.hs, R, r, ρ, n, C.toFlag hn hlast δ⟩

end MO176296

/-! ## Identities for a single block -/

/-!
Explicit characteristic-five polynomial identities for the three charts of
the counterexample to MathOverflow 176296. No passage to a field is required.
-/
namespace MO176296.Chart
variable {R : Type} [CommRing R]
def z (x y : R) := y^5 - x^4*y
def a (x : R) := x^4
def b (x y : R) := (z x y)^2
def c (x u : R) := x^3*u
def e (x y u v : R) := x^3 * (x*v-u*y) * z x y
def w (a b u v : R) := u^5 + b^2*v^5 - a*u^4*v
def t (x y u v : R) := u*y + v*z x y

theorem chartCoefficients (x y u v : R) :
    c x (u*x) = a x * u ∧
    e x y (u*x) (t x y u v) = a x * b x y * v := by
  unfold c e a b t
  constructor <;> ring

theorem reconstruct (x y x' y' u v : R) (ha : IsUnit (a x)) (hb : IsUnit (b x y))
    (hc : c x x' = a x * u) (he : e x y x' y' = a x * b x y * v) :
    x' = u*x ∧ y' = t x y u v := by
  have h1 : x' = u*x := by
    apply ha.mul_left_cancel
    calc
      a x * x' = x * c x x' := by unfold a c; ring
      _ = _ := by rw [hc]; ring
  subst x'
  refine ⟨rfl, ?_⟩
  apply (ha.mul hb).mul_left_cancel
  calc
    a x * b x y * y' = a x * b x y * (u*y) + e x y (u*x) y' * z x y := by
      unfold a b e; ring
    _ = _ := by rw [he]; unfold t; ring

theorem fixedZ (x y u v : R) :
    a (-x) = a x ∧ b (-x) (-y) = b x y ∧
    c (-x) (-u) = c x u ∧ e (-x) (-y) (-u) (-v) = e x y u v := by
  unfold a b c e z
  repeat' apply And.intro
  all_goals ring

variable [CharP R 5]
local instance fivePrime : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem five : (5 : R) = 0 := by
  simpa using (CharP.cast_eq_zero R 5)

theorem fixedX (x y u v : R) :
    a (2*x) = a x ∧ b (2*x) y = b x y ∧
    c (2*x) (2*u) = c x u ∧ e (2*x) y (2*u) v = e x y u v := by
  have h : (2 : R)^4 = 1 := by
    calc
      (2 : R)^4 = 3*5+1 := by norm_num
      _ = _ := by rw [five]; ring
  have hx : (2*x)^4 = x^4 := by rw [mul_pow,h,one_mul]
  have hz : z (2*x) y = z x y := by unfold z; rw [hx]
  unfold a b c e
  rw [hx,hz]
  refine ⟨rfl,rfl,?_,?_⟩
  · calc
      (2*x)^3*(2*u) = 2^4*x^3*u := by ring
      _ = _ := by rw [h]; ring
  · calc
      (2*x)^3*(2*x*v-2*u*y)*z x y = 2^4*(x^3*(x*v-u*y)*z x y) := by ring
      _ = _ := by rw [h]; ring

theorem fixedU (x y u v : R) :
    a x = a x ∧ b x (y+x) = b x y ∧
    c x u = c x u ∧ e x (y+x) u (v+u) = e x y u v := by
  have h : z x (y+x) = z x y := by
    unfold z
    rw [add_pow_char y x 5]
    ring
  unfold b e
  rw [h]
  refine ⟨rfl,rfl,rfl,?_⟩
  ring

theorem zReconstruct (x y u v : R) :
    z (u*x) (t x y u v) = w (a x) (b x y) u v * z x y := by
  unfold t z w a b
  unfold z
  rw [add_pow_char _ _ 5]
  ring

theorem chartGenerators (x y u v u' v' : R) :
    a (u*x) = a x * u^4 ∧
    b (u*x) (t x y u v) = b x y * w (a x) (b x y) u v ^ 2 ∧
    c (u*x) (u'*x) = a x * u^3 * u' ∧
    e (u*x) (t x y u v) (u'*x) (t x y u' v') =
      a x * b x y * u^3 * (u*v'-u'*v) * w (a x) (b x y) u v := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold a; ring
  · change z (u*x) (t x y u v) ^ 2 = _
    rw [zReconstruct]
    change _ = z x y ^ 2 * _
    ring
  · unfold a c; ring
  · unfold e
    rw [zReconstruct]
    unfold a b t
    ring

end MO176296.Chart

/-! ## The local form of a block -/

namespace MO176296
open MvPolynomial

/-- Invariant generators in an arbitrary ring. -/
abbrev Gen := (Fin 3 ⊕ Fin 3) ⊕ ((Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3))

def invGen {P : Type} [CommRing P] (v : Six → P) : Gen → P
  | .inl (.inl i) => Chart.a (v (.inl i))
  | .inl (.inr i) => Chart.b (v (.inl i)) (v (.inr i))
  | .inr (.inl (i,j)) => Chart.c (v (.inl i)) (v (.inl j))
  | .inr (.inr (i,j)) => Chart.e (v (.inl i)) (v (.inr i)) (v (.inl j)) (v (.inr j))

abbrev BasePoly (T : Type) [CommRing T] := MvPolynomial Six T

noncomputable def Piece (T : Type) [CommRing T] : Subalgebra T (BasePoly T) :=
  Algebra.adjoin T (Set.range (invGen (MvPolynomial.X (R:=T))))

structure LocalPiece {B T : Type} [CommRing B] [CommRing T]
    (U : Submonoid (BasePoly T)) (φ : B →+* Localization U) : Prop where
  inj : Function.Injective φ
  nz : ∀ u ∈ U, MvPolynomial.constantCoeff u ≠ 0
  inside : ∀ u ∈ U, u ∈ Piece T
  generators : ∀ a ∈ Piece T, ∃ b, φ b = algebraMap (BasePoly T) (Localization U) a
  denominator : ∀ u ∈ U, ∃ b, φ b * algebraMap (BasePoly T) (Localization U) u = 1
  fractions : ∀ b : B, ∃ a ∈ Piece T, ∃ u ∈ U,
    φ b * algebraMap (BasePoly T) (Localization U) u = algebraMap (BasePoly T) (Localization U) a

end MO176296

/-! ## Noetherianity by localization and stabilization -/

namespace MO176296.MNag
open Filter
open scoped nonZeroDivisors

variable {R : Type} [CommRing R] [IsDomain R] (p : ℕ → R →+* R)

def good : Submonoid R where
  carrier := {x | ∀ i, p i x ≠ 0}
  one_mem' := fun i => by rw [map_one]; exact one_ne_zero
  mul_mem' {x y} hx hy i := by rw [map_mul]; exact mul_ne_zero (hx i) (hy i)

theorem good_le : good p ≤ R⁰ := by
  intro x hx
  refine mem_nonZeroDivisors_iff_ne_zero.mpr fun h => hx 0 ?_
  rw [h, map_zero]

/-- A fresh block separates the two summands even after any other block is killed. -/
theorem avoid (fin : ∀ x, ∀ᶠ i in atTop, p i x = x)
    (comm : ∀ i j x, p i (p j x) = p j (p i x))
    (mark : ∀ j, ∃ a, a ≠ 0 ∧ p j a = 0 ∧ ∀ i, i ≠ j → p i a = a)
    (I : Ideal R) (hI : ∀ i, ∃ x ∈ I, p i x ≠ 0) :
    ∃ x ∈ I, x ∈ good p := by
  obtain ⟨x, hx, hx'⟩ := hI 0
  have hx0 : x ≠ 0 := fun h => hx' (by rw [h, map_zero])
  obtain ⟨N, hN⟩ := eventually_atTop.mp (fin x)
  let K := fun i => RingHom.ker (p i)
  have h : ¬ (I : Set R) ⊆ ⋃ i ∈ (↑(Finset.range N) : Set ℕ), (K i : Set R) := by
    rw [Ideal.subset_union_prime (f := K) 0 0 (fun i _ _ _ => RingHom.ker_isPrime (p i))]
    rintro ⟨i, _, hi⟩
    obtain ⟨y, hy, hy'⟩ := hI i
    exact hy' (hi hy)
  obtain ⟨y, hy, hy'⟩ := Set.not_subset.mp h
  obtain ⟨j, hjx⟩ := (fin x).exists
  obtain ⟨a, ha, hja, hai⟩ := mark j
  refine ⟨x + a*y, I.add_mem hx (I.mul_mem_left _ hy), ?_⟩
  intro i he
  rw [map_add, map_mul] at he
  have hix : p i x = 0 := by
    have h' := congrArg (p j) he
    rwa [map_add, map_mul, comm j i x, comm j i a, hjx, hja,
      map_zero, zero_mul, add_zero, map_zero] at h'
  have hij : i ≠ j := fun e => hx0 (hjx.symm.trans (e ▸ hix))
  have hi : i < N := lt_of_not_ge fun hn => hx0 ((hN i hn).symm.trans hix)
  rw [hix, zero_add, hai i hij] at he
  exact hy' (Set.mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hi,
    (mul_eq_zero.mp he).resolve_left ha⟩)

/-- Contract an ascending chain. A single nonzero member leaves only finitely
many localizations in which stabilization still needs to be checked. -/
theorem chain (fin : ∀ x, ∀ᶠ i in atTop, p i x = x)
    (comm : ∀ i j x, p i (p j x) = p j (p i x))
    (mark : ∀ j, ∃ a, a ≠ 0 ∧ p j a = 0 ∧ ∀ i, i ≠ j → p i a = a)
    (loc : ∀ i, ∃ S : Submonoid R, (∀ x ∈ S, p i x ≠ 0) ∧ IsNoetherianRing (Localization S)) :
    IsNoetherianRing (Localization (good p)) := by
  rw [isNoetherianRing_iff, ← monotone_stabilizes_iff_noetherian]
  intro f
  let A := Localization (good p)
  let e := IsLocalization.orderEmbedding (good p) A
  let J : ℕ →o Ideal R := e.toOrderHom.comp f
  by_cases h : ∀ k, J k = ⊥
  · exact ⟨0, fun m _ => e.injective ((h 0).trans (h m).symm)⟩
  obtain ⟨k, hk⟩ := not_forall.mp h
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  obtain ⟨N, hN⟩ := eventually_atTop.mp (fin x)
  have stab (i : ℕ) : ∀ᶠ m : ℕ in atTop, ∀ j ≥ m, ∀ z ∈ J j,
      ∃ t, t*z ∈ J m ∧ p i t ≠ 0 := by
    obtain ⟨S, hS, hno⟩ := loc i
    let L := Localization S
    let F : ℕ →o Ideal L := ⟨fun n => Ideal.map (algebraMap R L) (J n),
      fun _ _ h => Ideal.map_mono (J.monotone h)⟩
    obtain ⟨b, hb⟩ := monotone_stabilizes_iff_noetherian.mpr hno F
    filter_upwards [eventually_ge_atTop b] with m hm j hj z hz
    have hz' : algebraMap R L z ∈ F m := by
      rw [← hb m hm, hb j (hm.trans hj)]
      exact Ideal.mem_map_of_mem _ hz
    obtain ⟨t, ht, htz⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff S L (J m) z).mp hz'
    exact ⟨t, htz, hS _ ht⟩
  obtain ⟨m, hkm, hm⟩ := ((eventually_ge_atTop k).and
    ((eventually_all_finite (Set.finite_Iio N)).mpr (fun i _ => stab i))).exists
  refine ⟨m, fun j hj => le_antisymm (f.monotone hj) (e.le_iff_le.mp ?_)⟩
  change J j ≤ J m
  intro z hz
  -- The colon ideal meets each block complement. Avoidance gives a unit after localization.
  have hi (i : ℕ) : ∃ t ∈ (J m).colon (Ideal.span {z} : Ideal R), p i t ≠ 0 := by
    by_cases h : i < N
    · obtain ⟨t, ht, ht'⟩ := hm i h j hj z hz
      exact ⟨t, Ideal.mem_colon_span_singleton.mpr ht, ht'⟩
    · refine ⟨x, Ideal.mem_colon_span_singleton.mpr
        (Ideal.mul_mem_right z (J m) (J.monotone hkm hx)), ?_⟩
      rwa [hN i (le_of_not_gt h)]
  obtain ⟨t, ht, ht'⟩ := avoid p fin comm mark _ hi
  have htz : algebraMap R A (t * z) ∈ f m := Ideal.mem_colon_span_singleton.mp ht
  rw [map_mul] at htz
  exact (Ideal.unit_mul_mem_iff_mem (f m)
    (IsLocalization.map_units A (⟨t, ht'⟩ : good p))).mp htz

/-- Invert the nonzero coefficients of a finite type algebra. -/
theorem genericNoetherian {T S : Type} [CommRing T] [IsDomain T] [CommRing S]
    {f : T →+* S} (hf : f.FiniteType) : IsNoetherianRing (Localization (T⁰.map f)) := by
  have h := RingHom.finiteType_localizationPreserves f T⁰ (FractionRing T)
    (Localization (T⁰.map f)) hf
  let g : FractionRing T →+* Localization (T⁰.map f) :=
    IsLocalization.map _ f (Submonoid.le_comap_map T⁰)
  exact @Algebra.FiniteType.isNoetherianRing (FractionRing T) _ _ _ g.toAlgebra h inferInstance

end MO176296.MNag

/-! ## Countably many independent blocks -/

namespace MO176296.MNag
open MvPolynomial Filter
noncomputable section

abbrev Ambient := MvPolynomial (ℕ × Six) (ZMod 5)

def varAt (n : ℕ) (i : Six) : Ambient := X (n, i)

def blockGen (n : ℕ) : Gen → Ambient := invGen (varAt n)

/-- The prime field is already contained in every subring. -/
def total : Subring Ambient :=
  Subring.closure (Set.range fun z : ℕ × Gen => blockGen z.1 z.2)

abbrev Whole := ↥total

theorem gen_mem (n : ℕ) (g : Gen) : blockGen n g ∈ total :=
  Subring.subset_closure ⟨(n,g), rfl⟩

theorem countableWhole : Countable Whole := by
  have : Countable Ambient := AddMonoidAlgebra.coeff_injective.countable
  infer_instance

theorem map_gen {D E : Type} [CommRing D] [CommRing E] (f : D →+* E)
    (v : Six → D) (g : Gen) : f (invGen v g) = invGen (fun i => f (v i)) g := by
  rcases g with (i|i)|⟨i,j⟩|⟨i,j⟩ <;>
    simp only [invGen, Chart.a, Chart.b, Chart.c, Chart.e, Chart.z,
      map_mul, map_sub, map_pow]

theorem zero_gen {D : Type} [CommRing D] (g : Gen) : invGen (fun _ => (0 : D)) g = 0 := by
  rcases g with (i|i)|⟨i,j⟩|⟨i,j⟩ <;>
    simp [invGen, Chart.a, Chart.b, Chart.c, Chart.e, Chart.z]

def kill (n : ℕ) : Ambient →+* Ambient :=
  eval₂Hom C fun z => if z.1 = n then 0 else X z

theorem kill_X (n : ℕ) (z : ℕ × Six) :
    kill n (X z) = if z.1 = n then 0 else X z := eval₂Hom_X' ..

theorem kill_gen (n m : ℕ) (g : Gen) :
    kill n (blockGen m g) = if m = n then 0 else blockGen m g := by
  simp only [blockGen, map_gen, varAt, kill_X]
  by_cases h : m = n
  · simp only [if_pos h, zero_gen]
  · simp only [if_neg h]
    rfl

theorem kill_preserves (n : ℕ) : total ≤ total.comap (kill n) := by
  apply Subring.closure_le.mpr
  rintro _ ⟨⟨m, g⟩, rfl⟩
  change kill n (blockGen m g) ∈ total
  rw [kill_gen]
  split
  · exact total.zero_mem
  · exact gen_mem m g

def erase (n : ℕ) : Whole →+* Whole :=
  ((kill n).comp total.subtype).codRestrict total (fun x => kill_preserves n x.property)

theorem finite_blocks (x : Whole) : ∀ᶠ i in atTop, erase i x = x := by
  suffices ∀ y : Ambient, ∀ᶠ i in atTop, kill i y = y from
    (this x).mono (fun _ h => Subtype.ext h)
  intro y
  induction y using MvPolynomial.induction_on with
  | C a => exact Eventually.of_forall fun i => eval₂Hom_C ..
  | add f g hf hg =>
    filter_upwards [hf, hg] with i hi hj
    rw [map_add, hi, hj]
  | mul_X f z hf =>
    filter_upwards [hf, eventually_gt_atTop z.1] with i hi hj
    rw [map_mul, hi, kill_X, if_neg hj.ne]

theorem erase_comm (i j : ℕ) (x : Whole) :
    erase i (erase j x) = erase j (erase i x) := by
  have h : (kill i).comp (kill j) = (kill j).comp (kill i) := by
    refine MvPolynomial.ringHom_ext' (RingHom.ext_zmod ..) fun z => ?_
    simp only [RingHom.comp_apply, kill_X, apply_ite (kill _), map_zero]
    split_ifs <;> rfl
  exact Subtype.ext (DFunLike.congr_fun h (x : Ambient))

theorem marker (j : ℕ) :
    ∃ a, a ≠ 0 ∧ erase j a = 0 ∧ ∀ i, i ≠ j → erase i a = a := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let g : Gen := .inl (.inl 0)
  refine ⟨⟨blockGen j g, gen_mem j g⟩, ?_, Subtype.ext ?_, fun i hi => Subtype.ext ?_⟩
  · intro h
    exact pow_ne_zero 4 (X_ne_zero (R := ZMod 5) (j, (Sum.inl 0 : Six)))
      (congrArg Subtype.val h)
  · exact (kill_gen j j g).trans (if_pos rfl)
  · exact (kill_gen i j g).trans (if_neg (Ne.symm hi))

end
end MO176296.MNag

/-! ## Selecting an untouched block -/

namespace MO176296.MNag
open MvPolynomial
open scoped nonZeroDivisors
noncomputable section

variable (n : ℕ)

/-- The image of erasure is the ring of coefficients for block n. -/
abbrev Coeffs := ↥(erase n).range

def inc : Coeffs n →+* Ambient := total.subtype.comp (erase n).range.subtype

theorem inc_inj : Function.Injective (inc n) :=
  total.subtype_injective.comp (erase n).range.subtype_injective

def pack : BasePoly (Coeffs n) →+* Ambient := eval₂Hom (inc n) (varAt n)

theorem pack_C (x : Coeffs n) : pack n (C x) = inc n x := eval₂Hom_C ..

theorem pack_X (i : Six) : pack n (X i) = varAt n i := eval₂Hom_X' ..

theorem pack_gen (g : Gen) : pack n (invGen X g) = blockGen n g := by
  simp only [map_gen, pack_X, blockGen]

/-- Make the chosen six variables formal and put the others in the coefficients. -/
def separate : Ambient →+* BasePoly Ambient :=
  eval₂Hom (C.comp C) fun z => if z.1 = n then X z.2 else C (X z)

theorem separate_X (z : ℕ × Six) :
    separate n (X z) = if z.1 = n then X z.2 else C (X z) := eval₂Hom_X' ..

theorem separate_kill : (separate n).comp (kill n) = C.comp (kill n) := by
  refine MvPolynomial.ringHom_ext' (RingHom.ext_zmod ..) fun z => ?_
  simp only [RingHom.comp_apply, kill_X, apply_ite (separate _), apply_ite C,
    separate_X, map_zero]
  split_ifs <;> rfl

theorem coeff_separate : constantCoeff.comp (separate n) = kill n := by
  refine MvPolynomial.ringHom_ext' (RingHom.ext_zmod ..) fun z => ?_
  simp only [RingHom.comp_apply, separate_X, apply_ite constantCoeff,
    constantCoeff_X, constantCoeff_C, kill_X]

theorem separate_pack : (separate n).comp (pack n) = MvPolynomial.map (inc n) := by
  refine MvPolynomial.ringHom_ext (fun x => ?_) (fun i => ?_)
  · rw [RingHom.comp_apply, pack_C, map_C]
    obtain ⟨y, rfl⟩ := (erase n).rangeRestrict_surjective x
    exact DFunLike.congr_fun (separate_kill n) (y : Ambient)
  · rw [RingHom.comp_apply, pack_X, varAt, separate_X, if_pos rfl, map_X]

theorem pack_inj : Function.Injective (pack n) := by
  intro x y h
  apply MvPolynomial.map_injective (inc n) (inc_inj n)
  rw [← separate_pack n, RingHom.comp_apply, RingHom.comp_apply, h]

def packPiece : Piece (Coeffs n) →+* Ambient :=
  (pack n).comp (Piece (Coeffs n)).val.toRingHom

theorem range_packPiece : (packPiece n).range = total := by
  apply le_antisymm
  · rintro _ ⟨⟨x, hx⟩, rfl⟩
    change pack n x ∈ total
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨g, rfl⟩ := hx
      rw [pack_gen]
      exact gen_mem n g
    | algebraMap r =>
      change pack n (C r) ∈ total
      rw [pack_C]
      exact r.val.property
    | add _ _ _ _ h k => rw [map_add]; exact total.add_mem h k
    | mul _ _ _ _ h k => rw [map_mul]; exact total.mul_mem h k
  · apply Subring.closure_le.mpr
    rintro _ ⟨⟨m,g⟩, rfl⟩
    by_cases h : m = n
    · subst m
      exact ⟨⟨invGen X g, Algebra.subset_adjoin ⟨g,rfl⟩⟩, pack_gen n g⟩
    · let r := (erase n).rangeRestrict ⟨blockGen m g, gen_mem m g⟩
      refine ⟨algebraMap (Coeffs n) (Piece (Coeffs n)) r, ?_⟩
      change pack n (C r) = blockGen m g
      rw [pack_C]
      exact (kill_gen n m g).trans (if_neg h)

def assemble : Piece (Coeffs n) →+* Whole :=
  (packPiece n).codRestrict total (fun x => (range_packPiece n).le ⟨x, rfl⟩)

def pieceEquiv : Piece (Coeffs n) ≃+* Whole :=
  RingEquiv.ofBijective (assemble n) (by
    constructor
    · intro x y h
      exact Subtype.ext (pack_inj n (congrArg Subtype.val h))
    · intro x
      obtain ⟨z, hz⟩ := (range_packPiece n).ge x.property
      exact ⟨z, Subtype.ext hz⟩)

theorem erase_iff (z : Piece (Coeffs n)) :
    erase n (pieceEquiv n z) = 0 ↔ constantCoeff z.val = 0 := by
  have h : total.subtype (erase n (pieceEquiv n z)) = inc n (constantCoeff z.val) := by
    change kill n (pack n z.val) = _
    rw [← coeff_separate n]
    change constantCoeff (((separate n).comp (pack n)) z.val) = _
    rw [separate_pack n, constantCoeff_map]
  rw [← total.subtype_injective.eq_iff, h, map_zero, ← (inc_inj n).eq_iff, map_zero]

/-- Inverting the other blocks already gives a Noetherian ring. -/
theorem pieceNoetherian {T R : Type} [CommRing T] [IsDomain T] [CommRing R]
    (p : R →+* R) (e : Piece T ≃+* R)
    (h : ∀ z : Piece T, p (e z) = 0 ↔ constantCoeff z.val = 0) :
    ∃ S : Submonoid R, (∀ x ∈ S, p x ≠ 0) ∧ IsNoetherianRing (Localization S) := by
  let f := e.toRingHom.comp (algebraMap T (Piece T))
  have hf : (algebraMap T (Piece T)).FiniteType := RingHom.finiteType_algebraMap.mpr
    (Algebra.FiniteType.adjoin_of_finite (Set.finite_range _))
  refine ⟨T⁰.map f, ?_, genericNoetherian (hf.comp_surjective (g := e.toRingHom) e.surjective)⟩
  rintro _ ⟨x,hx,rfl⟩ he
  exact mem_nonZeroDivisors_iff_ne_zero.mp hx
    ((constantCoeff_C Six x).symm.trans ((h (algebraMap T (Piece T) x)).mp he))

end
end MO176296.MNag

namespace MO176296
namespace MNag
open Filter MvPolynomial IsLocalization

theorem localizePiece {R B T : Type} [CommRing R] [CommRing B] [CommRing T]
    [Algebra R B] (M : Submonoid R) [IsLocalization M B]
    (p : R →+* R) (e : Piece T ≃+* R)
    (h : ∀ z : Piece T, p (e z) = 0 ↔ constantCoeff z.val = 0)
    (hm : ∀ x ∈ M, p x ≠ 0) :
    ∃ (U : Submonoid (BasePoly T)) (φ : B →+* Localization U), LocalPiece U φ := by
  let g := (Piece T).val.toRingHom.comp e.symm.toRingHom
  let U := M.map g
  let φ : B →+* Localization U := IsLocalization.map _ g (Submonoid.le_comap_map M)
  have hg : Function.Injective g := fun _ _ he => e.symm.injective (Subtype.ext he)
  have φg (x : R) : φ (algebraMap R B x) = algebraMap (BasePoly T) (Localization U) (g x) :=
    IsLocalization.map_eq (Submonoid.le_comap_map M) x
  refine ⟨U, φ, map_injective_of_injective M B _ hg, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x,hx,rfl⟩ h0
    apply hm x hx
    rw [← e.apply_symm_apply x]
    exact (h _).mpr h0
  · rintro _ ⟨x,_,rfl⟩
    exact (e.symm x).property
  · intro a ha
    refine ⟨algebraMap R B (e ⟨a,ha⟩), ?_⟩
    rw [φg]
    change algebraMap (BasePoly T) (Localization U) (e.symm (e ⟨a,ha⟩)).val = _
    rw [e.symm_apply_apply]
  · rintro _ ⟨x,hx,rfl⟩
    refine ⟨mk' B 1 (⟨x,hx⟩ : M), ?_⟩
    simpa only [map_mul, φg, map_one] using
      congrArg φ (mk'_spec B 1 (⟨x,hx⟩ : M))
  · intro b
    obtain ⟨⟨x,u⟩,hu⟩ := surj M b
    refine ⟨g x, (e.symm x).property, g u, ⟨_,u.property,rfl⟩, ?_⟩
    simpa only [map_mul, φg] using congrArg φ hu

/-- A nonzero numerator is unchanged in some block. Clearing denominators
shows every element inverted in the composite localization survives there. -/
theorem fresh {R : Type} [CommRing R] [IsDomain R] (p : ℕ → R →+* R)
    (fin : ∀ x, ∀ᶠ i in atTop, p i x = x) {s : Localization (good p)} (hs : s ≠ 0) :
    ∃ i, ∀ x ∈ localizationLocalizationSubmodule (good p) (Submonoid.powers s), p i x ≠ 0 := by
  let A := Localization (good p)
  obtain ⟨⟨a,d⟩,ha⟩ := surj (good p) s
  change s * algebraMap R A d = algebraMap R A a at ha
  have ha0 : a ≠ 0 := by
    intro h
    apply hs
    apply (map_units A d).mul_right_cancel
    rw [ha, h, map_zero, zero_mul]
  obtain ⟨i,hi⟩ := (fin a).exists
  refine ⟨i, fun x hx h0 => ?_⟩
  obtain ⟨y,z,hy⟩ := mem_localizationLocalizationSubmodule.mp hx
  obtain ⟨k,hk⟩ := (Submonoid.mem_powers_iff _ _).mp y.property
  have he : x * d.val ^ k = a ^ k * z.val := by
    apply IsLocalization.injective A (good_le p)
    rw [map_mul, map_pow, hy, ← hk, map_mul, map_pow, ← ha, mul_pow, mul_right_comm]
  have h := congrArg (p i) he
  rw [map_mul, h0, zero_mul, map_mul, map_pow, hi] at h
  exact mul_ne_zero (pow_ne_zero k ha0) (z.property i) h.symm

theorem countableLocalization {R : Type} [CommRing R] [Countable R] (M : Submonoid R) :
    Countable (Localization M) := (mk'_surjective (S := Localization M) M).countable

end MNag

open MNag in
theorem nagata :
    ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : IsNoetherianRing A)
      (_ : CharP A 5) (_ : Countable A), ∀ s : A, s ≠ 0 →
      ∃ (T : Type) (_ : CommRing T) (_ : IsDomain T) (_ : CharP T 5)
        (U : Submonoid (BasePoly T)) (φ : Localization.Away s →+* Localization U), LocalPiece U φ := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Countable Whole := countableWhole
  let A := Localization (good erase)
  have hD : IsDomain A := IsLocalization.isDomain_of_le_nonZeroDivisors A (good_le erase)
  have hN : IsNoetherianRing A := chain erase finite_blocks erase_comm marker
    (fun i => pieceNoetherian (erase i) (pieceEquiv i) (erase_iff i))
  have hC : CharP A 5 := charP_of_injective_ringHom
    (IsLocalization.injective A (good_le erase)) 5
  refine ⟨A, inferInstance, hD, hN, hC, countableLocalization _, fun s hs => ?_⟩
  obtain ⟨i,hi⟩ := fresh erase finite_blocks hs
  have hB := IsLocalization.localization_localization_isLocalization
    (good erase) (Submonoid.powers s) (Localization.Away s)
  exact ⟨Coeffs i, inferInstance, inferInstance, inferInstance,
    localizePiece (B := Localization.Away s) _ (erase i) (pieceEquiv i) (erase_iff i) hi⟩

end MO176296

/-! ## Passing from a block to its localized polynomial ring -/

namespace MO176296
open MvPolynomial

namespace MBlock
variable {B T : Type} [CommRing B] [CommRing T] [IsDomain T]
  {U : Submonoid (BasePoly T)} {φ : B →+* Localization U}

lemma regularDenoms (h : LocalPiece U φ) : U ≤ nonZeroDivisors (BasePoly T) := by
  intro u hu
  apply mem_nonZeroDivisors_iff_ne_zero.mpr
  intro he
  exact h.nz u hu (he ▸ map_zero _)

end MBlock

theorem isDomainPiece {B T : Type} [CommRing B] [IsDomain B] [CommRing T] [IsDomain T]
    [CharP T 5] {U : Submonoid (BasePoly T)} {φ : B →+* Localization U}
    (h : LocalPiece U φ) : IsDomain (Localization U) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors _ (MBlock.regularDenoms h)

theorem charPiece {B T : Type} [CommRing B] [IsDomain B] [CommRing T] [IsDomain T]
    [CharP T 5] {U : Submonoid (BasePoly T)} {φ : B →+* Localization U}
    (h : LocalPiece U φ) : CharP (Localization U) 5 :=
  charP_of_injective_algebraMap (IsLocalization.injective _ (MBlock.regularDenoms h)) 5

namespace MBlock
section
variable {R : Type} [CommRing R] {I : Ideal R} {x y : R}

/-- Cancellation modulo an ideal, also valid for the unit ideal. -/
def Reg (I : Ideal R) (x : R) : Prop := ∀ a, x * a ∈ I → a ∈ I

lemma Reg.mul (hx : Reg I x) (hy : Reg I y) : Reg I (x * y) := by
  intro a h
  rw [mul_assoc] at h
  exact hy _ (hx _ h)

lemma Reg.pow (hx : Reg I x) (n : ℕ) : Reg I (x ^ n) := by
  induction n with
  | zero => intro a h; simpa using h
  | succ n ih => rw [pow_succ]; exact ih.mul hx

lemma Reg.localize (hx : Reg I x) (M : Submonoid R) :
    Reg (I.map (algebraMap R (Localization M))) (algebraMap R (Localization M) x) := by
  intro a
  obtain ⟨b, t, rfl⟩ := IsLocalization.exists_mk'_eq M a
  rw [IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_mem_map_algebraMap_iff M,
    IsLocalization.mk'_mem_map_algebraMap_iff M]
  rintro ⟨s, hs, h⟩
  exact ⟨s, hs, hx _ (by rwa [mul_left_comm])⟩
end

variable {T : Type} [CommRing T] (I : Ideal (BasePoly T)) (i : Six)

/-- Regard the selected variable as an indeterminate, reducing the other
variables modulo the preceding equations. -/
noncomputable def separate : BasePoly T →+* Polynomial (BasePoly T ⧸ I) :=
  eval₂Hom (Polynomial.C.comp ((Ideal.Quotient.mk I).comp C))
    (fun j => if j = i then Polynomial.X else Polynomial.C (Ideal.Quotient.mk I (X j)))

lemma separate_self : separate I i (X i) = Polynomial.X := by
  simp [separate]

lemma separate_other {j : Six} (h : j ≠ i) :
    separate I i (X j) = Polynomial.C (Ideal.Quotient.mk I (X j)) := by
  simp [separate, h]

lemma specialize :
    (Polynomial.evalRingHom (Ideal.Quotient.mk I (X i))).comp (separate I i) =
      Ideal.Quotient.mk I := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [separate, Polynomial.coe_evalRingHom]
  · intro j
    by_cases h : j = i
    · subst j
      simp [separate_self, Polynomial.coe_evalRingHom]
    · simp [separate_other I i h, Polynomial.coe_evalRingHom]

lemma reg_of_monic {s : Set (BasePoly T)} {f : BasePoly T}
    (hs : ∀ g ∈ s, separate (Ideal.span s) i g =
      Polynomial.C (Ideal.Quotient.mk (Ideal.span s) g))
    (hf : (separate (Ideal.span s) i f).Monic) : Reg (Ideal.span s) f := by
  have hker : Ideal.span s ≤ RingHom.ker (separate (Ideal.span s) i) := by
    refine Ideal.span_le.mpr fun g hg => RingHom.mem_ker.mpr ?_
    rw [hs g hg, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hg), map_zero]
  intro a ha
  have hz := RingHom.mem_ker.mp (hker ha)
  rw [map_mul] at hz
  have hzero : separate (Ideal.span s) i a = 0 :=
    hf.isRegular.left (hz.trans (mul_zero _).symm)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [← specialize (Ideal.span s) i, RingHom.comp_apply, hzero, map_zero]

end MBlock
end MO176296

/-! ## Relations among the polynomial variables -/

namespace MO176296.MBlock

/-- Remove one coefficient of a relation at a time. Cancellation in the
quotient writes this coefficient as a combination of the earlier variables. -/
lemma relations {R ι : Type} [CommRing R] (v : ι → R)
    (hreg : ∀ (s : Finset ι) i, i ∉ s → Reg (Ideal.span (v '' (s : Set ι))) (v i))
    (s : Finset ι) (r : ι → R) (hr : ∑ i ∈ s, r i * v i = 0) :
    ∃ a : ι → ι → R, (∀ i j, a i j = -a j i) ∧
      ∀ i ∈ s, r i = ∑ j ∈ s, a i j * v j := by
  classical
  induction s using Finset.induction_on generalizing r with
  | empty => exact ⟨fun _ _ => 0, by simp, by simp⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi] at hr
    have hri : r i ∈ Ideal.span (v '' (s : Set ι)) := by
      apply hreg s i hi
      rw [mul_comm, eq_neg_of_add_eq_zero_left hr]
      exact Submodule.neg_mem _ (Ideal.sum_mem _ fun j hj =>
        Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, hj, rfl⟩))
    obtain ⟨t, ht⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' R (v := v) (s := s)).mp hri
    simp only [smul_eq_mul] at ht
    have htail : ∑ j ∈ s, (r j + t j * v i) * v j = 0 := by
      calc
        _ = (∑ j ∈ s, r j * v j) + (∑ j ∈ s, t j * v j) * v i := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun _ _ => by ring)
        _ = 0 := by rw [ht, add_comm]; exact hr
    obtain ⟨a, ha, he⟩ := ih (fun j => r j + t j * v i) htail
    refine ⟨fun j k => if j = i then (if k = i then 0 else t k)
      else (if k = i then -t j else a j k), ?_, ?_⟩
    · intro j k
      by_cases hj : j = i <;> by_cases hk : k = i <;> simp [hj, hk, ha j k]
    · intro j hj
      rw [Finset.sum_insert hi]
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simp only [if_true, zero_mul, zero_add]
        rw [← ht]
        exact Finset.sum_congr rfl fun k hk => by
          rw [if_neg (show k ≠ j from fun e => hi (e ▸ hk))]
      · have hji : j ≠ i := fun e => hi (e ▸ hj)
        simp only [if_neg hji, if_true]
        have he' := he j hj
        calc
          r j = -t j * v i + (∑ k ∈ s, a j k * v k) := by rw [← he']; ring
          _ = _ := congrArg (_ + ·) (Finset.sum_congr rfl fun k hk => by
            rw [if_neg (show k ≠ i from fun e => hi (e ▸ hk))])

open MvPolynomial
variable {T : Type} [CommRing T] (U : Submonoid (BasePoly T))

noncomputable def vars : Six → Localization U :=
  (algebraMap (BasePoly T) (Localization U)) ∘ X

lemma varsReg (s : Finset Six) (i : Six) (hi : i ∉ s) :
    Reg (Ideal.span (vars U '' (s : Set Six))) (vars U i) := by
  have hx : Reg (Ideal.span ((X (R := T)) '' (s : Set Six))) (X i) := by
    apply reg_of_monic i
    · rintro _ ⟨j, hj, rfl⟩
      exact separate_other _ _ (fun e => hi (e ▸ hj))
    · rw [separate_self]
      exact Polynomial.monic_X
  have h := hx.localize U
  rw [Ideal.map_span, Set.image_image] at h
  exact h

lemma koszul (r : Six → Localization U) (hr : ∑ i, r i * vars U i = 0) :
    ∃ a : Six → Six → Localization U, (∀ i j, a i j = -a j i) ∧
      ∀ i, r i = ∑ j, a i j * vars U j := by
  obtain ⟨a, ha, he⟩ := relations _ (varsReg U) Finset.univ r hr
  exact ⟨a, ha, fun i => he i (Finset.mem_univ _)⟩

lemma proper {B : Type} [CommRing B] {φ : B →+* Localization U} (h : LocalPiece U φ) :
    (1 : Localization U) ∉ Ideal.span (Set.range (vars U)) := by
  have hker : Ideal.span (Set.range (X (σ := Six) (R := T))) ≤ RingHom.ker constantCoeff := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact RingHom.mem_ker.mpr (constantCoeff_X _ _)
  rw [vars, Set.range_comp, ← Ideal.map_span, ← Ideal.eq_top_iff_one]
  exact (IsLocalization.map_algebraMap_ne_top_iff_disjoint U _ _).mpr
    (Set.disjoint_left.mpr fun u hu hm => h.nz u hu (RingHom.mem_ker.mp (hker hm)))

end MO176296.MBlock

/-! ## The invariant coefficients -/

namespace MO176296.MBlock

lemma map_invGen {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (v : Six → R) (j : Gen) : f (invGen v j) = invGen (f ∘ v) j := by
  rcases j with (i | i) | (⟨i,j⟩ | ⟨i,j⟩) <;>
    simp [invGen, Chart.a, Chart.b, Chart.c, Chart.e, Chart.z]

open MvPolynomial
variable {B T : Type} [CommRing B] [CommRing T]
  {U : Submonoid (BasePoly T)} {φ : B →+* Localization U}

lemma whole (h : LocalPiece U φ) (S : Subring (Localization U)) (hb : ∀ b, φ b ∈ S)
    (hv : ∀ i, vars U i ∈ S) (x : Localization U) : x ∈ S := by
  let m := algebraMap (BasePoly T) (Localization U)
  have hp : ∀ p : BasePoly T, m p ∈ S := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C r =>
      obtain ⟨b, he⟩ := h.generators (C r) ((Piece T).algebraMap_mem r)
      exact he ▸ hb b
    | add p q hp hq => rw [map_add]; exact S.add_mem hp hq
    | mul_X p i hp => rw [map_mul]; exact S.mul_mem hp (hv i)
  obtain ⟨⟨p, u⟩, hx⟩ := IsLocalization.surj U x
  obtain ⟨b, he⟩ := h.denominator u u.property
  change x * m u = m p at hx
  change φ b * m u = 1 at he
  have heq : x = φ b * m p := by rw [← hx, mul_left_comm, he, mul_one]
  rw [heq]
  exact S.mul_mem (hb b) (hp p)

/-- Substitutions preserving the listed generators fix every element of the
piece. They therefore preserve the denominators and fix fractions as well. -/
lemma extend (h : LocalPiece U φ) (w : Six → Localization U)
    (hw : ∀ j, invGen w j = invGen (vars U) j) :
    ∃ F : Localization U →+* Localization U, (∀ b, F (φ b) = φ b) ∧
      ∀ i, F (vars U i) = w i := by
  let m := algebraMap (BasePoly T) (Localization U)
  let f : BasePoly T →+* Localization U := eval₂Hom (m.comp C) w
  have hX : f ∘ X = w := funext (eval₂Hom_X' _ _)
  have hp : ∀ p ∈ Piece T, f p = m p := by
    intro p he
    induction he using Algebra.adjoin_induction with
    | mem p hmem =>
      obtain ⟨j, rfl⟩ := hmem
      rw [map_invGen, map_invGen, hX]
      exact hw j
    | algebraMap r => exact eval₂Hom_C _ _ r
    | add p q _ _ hp hq => rw [map_add, map_add, hp, hq]
    | mul p q _ _ hp hq => rw [map_mul, map_mul, hp, hq]
  have hu : ∀ u : U, IsUnit (f u) := by
    intro u
    rw [hp u (h.inside u u.property)]
    exact IsLocalization.map_units _ u
  let F := IsLocalization.lift (S := Localization U) hu
  have he : ∀ p, F (m p) = f p := IsLocalization.lift_eq hu
  refine ⟨F, ?_, fun i => (he (X i)).trans (congrFun hX i)⟩
  intro b
  obtain ⟨p, hmem, u, hmu, hfrac⟩ := h.fractions b
  change φ b * m u = m p at hfrac
  have hmap := congrArg F hfrac
  rw [map_mul, he, he, hp u (h.inside u hmu), hp p hmem] at hmap
  exact (IsLocalization.map_units (Localization U) (⟨u,hmu⟩ : U)).mul_right_cancel
    (hmap.trans hfrac.symm)

lemma coefficients (h : LocalPiece U φ) :
    ∃ b : Gen → B, ∀ j, φ (b j) = invGen (vars U) j := by
  have hgen (j : Gen) : ∃ b, φ b = invGen (vars U) j := by
    obtain ⟨b, he⟩ := h.generators (invGen X j) (Algebra.subset_adjoin (Set.mem_range_self j))
    rw [map_invGen] at he
    exact ⟨b, he⟩
  choose b he using hgen
  exact ⟨b, he⟩

end MO176296.MBlock

/-! ## The dilation, shear and sign change -/

namespace MO176296.MBlock
variable {B P : Type} [CommRing B] [CommRing P]

lemma invariants (v w : Six → P)
    (hf : ∀ i j, Chart.a (w (.inl i)) = Chart.a (v (.inl i)) ∧
      Chart.b (w (.inl i)) (w (.inr i)) = Chart.b (v (.inl i)) (v (.inr i)) ∧
      Chart.c (w (.inl i)) (w (.inl j)) = Chart.c (v (.inl i)) (v (.inl j)) ∧
      Chart.e (w (.inl i)) (w (.inr i)) (w (.inl j)) (w (.inr j)) =
        Chart.e (v (.inl i)) (v (.inr i)) (v (.inl j)) (v (.inr j))) :
    ∀ j, invGen w j = invGen v j := by
  rintro ((i | i) | (⟨i,j⟩ | ⟨i,j⟩))
  · exact (hf i i).1
  · exact (hf i i).2.1
  · exact (hf i j).2.2.1
  · exact (hf i j).2.2.2

/-- It suffices to check the relations on the subring of coefficients and
on the six generators. -/
lemma equations [CharP P 5] (φ : B →+* P) (v : Six → P)
    (hgen : ∀ S : Subring P, (∀ b, φ b ∈ S) → (∀ i, v i ∈ S) → ∀ p, p ∈ S)
    (x u z : P →+* P)
    (hx : ∀ b, x (φ b) = φ b) (hu : ∀ b, u (φ b) = φ b) (hz : ∀ b, z (φ b) = φ b)
    (xx : ∀ i, x (v (.inl i)) = 2 * v (.inl i)) (xy : ∀ i, x (v (.inr i)) = v (.inr i))
    (ux : ∀ i, u (v (.inl i)) = v (.inl i)) (uy : ∀ i, u (v (.inr i)) = v (.inr i) + v (.inl i))
    (zn : ∀ i, z (v i) = -v i) :
    (∀ p, x (u p) = u (u (x p))) ∧ (∀ p, u (u (u (u (u p)))) = p) ∧
    (∀ p, z (z p) = p) ∧ (∀ p, z (x p) = x (z p)) ∧ (∀ p, z (u p) = u (z p)) := by
  have det (f g : P →+* P) (hb : ∀ b, f (φ b) = g (φ b)) (hv : ∀ i, f (v i) = g (v i)) :
      ∀ p, f p = g p := hgen (f.eqLocus g) hb hv
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply det (x.comp u) (u.comp (u.comp x))
    · intro b; simp [hx, hu]
    · rintro (i | i) <;> simp [xx, xy, ux, uy, map_ofNat]
      ring
  · apply det (u.comp (u.comp (u.comp (u.comp u)))) (RingHom.id P)
    · intro b; simp [hu]
    · rintro (i | i) <;> simp [ux, uy]
      have h5 : (5 : P) = 0 := by simpa using (CharP.cast_eq_zero P 5)
      linear_combination v (.inl i) * h5
  · apply det (z.comp z) (RingHom.id P)
    · intro b; simp [hz]
    · intro i; simp [zn]
  · apply det (z.comp x) (x.comp z)
    · intro b; simp [hz, hx]
    · rintro (i | i) <;> simp [xx, xy, zn, map_ofNat]
  · apply det (z.comp u) (u.comp z)
    · intro b; simp [hz, hu]
    · rintro (i | i) <;> simp [ux, uy, zn]
      ring

lemma makeMoves {T : Type} [CommRing T] {U : Submonoid (BasePoly T)} [CharP (Localization U) 5]
    {φ : B →+* Localization U} (h : LocalPiece U φ) :
    ∃ g : Moves (Localization U), LinearData (vars U) g ∧ ∀ b, g.Fixed (φ b) := by
  let v := vars U
  let wx : Six → Localization U := Sum.elim (fun i => 2 * v (.inl i)) (fun i => v (.inr i))
  let wu : Six → Localization U := Sum.elim (fun i => v (.inl i)) (fun i => v (.inr i) + v (.inl i))
  let wz : Six → Localization U := fun i => -v i
  obtain ⟨x, hx, ex⟩ := extend h wx (invariants v wx fun i j =>
    Chart.fixedX (v (.inl i)) (v (.inr i)) (v (.inl j)) (v (.inr j)))
  obtain ⟨u, hu, eu⟩ := extend h wu (invariants v wu fun i j =>
    Chart.fixedU (v (.inl i)) (v (.inr i)) (v (.inl j)) (v (.inr j)))
  obtain ⟨z, hz, ez⟩ := extend h wz (invariants v wz fun i j =>
    Chart.fixedZ (v (.inl i)) (v (.inr i)) (v (.inl j)) (v (.inr j)))
  obtain ⟨xu, u5, z2, zx, zu⟩ := equations φ v (whole h) x u z hx hu hz
    (fun i => ex (.inl i)) (fun i => ex (.inr i)) (fun i => eu (.inl i)) (fun i => eu (.inr i)) ez
  exact ⟨⟨x, u, z, xu, u5, z2, zx, zu⟩,
    ⟨fun i => ex (.inl i), fun i => ex (.inr i), fun i => eu (.inl i), fun i => eu (.inr i),
      ez, proper U h, koszul U⟩, fun b => ⟨hx b, hu b, hz b⟩⟩

end MO176296.MBlock

/-! ## Regularity of the three denominators -/

namespace MO176296.MBlock
open MvPolynomial

noncomputable def d (T : Type) [CommRing T] (i : Fin 3) : BasePoly T :=
  X (.inl i) ^ 4 * (X (.inr i) ^ 5 - X (.inl i) ^ 4 * X (.inr i)) ^ 2

variable {T : Type} [CommRing T]

/-- Each prior equation is unchanged when either variable of the new pair
is separated. The second factor is monic of degree five in the new y. -/
lemma dReg (i : Fin 3) (n : ℕ) (s : Set (BasePoly T))
    (hs : ∀ g ∈ s, ∃ j, j ≠ i ∧ g = d T j ^ n) : Reg (Ideal.span s) (d T i ^ n) := by
  have hsep (k : Six) (hk : k = .inl i ∨ k = .inr i) (g) (hg : g ∈ s) :
      separate (Ideal.span s) k g = Polynomial.C (Ideal.Quotient.mk (Ideal.span s) g) := by
    obtain ⟨j, hji, rfl⟩ := hs g hg
    have hx : Sum.inl j ≠ k := by rcases hk with rfl | rfl <;> simp [hji]
    have hy : Sum.inr j ≠ k := by rcases hk with rfl | rfl <;> simp [hji]
    simp only [d, map_pow, map_mul, map_sub, separate_other _ _ hx, separate_other _ _ hy]
  have hx : Reg (Ideal.span s) (X (.inl i)) := by
    apply reg_of_monic _ (hsep _ (.inl rfl))
    rw [separate_self]
    exact Polynomial.monic_X
  have hz : Reg (Ideal.span s) (X (.inr i) ^ 5 - X (.inl i) ^ 4 * X (.inr i)) := by
    apply reg_of_monic _ (hsep _ (.inr rfl))
    rw [map_sub, map_mul, map_pow, map_pow, separate_self,
      separate_other _ _ (by simp), ← Polynomial.C_pow]
    exact Polynomial.monic_X_pow_sub (lt_of_le_of_lt (Polynomial.degree_C_mul_X_le _) (by decide))
  exact ((hx.pow 4).mul (hz.pow 2)).pow n

lemma triple (U : Submonoid (BasePoly T)) [Nontrivial (Localization U)] :
    Triple (fun i => algebraMap (BasePoly T) (Localization U) (d T i)) := by
  constructor
  · intro i hi
    have h := (dReg i 1 (∅ : Set (BasePoly T)) (by simp)).localize U
    rw [Ideal.span_empty, Ideal.map_bot, pow_one, hi] at h
    exact one_ne_zero (Ideal.mem_bot.mp (h 1 (by simp)))
  · intro n x hx
    have h := (dReg 1 n {d T 0 ^ n} (by
      rintro g (rfl : g = _)
      exact ⟨0, by decide, rfl⟩)).localize U
    rw [Ideal.map_span, Set.image_singleton, map_pow, map_pow] at h
    exact Ideal.mem_span_singleton.mp (h x (Ideal.mem_span_singleton.mpr hx))
  · intro n
    have h := (dReg 2 n {d T 0 ^ n, d T 1 ^ n} (by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro g (rfl | rfl)
      · exact ⟨0, by decide, rfl⟩
      · exact ⟨1, by decide, rfl⟩)).localize U
    rw [Ideal.map_span, Set.image_pair, map_pow, map_pow, map_pow] at h
    exact h

end MO176296.MBlock

namespace MO176296

theorem blockOfPiece {B T : Type} [CommRing B] [IsDomain B] [CommRing T] [IsDomain T]
    [CharP T 5] {U : Submonoid (BasePoly T)} {φ : B →+* Localization U}
    (h : LocalPiece U φ) : Nonempty (Block φ) := by
  let := isDomainPiece h
  let := charPiece h
  obtain ⟨g, hlin, hfix⟩ := MBlock.makeMoves h
  obtain ⟨f, hf⟩ := MBlock.coefficients h
  refine ⟨{
    inj := h.inj
    v := MBlock.vars U
    g := g
    lin := hlin
    fix := hfix
    whole := MBlock.whole h
    a := fun i => f (.inl (.inl i))
    b := fun i => f (.inl (.inr i))
    c := fun i j => f (.inr (.inl (i,j)))
    e := fun i j => f (.inr (.inr (i,j)))
    ha := fun i => hf (.inl (.inl i))
    hb := fun i => hf (.inl (.inr i))
    hc := fun i j => hf (.inr (.inl (i,j)))
    he := fun i j => hf (.inr (.inr (i,j)))
    reg := ?_
  }⟩
  have heq : (fun i => φ (f (.inl (.inl i)) * f (.inl (.inr i)))) =
      (fun i => algebraMap (BasePoly T) (Localization U) (MBlock.d T i)) := by
    funext i
    rw [map_mul, hf, hf]
    simp only [MBlock.d, map_mul, map_pow, map_sub]
    rfl
  rw [heq]
  exact MBlock.triple U

end MO176296

/-! ## A degree-forty presentation -/

namespace MO176296

structure PairRoot {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (a b : R) (x y : S) : Prop where
  first : x^4 = f a
  second : (y^5 - f a*y)^2 = f b

def pairSum {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (x y : S) (c : Fin 4 → Fin 10 → R) : S :=
  ∑ i, ∑ j, f (c i j) * x^(i.val) * y^(j.val)

structure PairAlgebra {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (a b : R) (x y : S) extends PairRoot f a b x y where
  basis : ∀ z : S, ∃! c : Fin 4 → Fin 10 → R, pairSum f x y c = z
  universal : ∀ (T : Type) [CommRing T] (g : R →+* T) (u v : T), PairRoot g a b u v →
      ∃! F : S →+* T, (∀ r, F (f r) = g r) ∧ F x = u ∧ F y = v

end MO176296

/-! ## Data for patching three charts -/

namespace MO176296

/-- Ambient ring of one overlap. All three charts are subrings. -/
structure Atlas {T P K : Type} [CommRing T] [CommRing P] [Field K]
    (π : T →+* K) (j : P →+* K) (d : Fin 3 → P) (n : ℕ) where
  inj : Function.Injective j
  pos : 0 < n
  F : ℕ → Ideal T
  gen : ℕ → T
  top : F 0 = ⊤
  ker : F 1 = RingHom.ker π
  bot : F (n+1) = ⊥
  step : ∀ l, l ≤ n → F (l+1) ≤ F l
  first : gen 0 = 1
  last : gen n = 5
  faithful : ∀ l, l ≤ n → ∀ a : T, a * gen l ∈ F (l+1) ↔ π a = 0
  mem : ∀ l, l ≤ n → gen l ∈ F l
  chart : Fin 3 → Subring T
  constants : ∀ i l, l ≤ n → gen l ∈ chart i
  fractions : ∀ i (p : P) (k : ℕ), ∃ x ∈ chart i, π x * j (d i ^ k) = j p
  coeff : ∀ (i k : Fin 3) (l : ℕ), l ≤ n → ∀ x ∈ chart i ⊔ chart k,
      x ∈ F l → ∃ a : T, x - a * gen l ∈ F (l+1) ∧
          ∃ (p : P) (m : ℕ), π a * j ((d i * d k)^m) = j p

end MO176296

/-! ## Lifting simple roots -/

/-!
Simple-root lifting with a specified reduction, for the local charts of
the counterexample to MathOverflow 176296.
-/

namespace MO176296
open Polynomial

variable {R T : Type} [CommRing R] [CommRing T]
private theorem aeval_eq_eval (p : R[X]) (r : R) : aeval r p = p.eval r := rfl

theorem liftUnit (f : R →+* T) (hf : Function.Surjective f)
    (hker : ∀ x : R, f x = 0 → IsNilpotent x) {x : R} (hu : IsUnit (f x)) :
    IsUnit x := by
  obtain ⟨b,hb⟩ := hu.exists_right_inv
  obtain ⟨y,rfl⟩ := hf b
  have h : IsNilpotent (x*y-1) := hker _ (by rw [map_sub,map_mul,map_one,hb,sub_self])
  have hxy : IsUnit (x*y) := by simpa using h.isUnit_add_one
  exact isUnit_of_mul_isUnit_left hxy

theorem liftSimpleRoot [IsReduced T] (f : R →+* T) (hf : Function.Surjective f)
    (hker : ∀ x : R, f x = 0 → IsNilpotent x) (p : R[X]) (t : T)
    (ht : (p.map f).eval t = 0) (hu : IsUnit ((p.map f).derivative.eval t)) :
    ∃! x : R, f x = t ∧ p.eval x = 0 := by
  obtain ⟨y,rfl⟩ := hf t
  have hn : IsNilpotent (aeval y p) := by
    apply hker
    rwa [aeval_eq_eval, ← eval₂_at_apply, ← eval_map]
  have hd : IsUnit (aeval y p.derivative) := by
    apply liftUnit f hf hker
    rwa [aeval_eq_eval, ← eval₂_at_apply, ← eval_map, ← derivative_map]
  obtain ⟨x,⟨hxy,hx⟩,huq⟩ := existsUnique_nilpotent_sub_and_aeval_eq_zero hn hd
  refine ⟨x,⟨?_,by rwa [← aeval_eq_eval]⟩,?_⟩
  · have h := (hxy.map f).eq_zero
    rw [map_sub, sub_eq_zero] at h
    exact h.symm
  · rintro z ⟨hz,hz'⟩
    apply huq
    exact ⟨hker _ (by rw [map_sub,hz,sub_self]),by rwa [aeval_eq_eval]⟩

end MO176296

/-! ## Controlling the flag through a free extension -/

namespace MO176296.LocalLift

variable {R B Q T P K : Type} [CommRing R] [CommRing B] [CommRing Q] [CommRing T]
    [CommRing P] [Field K] {ρ : R →+* B} {n : ℕ}

theorem gen_in (f : Flag ρ n) {l : ℕ} (hl : l ≤ n) : f.gen l ∈ f.F l := by
  rw [f.span l hl]
  exact ⟨1,by simp⟩

theorem nil_base (f : Flag ρ n) : (RingHom.ker ρ)^(n+1) = ⊥ := by
  have inc (l : ℕ) (hl : l ≤ n+1) : (RingHom.ker ρ)^l ≤ f.F l := by
    induction l with
    | zero => rw [f.top]; exact le_top
    | succ l ih =>
      have h := Nat.le_of_succ_le_succ hl
      rw [pow_succ']
      apply Ideal.mul_le.mpr
      intro r hr s hs
      obtain ⟨a,ha⟩ := (f.span l h s).mp (ih (by omega) hs)
      have h1 : r * a * f.gen l ∈ f.F (l+1) :=
        (f.faithful l h _).mpr (by rw [map_mul,RingHom.mem_ker.mp hr,zero_mul])
      have h2 := (f.F (l+1)).mul_mem_left r ha
      rw [mul_sub,←mul_assoc,sub_eq_add_neg] at h2
      simpa [add_assoc] using (f.F (l+1)).add_mem h2 h1
  exact le_bot_iff.mp (f.bot ▸ inc (n+1) le_rfl)

theorem factor (f : R →+* Q) (x y : Q) (a : R) (c : Fin 4 → Fin 10 → R) :
    pairSum f x y (fun i j => a * c i j) = f a * pairSum f x y c := by
  simp only [pairSum,map_mul,Finset.mul_sum,mul_assoc]

theorem reduce_map (f : R →+* Q) (g : Q →+* T) (x y : Q) (c : Fin 4 → Fin 10 → R) :
    g (pairSum f x y c) = pairSum (g.comp f) (g x) (g y) c := by
  simp [pairSum,map_sum]

theorem extract_map {f : R →+* Q} {a b : R} {x y : Q} (h : PairAlgebra f a b x y)
    (I : Ideal R) (c : Fin 4 → Fin 10 → R) :
    pairSum f x y c ∈ Ideal.map f I ↔ ∀ i j, c i j ∈ I := by
  constructor
  · have lift (z : Q) (hz : z ∈ Ideal.map f I) :
        ∀ w : Q, ∃ d : Fin 4 → Fin 10 → R, (∀ i j, d i j ∈ I) ∧ pairSum f x y d = w*z := by
      change z ∈ Submodule.span Q (f '' (I : Set R)) at hz
      induction hz using Submodule.span_induction with
      | mem r hr =>
        obtain ⟨r,hr,rfl⟩ := hr
        intro w
        obtain ⟨e,he,_⟩ := h.basis w
        refine ⟨fun i j => r * e i j,fun i j => I.mul_mem_right _ hr, ?_⟩
        rw [factor,he,mul_comm]
      | zero =>
        intro w
        exact ⟨fun _ _ => 0,fun _ _ => I.zero_mem,by simp [pairSum]⟩
      | add u v _ _ h1 h2 =>
        intro w
        obtain ⟨c1,m1,e1⟩ := h1 w
        obtain ⟨c2,m2,e2⟩ := h2 w
        refine ⟨fun i j => c1 i j+c2 i j,fun i j => I.add_mem (m1 i j) (m2 i j),?_⟩
        rw [mul_add,←e1,←e2]
        simp only [pairSum,map_add,add_mul,Finset.sum_add_distrib]
      | smul s z _ ih =>
        intro w
        simpa only [smul_eq_mul, mul_assoc] using ih (w*s)
    intro hc
    obtain ⟨d,hd,he⟩ := lift _ hc 1
    rw [one_mul] at he
    have ce := (h.basis _).unique he (show pairSum f x y c = _ from rfl)
    rwa [← ce]
  · intro hc
    apply Ideal.sum_mem
    intro i _
    apply Ideal.sum_mem
    intro j _
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem f (hc i j)))

theorem away_mem {z : Q} [Algebra Q T] [IsLocalization.Away z T]
    (I : Ideal Q) (q : Q) (h : algebraMap Q T q ∈ Ideal.map (algebraMap Q T) I) :
    ∃ m : ℕ, z^m*q ∈ I := by
  obtain ⟨⟨⟨r,hr⟩,⟨_,⟨k,rfl⟩⟩⟩,e⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers z) T).mp h
  change algebraMap Q T q * algebraMap Q T (z^k) = algebraMap Q T r at e
  rw [←map_mul] at e
  obtain ⟨⟨_,⟨m,rfl⟩⟩,e'⟩ :=
    (IsLocalization.eq_iff_exists (Submonoid.powers z) T).mp e
  change z^m*(q*z^k) = z^m*r at e'
  refine ⟨m+k,?_⟩
  rw [pow_add,mul_assoc,mul_comm (z^k) q,e']
  exact I.mul_mem_left _ hr

end MO176296.LocalLift

/-! ## Coefficient detection and localization -/

namespace MO176296.LocalLift

variable {R B Q T P K : Type} [CommRing R] [CommRing B] [CommRing Q] [CommRing T]
    [CommRing P] [Field K] {ρ : R →+* B} {n : ℕ}

def Independent (φ : B →+* P) (X Y : P) : Prop :=
  ∀ c : Fin 4 → Fin 10 → B, pairSum φ X Y c = 0 → ∀ i j, c i j = 0

theorem detect {φ : B →+* P} {X Y : P} (hi : Independent φ X Y)
    {j : P →+* K} (hj : Function.Injective j)
    {f : R →+* Q} {x y : Q} {π : Q →+* K}
    (hr : ∀ a, π (f a) = j (φ (ρ a))) (hx : π x = j X) (hy : π y = j Y)
    (c : Fin 4 → Fin 10 → R) :
    π (pairSum f x y c) = 0 ↔ ∀ i k, ρ (c i k) = 0 := by
  have he : π (pairSum f x y c) = j (pairSum φ X Y (fun i k => ρ (c i k))) := by
    simp only [pairSum,map_sum,map_mul,map_pow,hr,hx,hy]
  rw [he, map_eq_zero_iff j hj]
  exact ⟨hi _,fun h => by simp only [pairSum,h,map_zero,zero_mul,Finset.sum_const_zero]⟩

theorem faithful_Q {φ : B →+* P} {X Y : P} (hi : Independent φ X Y)
    {j : P →+* K} (hj : Function.Injective j)
    {f : R →+* Q} {a b : R} {x y : Q} (h : PairAlgebra f a b x y)
    {π : Q →+* K} (hr : ∀ a, π (f a) = j (φ (ρ a))) (hx : π x = j X) (hy : π y = j Y)
    (w : Flag ρ n) {l : ℕ} (hl : l ≤ n) (q : Q) :
    q * f (w.gen l) ∈ Ideal.map f (w.F (l+1)) ↔ π q = 0 := by
  obtain ⟨c,rfl,_⟩ := h.basis q
  rw [mul_comm,←factor,extract_map h, detect hi hj hr hx hy]
  simp_rw [mul_comm (w.gen l),w.faithful l hl]

theorem cancel_unit_mem {x y : T} (I : Ideal T) (hx : IsUnit x) : x*y ∈ I ↔ y ∈ I := by
  obtain ⟨r,hr⟩ := hx.exists_left_inv
  exact ⟨fun h => by simpa only [←mul_assoc,hr,one_mul] using I.mul_mem_left r h,
    fun h => I.mul_mem_left x h⟩

theorem faithful_T {φ : B →+* P} {X Y : P} (hi : Independent φ X Y)
    {j : P →+* K} (hj : Function.Injective j)
    {f : R →+* Q} {a b : R} {x y : Q} (h : PairAlgebra f a b x y)
    {D : Q} [Algebra Q T] [IsLocalization.Away D T]
    {π : T →+* K} (hr : ∀ a, π (algebraMap Q T (f a)) = j (φ (ρ a)))
    (hx : π (algebraMap Q T x) = j X) (hy : π (algebraMap Q T y) = j Y)
    (w : Flag ρ n) {l : ℕ} (hl : l ≤ n) (t : T) :
    t * algebraMap Q T (f (w.gen l)) ∈ Ideal.map ((algebraMap Q T).comp f) (w.F (l+1)) ↔
      π t = 0 := by
  let H := algebraMap Q T
  have hu : IsUnit (H D) := IsLocalization.Away.algebraMap_isUnit D
  have hu' : (π.comp H) D ≠ 0 := (hu.map π).ne_zero
  have test := faithful_Q (π:=π.comp H) hi hj h hr hx hy w hl
  obtain ⟨k,q,eq⟩ := IsLocalization.Away.surj D t
  have et : H D ^ k * t = H q := by rw [mul_comm]; exact eq
  have mt : π t = 0 ↔ (π.comp H) q = 0 := by
    change π t = 0 ↔ π (H q) = 0
    rw [← et,map_mul,map_pow,mul_eq_zero]
    exact (or_iff_right (pow_ne_zero k hu')).symm
  rw [mt,←Ideal.map_map,←cancel_unit_mem _ (hu.pow k),←mul_assoc,et]
  change H q * H _ ∈ Ideal.map H (Ideal.map f _) ↔ _
  rw [← map_mul]
  constructor
  · intro hmem
    obtain ⟨m,hm⟩ := away_mem (z:=D) _ _ hmem
    rw [←mul_assoc,test,map_mul,map_pow] at hm
    exact (mul_eq_zero.mp hm).resolve_left (pow_ne_zero m hu')
  · intro hz
    exact Ideal.mem_map_of_mem H ((test q).mpr hz)

end MO176296.LocalLift

/-! ## A common ring for the overlaps -/

namespace MO176296.LocalLift

variable {R B Q T P K : Type} [CommRing R] [CommRing B] [CommRing Q] [CommRing T]
    [CommRing P] [Field K] {ρ : R →+* B} {φ : B →+* P} {n : ℕ}

structure Parameters (ρ : R →+* B) (k : Block φ) where
  a : Fin 3 → R
  b : Fin 3 → R
  a_eq : ∀ i, ρ (a i) = k.a i
  b_eq : ∀ i, ρ (b i) = k.b i
  free : ∀ i, Independent φ (k.v (.inl i)) (k.v (.inr i))
  algebra : ∀ i, ∃ (S : Type) (_ : CommRing S) (f : R →+* S) (x y : S),
    Nonempty (PairAlgebra f (a i) (b i) x y)

variable {w : Flag ρ n} {k : Block φ} {j : P →+* K}
    {h : R →+* T} {π : T →+* K} {p : Parameters ρ k}

def Parameters.den (p : Parameters ρ k) (i : Fin 3) := p.a i * p.b i

def Parameters.allDen (p : Parameters ρ k) := ∏ i, p.den i

theorem Parameters.dvd (p : Parameters ρ k) (i : Fin 3) : p.den i ∣ p.allDen :=
  Finset.dvd_prod_of_mem p.den (Finset.mem_univ i)

theorem Parameters.red (p : Parameters ρ k) (i : Fin 3) :
    ρ (p.den i) = k.a i * k.b i := by
  rw [Parameters.den,map_mul,p.a_eq,p.b_eq]

theorem Parameters.nz [IsDomain P] (p : Parameters ρ k) : φ (ρ p.allDen) ≠ 0 := by
  rw [Parameters.allDen,map_prod,map_prod]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => by rw [p.red]; exact k.reg.nz i

structure Bridge (w : Flag ρ n) (p : Parameters ρ k)
    (j : P →+* K) (h : R →+* T) (π : T →+* K) : Prop where
  inj : Function.Injective j
  comm : ∀ a, π (h a) = j (φ (ρ a))
  unit : IsUnit (h p.allDen)
  faithful : ∀ l, l ≤ n → ∀ t : T,
    t * h (w.gen l) ∈ Ideal.map h (w.F (l+1)) ↔ π t = 0

structure RootAt (p : Parameters ρ k) (j : P →+* K) (h : R →+* T)
    (π : T →+* K) (i : Fin 3) (x y : T) : Prop extends PairRoot h (p.a i) (p.b i) x y where
  left : π x = j (k.v (.inl i))
  right : π y = j (k.v (.inr i))

theorem Bridge.localUnit (b : Bridge w p j h π) (i : Fin 3) : IsUnit (h (p.den i)) :=
  isUnit_of_dvd_unit (map_dvd h (p.dvd i)) b.unit

theorem Bridge.ker_eq (b : Bridge w p j h π) :
    Ideal.map h (w.F 1) = RingHom.ker π := by
  ext t
  simpa only [w.first,map_one,mul_one,RingHom.mem_ker] using b.faithful 0 (Nat.zero_le _) t

theorem Bridge.nil (b : Bridge w p j h π) (t : T) (ht : π t = 0) : IsNilpotent t := by
  have zero : (RingHom.ker π)^(n+1) = ⊥ := by
    rw [←b.ker_eq,w.ker,←Ideal.map_pow,nil_base w,Ideal.map_bot]
  refine ⟨n+1,Ideal.mem_bot.mp ?_⟩
  rw [←zero]
  exact Ideal.pow_mem_pow (RingHom.mem_ker.mpr ht) _

theorem Bridge.base (b : Bridge w p j h π) (a : B) :
    ∃ r : R, π (h r) = j (φ a) := by
  obtain ⟨r,rfl⟩ := w.onto a
  exact ⟨r,b.comm r⟩

theorem root_reduction (p : Parameters ρ k) (i : Fin 3) (j : P →+* K) :
    PairRoot ((j.comp φ).comp ρ) (p.a i) (p.b i)
      (j (k.v (.inl i))) (j (k.v (.inr i))) := by
  constructor <;> simp only [RingHom.comp_apply,p.a_eq,p.b_eq,k.ha,k.hb,map_pow,map_sub,map_mul]

theorem ambient_exists [IsDomain P] (w : Flag ρ n) (p : Parameters ρ k) (j : P →+* K)
    (hj : Function.Injective j) :
    ∃ (T : Type) (_ : CommRing T) (h : R →+* T) (π : T →+* K) (x y : T),
      Bridge w p j h π ∧ RootAt p j h π 0 x y ∧
      ∀ (u v : T), PairRoot h (p.a 0) (p.b 0) u v →
        ∃! F : T →+* T, (∀ r, F (h r) = h r) ∧ F x = u ∧ F y = v := by
  obtain ⟨Q,cq,q,x,y,⟨e⟩⟩ := p.algebra 0
  obtain ⟨π₀,⟨hr,hx,hy⟩,_⟩ := e.universal K _ _ _ (root_reduction p 0 j)
  let D := q p.allDen
  let T := Localization.Away D
  let a := algebraMap Q T
  have d : IsUnit (π₀ D) := by
    rw [isUnit_iff_ne_zero,show D = q p.allDen from rfl,hr]
    exact (map_ne_zero_iff j hj).mpr p.nz
  let π : T →+* K := IsLocalization.Away.lift D d
  have red (z : Q) : π (a z) = π₀ z := IsLocalization.Away.lift_eq D d z
  have comm (r : R) : π (a (q r)) = j (φ (ρ r)) := (red _).trans (hr _)
  have hu : IsUnit (a D) := IsLocalization.Away.algebraMap_isUnit D
  refine ⟨T,inferInstance,a.comp q,π,a x,a y,⟨hj,comm,hu,?_⟩,?_,?_⟩
  · intro l hl t
    exact faithful_T (D:=D) (π:=π) (p.free 0) hj e comm
      ((red x).trans hx) ((red y).trans hy) w hl t
  · refine ⟨⟨?_,?_⟩,(red x).trans hx,(red y).trans hy⟩
    · rw [RingHom.comp_apply,←map_pow,e.first]
    · rw [RingHom.comp_apply,RingHom.comp_apply,←map_pow,←map_mul,←map_sub,←map_pow,e.second]
  · intro u v H
    obtain ⟨F,⟨fr,fx,fy⟩,un⟩ := e.universal T _ _ _ H
    have uf : IsUnit (F D) := by rw [show F D = a D from fr p.allDen]; exact hu
    let L : T →+* T := IsLocalization.Away.lift D uf
    have lift (z : Q) : L (a z) = F z := IsLocalization.Away.lift_eq D uf z
    refine ⟨L,⟨fun r => (lift _).trans (fr r),(lift x).trans fx,(lift y).trans fy⟩,?_⟩
    rintro G ⟨gr,gx,gy⟩
    have eg := un (G.comp a) ⟨gr,gx,gy⟩
    ext t
    obtain ⟨m,z,ez⟩ := IsLocalization.Away.surj D t
    have gd : G (a D) = a D := gr p.allDen
    have ld : L (a D) = a D := (lift _).trans (fr _)
    apply (hu.pow m).mul_right_cancel
    calc
      G t * a D ^ m = G (t * a D ^ m) := by rw [map_mul,map_pow,gd]
      _ = L (t * a D ^ m) := by rw [ez,lift,←RingHom.comp_apply,eg]
      _ = L t * a D ^ m := by rw [map_mul,map_pow,ld]

end MO176296.LocalLift

/-! ## Lifting the two defining equations -/

namespace MO176296.LocalLift
open Polynomial

variable {S E K : Type} [CommRing S] [CommRing E] [IsDomain E] [Field K]

theorem simple_pair (π : S →+* E) (onto : Function.Surjective π)
    (nil : ∀ t, π t = 0 → IsNilpotent t) (ch : (5:E) = 0)
    {a b : S} (ab : IsUnit (a*b)) (u v : E)
    (eu : u^4 = π a) (ev : (v^5-π a*v)^2 = π b) :
    (∃! x : S, π x = u ∧ x^4 = a) ∧ (∃! y : S, π y = v ∧ (y^5-a*y)^2 = b) := by
  have ha : IsUnit (π a) := (isUnit_of_mul_isUnit_left ab).map π
  have hb : IsUnit (π b) := (isUnit_of_mul_isUnit_right ab).map π
  have ux : IsUnit u := isUnit_of_dvd_unit
    (eu ▸ (dvd_pow_self u (by decide : (4:ℕ) ≠ 0))) ha
  have uy : IsUnit (v^5-π a*v) := isUnit_of_dvd_unit
    (ev ▸ (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0))) hb
  constructor
  · let p : S[X] := X^4-C a
    have root : (p.map π).eval u = 0 := by simp [p,eu]
    have der : IsUnit ((p.map π).derivative.eval u) := by
      have four : (4:E) = -1 := by linear_combination ch
      have hu : IsUnit ((4:E)*u^3) := by rw [four]; exact isUnit_one.neg.mul (ux.pow 3)
      simpa [p,derivative_X_pow,show (3:E)+1=4 by norm_num] using hu
    simpa only [p,eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero] using liftSimpleRoot π onto nil p u root der
  · let p : S[X] := (X^5-C a*X)^2-C b
    have root : (p.map π).eval v = 0 := by simp [p,ev]
    have der : IsUnit ((p.map π).derivative.eval v) := by
      have two : IsUnit (2:E) := isUnit_iff_exists_inv.mpr ⟨3,by linear_combination ch⟩
      have hu := (two.mul uy).mul ha.neg
      simpa [p,derivative_pow,derivative_X_pow,ch] using hu
    simpa only [p,eval_sub,eval_pow,eval_X,eval_C,eval_mul,sub_eq_zero] using liftSimpleRoot π onto nil p v root der

theorem pair_lifts (π : S →+* K) (nil : ∀ t, π t = 0 → IsNilpotent t) (ch : (5:K) = 0)
    {a b : S} (ab : IsUnit (a*b)) {u v : K} (hu : u ∈ π.range) (hv : v ∈ π.range)
    (eu : u^4 = π a) (ev : (v^5-π a*v)^2 = π b) :
    (∃! x : S, π x = u ∧ x^4 = a) ∧ (∃! y : S, π y = v ∧ (y^5-a*y)^2 = b) := by
  have ht : (5:π.range) = 0 := by exact Subtype.ext ch
  have h := simple_pair π.rangeRestrict π.rangeRestrict_surjective
    (fun t ht => nil t (congrArg Subtype.val ht)) ht ab
    ⟨u,hu⟩ ⟨v,hv⟩ (Subtype.ext eu) (Subtype.ext ev)
  simp only [Subtype.ext_iff] at h
  exact h

end MO176296.LocalLift

/-! ## Subrings with a common denominator -/

namespace MO176296.LocalLift

variable {R B Q T P K : Type} [CommRing R] [CommRing B] [CommRing Q] [CommRing T]
    [CommRing P] [Field K] {ρ : R →+* B} {φ : B →+* P} {n : ℕ}
    {w : Flag ρ n} {k : Block φ} {j : P →+* K}
    {h : R →+* T} {π : T →+* K} {p : Parameters ρ k}

def two (h : R →+* T) (x y : T) := Subring.closure (Set.range h ∪ {x,y})

theorem two_base (h : R →+* T) (x y : T) (r : R) : h r ∈ two h x y :=
  Subring.subset_closure (Or.inl ⟨r,rfl⟩)

theorem two_le {x y : T} {S : Subring T} (hs : ∀ r, h r ∈ S) (hx : x ∈ S) (hy : y ∈ S) :
    two h x y ≤ S := by
  apply Subring.closure_le.mpr
  rintro _ (⟨r,rfl⟩|rfl|h)
  · exact hs r
  · exact hx
  · exact Set.mem_singleton_iff.mp h ▸ hy

/-- The chart using x and y and denominators powers of h E. -/
def localRing (h : R →+* T) (x y : T) (E : R) : Subring T where
  carrier := {t | ∃ m : ℕ, t * h E ^ m ∈ two h x y}
  zero_mem' := ⟨0,by simp⟩
  one_mem' := ⟨0,by simp⟩
  neg_mem' := by
    rintro t ⟨m,hm⟩
    exact ⟨m,by rw [neg_mul]; exact (two h x y).neg_mem hm⟩
  add_mem' := by
    rintro a b ⟨u,hu⟩ ⟨v,hv⟩
    refine ⟨u+v,?_⟩
    rw [add_mul,pow_add,←mul_assoc, mul_comm (h E ^ u),←mul_assoc]
    exact (two h x y).add_mem
      ((two h x y).mul_mem hu (pow_mem (two_base h x y E) v))
      ((two h x y).mul_mem hv (pow_mem (two_base h x y E) u))
  mul_mem' := by
    rintro a b ⟨u,hu⟩ ⟨v,hv⟩
    exact ⟨u+v,by rw [pow_add,mul_mul_mul_comm]; exact (two h x y).mul_mem hu hv⟩

variable {x y : T} {E : R} {i : Fin 3}

theorem local_mem {u : T} (hu : u ∈ two h x y) : u ∈ localRing h x y E :=
  ⟨0, by simpa using hu⟩

theorem local_base (h : R →+* T) (x y : T) (E r : R) : h r ∈ localRing h x y E :=
  local_mem (two_base _ _ _ _)

theorem local_x (h : R →+* T) (x y : T) (E : R) : x ∈ localRing h x y E :=
  local_mem (Subring.subset_closure (Or.inr (by simp)))

theorem local_y (h : R →+* T) (x y : T) (E : R) : y ∈ localRing h x y E :=
  local_mem (Subring.subset_closure (Or.inr (by simp)))

theorem local_inverse (x y : T) {u : T} (hu : u * h E = 1) : u ∈ localRing h x y E :=
  ⟨1,by rw [pow_one,hu]; exact (two h x y).one_mem⟩

theorem local_le {S : Subring T} (hs : ∀ r, h r ∈ S) (hx : x ∈ S) (hy : y ∈ S)
    (hu : ∃ u ∈ S, u * h E = 1) : localRing h x y E ≤ S := by
  obtain ⟨u,us,he⟩ := hu
  rintro z ⟨m,hm⟩
  have hz := S.mul_mem (two_le hs hx hy hm) (S.pow_mem us m)
  rwa [mul_assoc, ←mul_pow, mul_comm (h E),he,one_pow,mul_one] at hz

theorem local_expansion (r : RootAt p j h π i x y)
    {t : T} (ht : t ∈ localRing h x y E) :
    ∃ (m : ℕ) (c : Fin 4 → Fin 10 → R), t * h E ^ m = pairSum h x y c := by
  obtain ⟨S,cs,f,u,v,⟨H⟩⟩ := p.algebra i
  obtain ⟨F,⟨Fr,Fu,Fv⟩,_⟩ := H.universal T h x y r.toPairRoot
  have incl : two h x y ≤ F.range := two_le
    (fun r => RingHom.mem_range.mpr ⟨f r,Fr r⟩)
    (RingHom.mem_range.mpr ⟨u,Fu⟩) (RingHom.mem_range.mpr ⟨v,Fv⟩)
  obtain ⟨m,hm⟩ := ht
  obtain ⟨s,hs⟩ := RingHom.mem_range.mp (incl hm)
  obtain ⟨c,rfl,_⟩ := H.basis s
  have hf : F.comp f = h := RingHom.ext Fr
  exact ⟨m,c,by rw [←hs,reduce_map,hf,Fu,Fv]⟩

end MO176296.LocalLift

/-! ## Reconstruction on a chart -/

namespace MO176296.LocalLift

variable {R B Q T P K : Type} [CommRing R] [CommRing B] [CommRing Q] [CommRing T]
    [CommRing P] [Field K] {ρ : R →+* B} {φ : B →+* P} {n : ℕ}
    {w : Flag ρ n} {k : Block φ} {j : P →+* K}
    {h : R →+* T} {π : T →+* K} {p : Parameters ρ k}
    {x y : T} {E : R} {i : Fin 3}

theorem inv_dvd (x y : T) {e : R} (he : e ∣ E) (hu : IsUnit (h E)) :
    ∃ u ∈ localRing h x y E, u * h e = 1 := by
  obtain ⟨v,hv⟩ := hu.exists_left_inv
  have vmem := local_inverse x y hv
  obtain ⟨a,he⟩ := he
  refine ⟨v * h a,(localRing h x y E).mul_mem vmem (local_base _ _ _ _ _),?_⟩
  rw [mul_assoc,mul_comm (h a),←map_mul,←he,hv]

theorem chart_range (b : Bridge w p j h π) (r : RootAt p j h π i x y)
    (de : p.den i ∣ E) (hu : IsUnit (h E)) (t : P) :
    ∃ z ∈ localRing h x y E, π z = j t := by
  let S := localRing h x y E
  let L := S.map π
  have base (a : B) : j (φ a) ∈ L := by
    obtain ⟨q,eq⟩ := b.base a
    exact ⟨h q,local_base _ _ _ _ _,eq⟩
  have xm : j (k.v (.inl i)) ∈ L := ⟨x,local_x h x y E,r.left⟩
  have ym : j (k.v (.inr i)) ∈ L := ⟨y,local_y h x y E,r.right⟩
  obtain ⟨u,us,eu⟩ := inv_dvd x y de hu
  have im : π u ∈ L := ⟨u,us,rfl⟩
  have uv : π u * (j (φ (k.a i)) * j (φ (k.b i))) = 1 := by
    rw [←map_mul,←map_mul,←p.red,←b.comm,←map_mul,eu,map_one]
  have du : IsUnit (j (φ (k.a i)) * j (φ (k.b i))) :=
    isUnit_iff_exists_inv.mpr ⟨π u,by rwa [mul_comm]⟩
  have get (m : Fin 3) : j (k.v (.inl m)) ∈ L ∧ j (k.v (.inr m)) ∈ L := by
    let X := j (k.v (.inl i))
    let Y := j (k.v (.inr i))
    let U := j (φ (k.c i m)) * j (φ (k.b i)) * π u
    let V := j (φ (k.e i m)) * π u
    have um : U ∈ L := L.mul_mem (L.mul_mem (base _) (base _)) im
    have vm : V ∈ L := L.mul_mem (base _) im
    have ax : Chart.a X = j (φ (k.a i)) := by simp [X, Chart.a, k.ha]
    have by' : Chart.b X Y = j (φ (k.b i)) := by simp [X,Y,Chart.b,Chart.z,k.hb]
    have hc : Chart.c X (j (k.v (.inl m))) = Chart.a X * U := by
      rw [ax,show Chart.c X (j (k.v (.inl m))) = j (φ (k.c i m)) by simp [X,Chart.c,k.hc]]
      unfold U
      linear_combination -j (φ (k.c i m)) * uv
    have he : Chart.e X Y (j (k.v (.inl m))) (j (k.v (.inr m))) =
        Chart.a X * Chart.b X Y * V := by
      rw [ax,by',show Chart.e X Y (j (k.v (.inl m))) (j (k.v (.inr m))) =
         j (φ (k.e i m)) by simp [X,Y,Chart.e,Chart.z,k.he]]
      unfold V
      linear_combination -j (φ (k.e i m)) * uv
    obtain ⟨hx,hy⟩ := Chart.reconstruct X Y _ _ U V
      (ax.symm ▸ isUnit_of_mul_isUnit_left du) (by'.symm ▸ isUnit_of_mul_isUnit_right du) hc he
    rw [hx,hy]
    exact ⟨L.mul_mem um xm,L.add_mem (L.mul_mem um ym)
      (L.mul_mem vm (L.sub_mem (L.pow_mem ym _) (L.mul_mem (L.pow_mem xm _) ym)))⟩
  have ht := k.whole (L.comap j) base (fun i => by
    cases i with
    | inl m => exact (get m).1
    | inr m => exact (get m).2) t
  exact ht

theorem chart_fractions (b : Bridge w p j h π) (r : RootAt p j h π i x y)
    (t : P) (m : ℕ) :
    ∃ z ∈ localRing h x y (p.den i), π z * j (φ (k.a i*k.b i)^m) = j t := by
  obtain ⟨a,ha,ea⟩ := chart_range b r (dvd_refl _) (b.localUnit i) t
  obtain ⟨v,hv,ev⟩ := inv_dvd x y (dvd_refl _) (b.localUnit i)
  refine ⟨a*v^m,(localRing ..).mul_mem ha (pow_mem hv m),?_⟩
  rw [map_mul,ea,map_pow,map_pow,mul_assoc,←mul_pow,←p.red,←b.comm,←map_mul,ev,map_one,one_pow,mul_one]

end MO176296.LocalLift

/-! ## Compatibility of roots on overlaps -/

namespace MO176296.LocalLift

variable {R B Q T P K : Type} [CommRing R] [CommRing B] [CommRing Q] [CommRing T]
    [CommRing P] [Field K] {ρ : R →+* B} {φ : B →+* P} {n : ℕ}
    {w : Flag ρ n} {k : Block φ} {j : P →+* K}
    {h : R →+* T} {π : T →+* K} {p : Parameters ρ k}
    {x y : T} {E : R} {i : Fin 3}

theorem full_range (b : Bridge w p j h π) (r : RootAt p j h π i x y) (t : P) :
    j t ∈ π.range := by
  obtain ⟨z,_,hz⟩ := chart_range b r (dvd_refl _) (b.localUnit _) t
  exact ⟨z,hz⟩

variable [CharP P 5]

theorem Bridge.five (b : Bridge w p j h π) : (5:K) = 0 := by
  have hx : (5:P) = 0 := by simpa using CharP.cast_eq_zero P 5
  have _ := b.inj
  simpa only [map_ofNat, map_zero] using congrArg j hx

theorem picked (b : Bridge w p j h π) {u v : K} (hu : u ∈ π.range) (hv : v ∈ π.range)
    (eu : u^4 = π (h (p.a i))) (ev : (v^5-π (h (p.a i))*v)^2 = π (h (p.b i))) :
    ∃ x y, PairRoot h (p.a i) (p.b i) x y ∧ π x = u ∧ π y = v := by
  have U : IsUnit (h (p.a i)*h (p.b i)) := by rw [←map_mul]; exact b.localUnit i
  obtain ⟨⟨x,⟨xu,xe⟩,_⟩,⟨y,⟨yv,ye⟩,_⟩⟩ := pair_lifts π b.nil b.five U hu hv eu ev
  exact ⟨x,y,⟨xe,ye⟩,xu,yv⟩

theorem unique_roots (b : Bridge w p j h π) {s t : T}
    (r : PairRoot h (p.a i) (p.b i) x y) (r' : PairRoot h (p.a i) (p.b i) s t)
    (hx : π x = π s) (hy : π y = π t) : x=s ∧ y=t := by
  have u : IsUnit (h (p.a i)*h (p.b i)) := by rw [←map_mul]; exact b.localUnit i
  have e : (π x)^4 = π (h (p.a i)) := by rw [←map_pow,r.first]
  have e' : (π y^5-π (h (p.a i))*π y)^2 = π (h (p.b i)) := by
    rw [←map_pow,←map_mul,←map_sub,←map_pow,r.second]
  obtain ⟨ex,ey⟩ := pair_lifts π b.nil b.five u (RingHom.mem_range.mpr ⟨x,rfl⟩)
    (RingHom.mem_range.mpr ⟨y,rfl⟩) e e'
  exact ⟨ex.unique ⟨rfl,r.first⟩ ⟨hx.symm,r'.first⟩, ey.unique ⟨rfl,r.second⟩ ⟨hy.symm,r'.second⟩⟩

theorem choose_roots (b : Bridge w p j h π) (r : RootAt p j h π 0 x y) (l : Fin 3) :
    ∃ s t, RootAt p j h π l s t := by
  have e := root_reduction p l j
  obtain ⟨s,t,r',u,v⟩ := picked (i:=l) b (full_range b r _) (full_range b r _)
    (by rw [b.comm]; exact e.first) (by rw [b.comm,b.comm]; exact e.second)
  exact ⟨s,t,r',u,v⟩

theorem roots_local (b : Bridge w p j h π) (r : RootAt p j h π i x y)
    (de : p.den i ∣ E) (hu : IsUnit (h E)) {l : Fin 3} (dl : p.den l ∣ E) {s t : T}
    (rt : PairRoot h (p.a l) (p.b l) s t)
    (hs : ∃ u, π s = j u) (ht : ∃ v, π t = j v) :
    s ∈ localRing h x y E ∧ t ∈ localRing h x y E := by
  let S := localRing h x y E
  let H := h.codRestrict S (local_base h x y E)
  let ψ := π.comp S.subtype
  have nψ (u : S) (hψ : ψ u = 0) : IsNilpotent u := by
    obtain ⟨m,hm⟩ := b.nil u hψ
    exact ⟨m,Subtype.ext hm⟩
  have uψ : IsUnit (H (p.a l) * H (p.b l)) := by
    obtain ⟨v,hv,ev⟩ := inv_dvd x y dl hu
    rw [←map_mul]
    exact isUnit_iff_exists_inv.mpr ⟨⟨v,hv⟩,Subtype.ext (by
      change h (p.den l)*v=1
      rw [mul_comm,ev])⟩
  have mem (m : T) (hm : ∃ u, π m = j u) : π m ∈ ψ.range := by
    obtain ⟨u,um⟩ := hm
    obtain ⟨z,hz,ez⟩ := chart_range b r de hu u
    exact ⟨⟨z,hz⟩,ez.trans um.symm⟩
  have e : (π s)^4 = ψ (H (p.a l)) := by rw [←map_pow,rt.first]; rfl
  have e' : (π t^5-ψ (H (p.a l))*π t)^2 = ψ (H (p.b l)) := by
    change (π t^5-π (h (p.a l))*π t)^2 = π (h (p.b l))
    rw [←map_pow,←map_mul,←map_sub,←map_pow,rt.second]
  obtain ⟨⟨u,⟨us,ue⟩,_⟩,⟨v,⟨vt,ve⟩,_⟩⟩ := pair_lifts ψ nψ b.five uψ (mem s hs) (mem t ht) e e'
  have rt' : PairRoot h (p.a l) (p.b l) u.val v.val :=
    ⟨congrArg Subtype.val ue,congrArg Subtype.val ve⟩
  obtain ⟨su,tv⟩ := unique_roots b rt rt' us.symm vt.symm
  exact ⟨su.symm ▸ u.property,tv.symm ▸ v.property⟩

theorem join_le (b : Bridge w p j h π) (r : RootAt p j h π i x y)
    (de : p.den i ∣ E) (hu : IsUnit (h E)) {l : Fin 3} (dl : p.den l ∣ E) {s t : T}
    (rt : RootAt p j h π l s t) :
    localRing h s t (p.den l) ≤ localRing h x y E := by
  obtain ⟨ms,mt⟩ := roots_local b r de hu dl rt.toPairRoot ⟨_,rt.left⟩ ⟨_,rt.right⟩
  exact local_le (local_base _ _ _ _) ms mt (inv_dvd x y dl hu)

end MO176296.LocalLift

/-! ## Moving coefficients up the flag -/

namespace MO176296.LocalLift

variable {R B Q T P K : Type} [CommRing R] [CommRing B] [CommRing Q] [CommRing T]
    [CommRing P] [Field K] {ρ : R →+* B} {φ : B →+* P} {n : ℕ}
    {w : Flag ρ n} {k : Block φ} {j : P →+* K}
    {h : R →+* T} {π : T →+* K} {p : Parameters ρ k}
    {x y : T} {E : R} {i : Fin 3}

theorem split_sum {l : ℕ} (w : Flag ρ n) (hl : l ≤ n) (h : R →+* T)
    (x y : T) (c : Fin 4 → Fin 10 → R) (hc : ∀ i j, c i j ∈ w.F l) :
    ∃ a : Fin 4 → Fin 10 → R, (∀ i j, c i j - a i j * w.gen l ∈ w.F (l+1)) ∧
      pairSum h x y c - pairSum h x y a * h (w.gen l) ∈ Ideal.map h (w.F (l+1)) := by
  choose a ha using fun i j => (w.span l hl (c i j)).mp (hc i j)
  refine ⟨a,ha,?_⟩
  simp only [pairSum,Finset.sum_mul,←Finset.sum_sub_distrib]
  apply Ideal.sum_mem
  intro i _
  apply Ideal.sum_mem
  intro j _
  have e := Ideal.mul_mem_right (y ^ j.val) (Ideal.map h (w.F (l+1)))
     (Ideal.mul_mem_right (x ^ i.val) _ (Ideal.mem_map_of_mem h (ha i j)))
  rw [map_sub,map_mul] at e
  convert e using 1
  ring

theorem coeff_mem (b : Bridge w p j h π) (r : RootAt p j h π i x y)
    (l : ℕ) (hl : l ≤ n) (c : Fin 4 → Fin 10 → R)
    (hc : pairSum h x y c ∈ Ideal.map h (w.F l)) : ∀ i j, c i j ∈ w.F l := by
  induction l with
  | zero => simp [w.top]
  | succ l ih =>
    have lt : l ≤ n := by omega
    obtain ⟨a,ha,he⟩ := split_sum w lt h x y c (ih lt (Ideal.map_mono (w.step l lt) hc))
    have hmem : pairSum h x y a * h (w.gen l) ∈ Ideal.map h (w.F (l+1)) :=
      by simpa only [sub_sub_cancel] using (Ideal.map h (w.F (l+1))).sub_mem hc he
    have zero := (b.faithful l lt _).mp hmem
    have none := (detect (p.free i) b.inj b.comm r.left r.right a).mp zero
    intro u v
    have z := (w.faithful l lt _).mpr (none u v)
    simpa only [sub_add_cancel] using (w.F (l+1)).add_mem (ha u v) z

theorem pair_reduce (b : Bridge w p j h π) (r : RootAt p j h π i x y)
    (a : Fin 4 → Fin 10 → R) :
    π (pairSum h x y a) =
      j (pairSum φ (k.v (.inl i)) (k.v (.inr i)) (fun u v => ρ (a u v))) := by
  simp only [pairSum,map_sum,map_mul,map_pow,b.comm,r.left,r.right]

theorem coeff_chart (b : Bridge w p j h π) (r : RootAt p j h π i x y)
    (hu : IsUnit (h E)) (l : ℕ) (hl : l ≤ n) {t : T} (ht : t ∈ localRing h x y E)
    (hf : t ∈ Ideal.map h (w.F l)) :
    ∃ a : T, t - a * h (w.gen l) ∈ Ideal.map h (w.F (l+1)) ∧
      ∃ (u : P) (m : ℕ), π a * j (φ (ρ E) ^ m) = j u := by
  obtain ⟨m,c,he⟩ := local_expansion r ht
  have hc : pairSum h x y c ∈ Ideal.map h (w.F l) :=
    he ▸ (Ideal.map h (w.F l)).mul_mem_right (h E ^ m) hf
  obtain ⟨a,_,ea⟩ := split_sum w hl h x y c (coeff_mem b r l hl c hc)
  obtain ⟨u,eu⟩ := (hu.pow m).exists_left_inv
  refine ⟨pairSum h x y a * u,?_,pairSum φ (k.v (.inl i)) (k.v (.inr i)) (fun v z => ρ (a v z)),m,?_⟩
  · have et := (Ideal.map h (w.F (l+1))).mul_mem_left u ea
    rw [←he,mul_sub,←mul_assoc,mul_comm u t,mul_assoc,eu,mul_one,
      ←mul_assoc,mul_comm u] at et
    exact et
  · rw [map_mul,map_pow j,←b.comm,←map_pow π,mul_assoc,←map_mul,eu,map_one,mul_one]
    exact pair_reduce b r a

end MO176296.LocalLift

/-! ## Patching over a regular triple -/

/-!
Three-chart patching for the counterexample to MathOverflow 176296.
All denominators in a given calculation can be put over one common power.
Use a = d₁^N, b = d₂^N and c = d₃^N.
-/
namespace MO176296

section Denominators
variable {R : Type} [CommRing R] [IsDomain R] {a b c : R}

/-- A compatible triple of fractions with denominators a, b and c is global. -/
theorem compatibleNumerators (ha : a ≠ 0)
    (hab : ∀ x, a ∣ b * x → a ∣ x)
    (u v w : R) (h12 : b * u = a * v) (h13 : c * u = a * w) :
    ∃ x, u = a*x ∧ v = b*x ∧ w = c*x := by
  obtain ⟨x,rfl⟩ := hab u ⟨v,h12⟩
  refine ⟨x,rfl,mul_left_cancel₀ ha ?_,mul_left_cancel₀ ha ?_⟩
  · rw [← h12]; ring
  · rw [← h13]; ring

/-- The cocycle with numerators p, q, r and denominators ab, ac, bc can
be removed by corrections with denominators a, b, c respectively. -/
theorem patchNumerators (ha : a ≠ 0)
    (hab : ∀ x, a ∣ b * x → a ∣ x)
    (habc : ∀ x, c*x ∈ Ideal.span ({a,b} : Set R) → x ∈ Ideal.span ({a,b} : Set R))
    (p q r : R) (h : c*p + a*r = b*q) :
    ∃ u v w, p = a*v-b*u ∧ q = a*w-c*u ∧ r = b*w-c*v := by
  have hp : p ∈ Ideal.span ({a,b} : Set R) := by
    apply habc
    rw [eq_sub_of_add_eq h]
    apply Ideal.sub_mem
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
  obtain ⟨v,t,he⟩ := Ideal.mem_span_pair.mp hp
  let u := -t
  have h1 : p = a*v-b*u := by
    dsimp [u]
    rw [← he]
    ring
  have h2 : b*(q+c*u) = a*(r+c*v) := by
    rw [h1] at h
    calc
      b*(q+c*u) = b*q + b*c*u := by ring
      _ = _ := by rw [← h]; ring
  obtain ⟨w,hw⟩ := hab (q+c*u) ⟨_,h2⟩
  refine ⟨u,v,w,h1,eq_sub_of_add_eq hw,?_⟩
  apply eq_sub_of_add_eq
  apply mul_left_cancel₀ ha
  rw [← h2,hw]
  ring
end Denominators

section Patching
variable {T : Type} [AddCommGroup T]

/-- The condition to verify on each successive layer. The differences of
three local lifts in the ambient group give a cocycle on the overlaps. -/
def Patches (A B C J K : AddSubgroup T) : Prop :=
  ∀ d e : T, d ∈ A ⊔ B → e ∈ A ⊔ C → e-d ∈ B ⊔ C → d ∈ J → e ∈ J →
  ∃ u ∈ A, ∃ v ∈ B, ∃ w ∈ C, u ∈ J ∧ v ∈ J ∧ w ∈ J ∧
    d - (v-u) ∈ K ∧ e - (w-u) ∈ K

private theorem submem (A B : AddSubgroup T) {x y : T} (hx : x ∈ A) (hy : y ∈ B) :
    y-x ∈ A ⊔ B :=
  (A ⊔ B).sub_mem ((show B ≤ A ⊔ B from le_sup_right) hy)
    ((show A ≤ A ⊔ B from le_sup_left) hx)

/-- A finite series of layer corrections gives an actual common lift. -/
theorem patchFiltered (A B C : AddSubgroup T) (F : ℕ → AddSubgroup T)
    (hf : ∀ j, F (j+1) ≤ F j) {j t : ℕ} (ht : F (j+t) = ⊥)
    (step : ∀ l, j ≤ l → l < j+t → Patches A B C (F l) (F (l+1)))
    (x y z : T) (hx : x ∈ A) (hy : y ∈ B) (hz : z ∈ C)
    (hd : y-x ∈ F j) (he : z-x ∈ F j) :
    ∃ r, r ∈ A ∧ r ∈ B ∧ r ∈ C ∧ r-x ∈ F j := by
  induction t generalizing j x y z with
  | zero =>
    rw [Nat.add_zero] at ht
    rw [ht, AddSubgroup.mem_bot, sub_eq_zero] at hd he
    subst y z
    exact ⟨x,hx,hy,hz,by simp⟩
  | succ t ih =>
    have hde : z-x-(y-x) ∈ B ⊔ C := by
      rw [show z-x-(y-x) = z-y by abel]
      exact submem _ _ hy hz
    obtain ⟨u,hu,v,hv,w,hw,fu,_,_,hd',he'⟩ :=
      step j le_rfl (by omega) _ _ (submem _ _ hx hy) (submem _ _ hx hz) hde hd he
    rw [show y-x-(v-u) = y-v-(x-u) by abel] at hd'
    rw [show z-x-(w-u) = z-w-(x-u) by abel] at he'
    obtain ⟨r,hr₁,hr₂,hr₃,hr⟩ :=
      ih (j := j+1) (by rwa [show j+1+t = j+t.succ by omega])
        (fun l h₁ h₂ => step l (by omega) (by omega))
        _ _ _ (A.sub_mem hx hu) (B.sub_mem hy hv) (C.sub_mem hz hw) hd' he'
    refine ⟨r,hr₁,hr₂,hr₃,?_⟩
    rw [show r-x = r-(x-u)-u by abel]
    exact (F j).sub_mem (hf j hr) fu
end Patching

end MO176296

/-! ## The global flag on the intersection -/

namespace MO176296
namespace MPatch

variable {P K : Type} [CommRing P] [Field K] {j : P →+* K}

/-- A scalar with denominator supported on the indicated element. -/
private def Over (j : P →+* K) (b : P) (x : K) : Prop :=
  ∃ (p : P) (m : ℕ), x * j (b ^ m) = j p

private theorem enlarge {b p : P} {x : K} {m N : ℕ}
    (h : x * j (b ^ m) = j p) (hm : m ≤ N) : ∃ q, x * j (b ^ N) = j q := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  exact ⟨p * b ^ k, by rw [pow_add, map_mul, ← mul_assoc, h, map_mul]⟩

private theorem common {a b c : P} {x y z : K}
    (hx : Over j a x) (hy : Over j b y) (hz : Over j c z) :
    ∃ (N : ℕ) (u v w : P),
      x * j (a ^ N) = j u ∧ y * j (b ^ N) = j v ∧ z * j (c ^ N) = j w := by
  obtain ⟨_, k, hk⟩ := hx
  obtain ⟨_, l, hl⟩ := hy
  obtain ⟨_, m, hm⟩ := hz
  obtain ⟨u, hu⟩ := enlarge hk (show k ≤ k + l + m by omega)
  obtain ⟨v, hv⟩ := enlarge hl (show l ≤ k + l + m by omega)
  obtain ⟨w, hw⟩ := enlarge hm (show m ≤ k + l + m by omega)
  exact ⟨k + l + m, u, v, w, hu, hv, hw⟩

private theorem difference {a b u v p : P} {x y s : K}
    (ha : j a ≠ 0) (hb : j b ≠ 0) (hs : s * j (a * b) = j p)
    (hu : x * j a = j u) (hv : y * j b = j v) (hp : p = a * v - b * u) :
    y - x = s := by
  apply mul_right_cancel₀ (show j (a * b) ≠ 0 by rw [map_mul]; exact mul_ne_zero ha hb)
  rw [hs, hp, map_sub, map_mul, map_mul, map_mul, ← hu, ← hv]
  ring

variable {d : Fin 3 → P}

/-- A scalar seen on each of the three charts descends to P. -/
private theorem descend [IsDomain P] (hj : Function.Injective j) (dreg : Triple d) {x : K}
    (hx : ∀ i, Over j (d i * d i) x) : ∃ p, j p = x := by
  have single (i : Fin 3) : Over j (d i) x := by
    obtain ⟨p, m, hm⟩ := hx i
    rw [mul_pow] at hm
    exact ⟨p, m + m, by rwa [pow_add]⟩
  obtain ⟨N, u, v, w, hu, hv, hw⟩ := common (single 0) (single 1) (single 2)
  have cross {a b p q : P} (h : x * j a = j p) (h' : x * j b = j q) :
      b * p = a * q := by
    apply hj
    rw [map_mul, map_mul, ← h, ← h']
    ring
  have hn := pow_ne_zero N (dreg.nz 0)
  obtain ⟨p, hp, _, _⟩ :=
    compatibleNumerators hn (dreg.reg2 N) u v w (cross hu hv) (cross hu hw)
  refine ⟨p, mul_right_cancel₀ ((map_ne_zero_iff j hj).mpr hn) ?_⟩
  rw [hu, hp, map_mul, mul_comm]

variable {T : Type} [CommRing T] {π : T →+* K} {n : ℕ}

/-- Solve a cocycle of coefficients and lift the corrections on their individual charts. -/
private theorem correct [IsDomain P] (a : Atlas π j d n) (dreg : Triple d) {s t : K}
    (hs : Over j (d 0 * d 1) s) (ht : Over j (d 0 * d 2) t)
    (hst : Over j (d 1 * d 2) (t - s)) :
    ∃ u ∈ a.chart 0, ∃ v ∈ a.chart 1, ∃ w ∈ a.chart 2,
      π v - π u = s ∧ π w - π u = t := by
  obtain ⟨N, p, q, r, hp, hq, hr⟩ := common hs ht hst
  rw [mul_pow] at hp hq hr
  have h : d 2 ^ N * p + d 0 ^ N * r = d 1 ^ N * q := by
    apply a.inj
    rw [map_add, map_mul, map_mul, map_mul, ← hp, ← hq, ← hr]
    simp only [map_mul]
    ring
  obtain ⟨u, v, w, huv, huw, _⟩ :=
    patchNumerators (pow_ne_zero N (dreg.nz 0)) (dreg.reg2 N) (dreg.reg3 N) p q r h
  obtain ⟨x, hx, hu⟩ := a.fractions 0 u N
  obtain ⟨y, hy, hv⟩ := a.fractions 1 v N
  obtain ⟨z, hz, hw⟩ := a.fractions 2 w N
  have nz (i : Fin 3) : j (d i ^ N) ≠ 0 :=
    (map_ne_zero_iff j a.inj).mpr (pow_ne_zero N (dreg.nz i))
  exact ⟨x, hx, y, hy, z, hz, difference (nz 0) (nz 1) hp hu hv huv,
    difference (nz 0) (nz 2) hq hu hw huw⟩

/-- A choice of coefficient on a layer is unique after reduction, and any lift works. -/
private theorem coeff_iff (a : Atlas π j d n) {l : ℕ} (hl : l ≤ n) {x b c : T}
    (hb : x - b * a.gen l ∈ a.F (l+1)) :
    x - c * a.gen l ∈ a.F (l+1) ↔ π c = π b := by
  rw [← sub_eq_zero, ← map_sub, ← a.faithful l hl, sub_mul]
  constructor
  · intro hc
    simpa only [sub_sub_sub_cancel_left] using (a.F (l+1)).sub_mem hb hc
  · intro h
    simpa only [sub_sub_sub_cancel_right] using (a.F (l+1)).sub_mem hb h

private theorem ofSup {A B : Subring T} {x : T}
    (hx : x ∈ A.toAddSubgroup ⊔ B.toAddSubgroup) : x ∈ A ⊔ B := by
  have h : A.toAddSubgroup ⊔ B.toAddSubgroup ≤ (A ⊔ B).toAddSubgroup :=
    sup_le (show A ≤ A ⊔ B from le_sup_left) (show B ≤ A ⊔ B from le_sup_right)
  exact h hx

/-- Correct the two differences simultaneously modulo the next filtration ideal. -/
private theorem layer [IsDomain P] (a : Atlas π j d n) (dreg : Triple d)
    {l : ℕ} (hl : l ≤ n) :
    Patches (a.chart 0).toAddSubgroup (a.chart 1).toAddSubgroup (a.chart 2).toAddSubgroup
      (a.F l).toAddSubgroup (a.F (l+1)).toAddSubgroup := by
  intro x y hx hy hxy hfx hfy
  obtain ⟨p, hp, sp⟩ := a.coeff 0 1 l hl x (ofSup hx) hfx
  obtain ⟨q, hq, sq⟩ := a.coeff 0 2 l hl y (ofSup hy) hfy
  obtain ⟨r, hr, sr⟩ := a.coeff 1 2 l hl (y - x) (ofSup hxy) ((a.F l).sub_mem hfy hfx)
  have h : π q - π p = π r := by
    rw [← map_sub]
    apply (coeff_iff a hl hr).mp
    rw [sub_mul, sub_sub_sub_comm]
    exact (a.F (l+1)).sub_mem hq hp
  rw [← h] at sr
  obtain ⟨u, hu, v, hv, w, hw, hvu, hwu⟩ := correct a dreg sp sq sr
  refine ⟨u * a.gen l, (a.chart 0).mul_mem hu (a.constants 0 l hl),
    v * a.gen l, (a.chart 1).mul_mem hv (a.constants 1 l hl),
    w * a.gen l, (a.chart 2).mul_mem hw (a.constants 2 l hl),
    (a.F l).mul_mem_left u (a.mem l hl), (a.F l).mul_mem_left v (a.mem l hl),
    (a.F l).mul_mem_left w (a.mem l hl), ?_, ?_⟩
  · rw [← sub_mul]
    exact (coeff_iff a hl hp).mpr ((map_sub π v u).trans hvu)
  · rw [← sub_mul]
    exact (coeff_iff a hl hq).mpr ((map_sub π w u).trans hwu)

/-- On the intersection the common coefficient belongs to the original ring. -/
private theorem coefficient [IsDomain P] (a : Atlas π j d n) (dreg : Triple d)
    {l : ℕ} (hl : l ≤ n) {x : T} (hx : x ∈ ⨅ i, a.chart i) (hfx : x ∈ a.F l) :
    ∃ b : T, x - b * a.gen l ∈ a.F (l+1) ∧ ∃ p, j p = π b := by
  have localCoeff (i : Fin 3) :=
    a.coeff i i l hl x (by rw [sup_idem]; exact Subring.mem_iInf.mp hx i) hfx
  obtain ⟨b, hb, _⟩ := localCoeff 0
  refine ⟨b, hb, descend a.inj dreg ?_⟩
  intro i
  obtain ⟨c, hc, h⟩ := localCoeff i
  rw [← (coeff_iff a hl hb).mp hc]
  exact h

/-- Lift a prescribed residue on all three charts, then remove their discrepancies. -/
private theorem lift [IsDomain P] (a : Atlas π j d n) (dreg : Triple d) (p : P) :
    ∃ x ∈ ⨅ i, a.chart i, π x = j p := by
  have onChart (i : Fin 3) : ∃ x ∈ a.chart i, π x = j p := by
    simpa using a.fractions i p 0
  obtain ⟨x, hx, px⟩ := onChart 0
  obtain ⟨y, hy, py⟩ := onChart 1
  obtain ⟨z, hz, pz⟩ := onChart 2
  -- Beyond n+1 the atlas imposes no conditions. Keep the last ideal there.
  let G : ℕ → AddSubgroup T := fun l => (a.F (min l (n+1))).toAddSubgroup
  have eqG (l : ℕ) (hl : l ≤ n+1) : G l = (a.F l).toAddSubgroup := by
    simp only [G, min_eq_left hl]
  have dec (l : ℕ) : G (l+1) ≤ G l := by
    by_cases hl : l ≤ n
    · rw [eqG (l+1) (by omega), eqG l (by omega)]
      exact fun _ h => a.step l hl h
    · have h : min (l+1) (n+1) = min l (n+1) := by omega
      exact le_of_eq (congrArg (fun k => (a.F k).toAddSubgroup) h)
  have bot : G (1 + n) = ⊥ := by
    rw [Nat.add_comm 1, eqG _ le_rfl, a.bot]
    rfl
  have step (l : ℕ) (_ : 1 ≤ l) (hlt : l < 1 + n) :
      Patches (a.chart 0).toAddSubgroup (a.chart 1).toAddSubgroup (a.chart 2).toAddSubgroup
        (G l) (G (l+1)) := by
    rw [eqG l (by omega), eqG (l+1) (by omega)]
    exact layer a dreg (by omega)
  have ker (t : T) : t - x ∈ G 1 ↔ π t = j p := by
    rw [eqG 1 (by omega), a.ker]
    change t - x ∈ RingHom.ker π ↔ _
    rw [RingHom.mem_ker, map_sub, px, sub_eq_zero]
  obtain ⟨r, hr₀, hr₁, hr₂, hr⟩ := patchFiltered _ _ _ G dec (j := 1) (t := n) bot step
    x y z hx hy hz ((ker _).mpr py) ((ker _).mpr pz)
  refine ⟨r, Subring.mem_iInf.mpr ?_, (ker _).mp hr⟩
  intro i
  fin_cases i
  · exact hr₀
  · exact hr₁
  · exact hr₂

/-- On layer zero the common coefficient is the residue itself. -/
private theorem reduction [IsDomain P] (a : Atlas π j d n) (dreg : Triple d) :
    let S := ⨅ i, a.chart i
    ∃ ρ : S →+* P, (∀ x : S, j (ρ x) = π x.val) ∧ Function.Surjective ρ := by
  let S := ⨅ i, a.chart i
  have pre (x : S) : ∃ p, j p = π x.val := by
    obtain ⟨b, hb, p, hp⟩ := coefficient a dreg (Nat.zero_le n) x.property
      (by rw [a.top]; exact Submodule.mem_top)
    rw [a.first, mul_one, Nat.zero_add, a.ker, RingHom.mem_ker, map_sub, sub_eq_zero] at hb
    exact ⟨p, hp.trans hb.symm⟩
  choose f hf using pre
  let ρ : S →+* P :=
    { toFun := f
      map_zero' := a.inj ((hf 0).trans ((map_zero π).trans (map_zero j).symm))
      map_one' := a.inj ((hf 1).trans ((map_one π).trans (map_one j).symm))
      map_add' := by
        intro x y
        apply a.inj
        rw [hf, map_add j, hf, hf]
        exact map_add π x.val y.val
      map_mul' := by
        intro x y
        apply a.inj
        rw [hf, map_mul j, hf, hf]
        exact map_mul π x.val y.val }
  refine ⟨ρ, hf, ?_⟩
  intro p
  obtain ⟨x, hx, hp⟩ := lift a dreg p
  exact ⟨⟨x, hx⟩, a.inj ((hf ⟨x, hx⟩).trans hp)⟩

end MPatch

/-- The common subring of the charts has the prescribed reduction and rank-one flag. -/
theorem glueAtlas {T P K : Type} [CommRing T] [CommRing P] [IsDomain P] [Field K]
    {π : T →+* K} {j : P →+* K} {d : Fin 3 → P} {n : ℕ}
    (a : Atlas π j d n) (dreg : Triple d) :
    let S := ⨅ i, a.chart i
    ∃ (ρ : S →+* P) (f : Flag ρ n),
      (∀ x : S, j (ρ x) = π x.val) ∧ ∀ l, l ≤ n → (f.gen l).val = a.gen l := by
  let S := ⨅ i, a.chart i
  obtain ⟨ρ, hρ, onto⟩ := MPatch.reduction a dreg
  let gen : ℕ → S := fun l => if hl : l ≤ n then
    ⟨a.gen l, Subring.mem_iInf.mpr (fun i => a.constants i l hl)⟩ else 0
  have hgen (l : ℕ) (hl : l ≤ n) : (gen l).val = a.gen l := by
    simp only [gen, dif_pos hl]
  have zero (x : S) : π x.val = 0 ↔ ρ x = 0 := by
    rw [← hρ x, map_eq_zero_iff j a.inj]
  refine ⟨ρ, {
    onto := onto
    pos := a.pos
    F := fun l => (a.F l).comap S.subtype
    gen := gen
    top := by rw [a.top, Ideal.comap_top]
    ker := ?_
    bot := ?_
    step := fun l hl _ hx => a.step l hl hx
    first := Subtype.ext ((hgen 0 (Nat.zero_le n)).trans a.first)
    last := Subtype.ext ((hgen n le_rfl).trans a.last)
    span := ?_
    faithful := ?_
  }, hρ, hgen⟩
  · ext x
    rw [Ideal.mem_comap, a.ker, RingHom.mem_ker, RingHom.mem_ker]
    exact zero x
  · ext x
    rw [Ideal.mem_comap, a.bot, Ideal.mem_bot, Ideal.mem_bot]
    exact ⟨fun h => Subtype.ext h, fun h => by rw [h, map_zero]⟩
  · intro l hl x
    change x.val ∈ a.F l ↔ ∃ y : S, x.val - y.val * (gen l).val ∈ a.F (l+1)
    rw [hgen l hl]
    constructor
    · intro hx
      obtain ⟨b, hb, p, hp⟩ := MPatch.coefficient a dreg hl x.property hx
      obtain ⟨y, hy⟩ := onto p
      refine ⟨y, (MPatch.coeff_iff a hl hb).mpr ?_⟩
      rw [← hρ y, hy, hp]
    · rintro ⟨y, hy⟩
      simpa only [sub_add_cancel] using
        (a.F l).add_mem (a.step l hl hy) ((a.F l).mul_mem_left y.val (a.mem l hl))
  · intro l hl x
    change x.val * (gen l).val ∈ a.F (l+1) ↔ ρ x = 0
    rw [hgen l hl, a.faithful l hl, zero x]

end MO176296

/-! ## Verifying the chart hypotheses -/

namespace MO176296.LocalLift

variable {R B Q T P K : Type} [CommRing R] [CommRing B] [CommRing Q] [CommRing T]
    [CommRing P] [Field K] {ρ : R →+* B} {φ : B →+* P} {n : ℕ}
    {w : Flag ρ n} {k : Block φ} {j : P →+* K}
    {h : R →+* T} {π : T →+* K} {p : Parameters ρ k}
    {x y : T} {E : R} {i : Fin 3}

theorem make_atlas [CharP P 5] (b : Bridge w p j h π)
    (s t : Fin 3 → T) (rt : ∀ i, RootAt p j h π i (s i) (t i)) :
    ∃ a : Atlas π j (fun i => φ (k.a i*k.b i)) n,
    (∀ l, a.gen l = h (w.gen l)) ∧ ∀ i, a.chart i = localRing h (s i) (t i) (p.den i) := by
  refine ⟨{
    inj := b.inj
    pos := w.pos
    F := fun l => Ideal.map h (w.F l)
    gen := fun l => h (w.gen l)
    top := by rw [w.top,Ideal.map_top]
    ker := b.ker_eq
    bot := by rw [w.bot,Ideal.map_bot]
    step := fun l hl => Ideal.map_mono (w.step l hl)
    first := by rw [w.first,map_one]
    last := by rw [w.last,map_ofNat]
    faithful := b.faithful
    mem := fun l hl => Ideal.mem_map_of_mem h (gen_in w hl)
    chart := fun i => localRing h (s i) (t i) (p.den i)
    constants := fun i l _ => local_base _ _ _ _ _
    fractions := fun i => chart_fractions b (rt i)
    coeff := ?_
    },fun _ => rfl,fun _ => rfl⟩
  intro i k' l hl x hx hf
  let e := p.den i * p.den k'
  have eu : IsUnit (h e) := by
    rw [show e=p.den i*p.den k' from rfl,map_mul]
    exact (b.localUnit i).mul (b.localUnit k')
  have di : p.den i ∣ e := dvd_mul_right _ _
  have dk : p.den k' ∣ e := dvd_mul_left _ _
  have ht : x ∈ localRing h (s i) (t i) e :=
    sup_le (join_le b (rt i) di eu di (rt i)) (join_le b (rt i) di eu dk (rt k')) hx
  have ee : φ (ρ e) = φ (k.a i * k.b i) * φ (k.a k' * k.b k') := by
    simp only [e,map_mul,Parameters.den,p.a_eq,p.b_eq]
  simpa only [ee] using coeff_chart b (rt i) eu l hl ht hf

theorem all_coeff (k : Block φ) (a : P) :
    ∃ r : B, a - φ r ∈ Ideal.span (Set.range k.v) := by
  let H := Ideal.span (Set.range k.v)
  let q := Ideal.Quotient.mk H
  have incl := k.whole ((q.comp φ).range.comap q)
    (fun r => RingHom.mem_range.mpr ⟨r,rfl⟩)
    (fun i => RingHom.mem_range.mpr ⟨0,by
      rw [map_zero]
      exact (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))).symm⟩) a
  obtain ⟨r,hr⟩ := RingHom.mem_range.mp incl
  exact ⟨r,Ideal.Quotient.eq.mp hr.symm⟩

end MO176296.LocalLift

/-! ## Lifting maps to the common ring -/

namespace MO176296.LocalLift

variable {R B Q T P K : Type} [CommRing R] [CommRing B] [CommRing Q] [CommRing T]
    [CommRing P] [Field K] {ρ : R →+* B} {φ : B →+* P} {n : ℕ}
    {w : Flag ρ n} {k : Block φ} {j : P →+* K}
    {h : R →+* T} {π : T →+* K} {p : Parameters ρ k}
    {x y : T} {E : R} {i : Fin 3}

/-- The action on any element whose residue lies in P. -/
structure Action (j : P →+* K) (h : R →+* T) (π : T →+* K) (g : P →+* P)
    (F : T →+* T) : Prop where
  base : ∀ a, F (h a) = h a
  reduces : ∀ t u, π t = j u → π (F t) = j (g u)

theorem Action.comp {g₁ g₂ : P →+* P} {f₁ f₂ : T →+* T}
    (l : Action j h π g₁ f₁) (r : Action j h π g₂ f₂) :
    Action j h π (g₁.comp g₂) (f₁.comp f₂) :=
  ⟨fun a => by rw [RingHom.comp_apply,r.base,l.base],
    fun _ _ eq => l.reduces _ _ (r.reduces _ _ eq)⟩

def Universal (p : Parameters ρ k) (h : R →+* T) (x y : T) : Prop :=
  ∀ u v, PairRoot h (p.a 0) (p.b 0) u v →
    ∃! F : T →+* T, (∀ r, F (h r) = h r) ∧ F x = u ∧ F y = v

theorem map_pair {a b : R} (r : PairRoot h a b x y) (F : T →+* T)
    (bf : ∀ a, F (h a) = h a) : PairRoot h a b (F x) (F y) := by
  have e₁ := congrArg F r.first
  have e₂ := congrArg F r.second
  simp only [map_pow,map_mul,map_sub,bf] at e₁ e₂
  exact ⟨e₁,e₂⟩

theorem over_all (b : Bridge w p j h π) (r : RootAt p j h π 0 x y)
    (g : P →+* P) (fix : ∀ a, g (φ a) = φ a) (F : T →+* T)
    (bf : ∀ a, F (h a) = h a) (fx : π (F x) = j (g (k.v (.inl 0))))
    (fy : π (F y) = j (g (k.v (.inr 0)))) : Action j h π g F := by
  refine ⟨bf,?_⟩
  intro t u ht
  obtain ⟨a,ha,ea⟩ := chart_range b r (dvd_refl _) (b.localUnit _) u
  have en : π (F (t-a)) = 0 :=
    (((b.nil _ (by rw [map_sub,ht,ea,sub_self] : π (t-a) = 0)).map F).map π).eq_zero
  rw [map_sub,map_sub,sub_eq_zero] at en
  rw [en]
  obtain ⟨m,c,ec⟩ := local_expansion r ha
  have hn : u * φ (ρ (p.den 0)) ^ m =
      pairSum φ (k.v (.inl 0)) (k.v (.inr 0)) (fun i j => ρ (c i j)) := by
    apply b.inj
    rw [map_mul,map_pow,←b.comm,←ea,←map_pow,←map_mul,ec,pair_reduce b r]
  have hd : IsUnit (π (h (p.den 0))) := (b.localUnit 0).map π
  apply (hd.pow m).mul_right_cancel
  rw [← bf (p.den 0),←map_pow,←map_mul,←map_pow,←map_mul,ec]
  have hn' := congrArg (j.comp g) hn
  simpa only [pairSum,RingHom.comp_apply,map_mul,map_sum,map_pow,bf,b.comm,fix,fx,fy]
    using hn'.symm

variable [CharP P 5]

theorem action_exists (b : Bridge w p j h π) (r : RootAt p j h π 0 x y)
    (un : Universal p h x y) (g : P →+* P) (fix : ∀ a, g (φ a) = φ a) :
    ∃ F : T →+* T, Action j h π g F := by
  obtain ⟨s,t,rt,hs,ht⟩ := picked (i:=0) b (full_range b r (g (k.v (.inl 0))))
    (full_range b r (g (k.v (.inr 0)))) (by
      rw [←map_pow,←map_pow,←k.ha,fix,b.comm,p.a_eq]) (by
      rw [b.comm,b.comm,p.a_eq,p.b_eq,←fix (k.a 0),←fix (k.b 0),k.hb,k.ha]
      simp only [map_mul,map_pow,map_sub])
  obtain ⟨F,⟨bf,fx,fy⟩,_⟩ := un s t rt
  exact ⟨F,over_all b r g fix F bf (by rwa [fx]) (by rwa [fy])⟩

theorem action_eq (b : Bridge w p j h π) (r : RootAt p j h π 0 x y)
    (un : Universal p h x y)
    {g₁ g₂ : P →+* P} {f₁ f₂ : T →+* T} (act : Action j h π g₁ f₁)
    (act' : Action j h π g₂ f₂) (eq : ∀ u, g₁ u = g₂ u) : f₁ = f₂ := by
  have h1 := map_pair r.toPairRoot f₁ act.base
  have h2 := map_pair r.toPairRoot f₂ act'.base
  obtain ⟨e₁,e₂⟩ := unique_roots b h1 h2 (by rw [act.reduces _ _ r.left,act'.reduces _ _ r.left,eq])
    (by rw [act.reduces _ _ r.right,act'.reduces _ _ r.right,eq])
  exact (un _ _ h2).unique ⟨act.base,e₁,e₂⟩ ⟨act'.base,rfl,rfl⟩

end MO176296.LocalLift

/-! ## Preserving the relations and the charts -/

namespace MO176296.LocalLift

variable {R B T P K : Type} [CommRing R] [CommRing B] [CommRing T]
    [CommRing P] [Field K] {ρ : R →+* B} {φ : B →+* P} {n : ℕ}
    {w : Flag ρ n} {k : Block φ} {j : P →+* K}
    {h : R →+* T} {π : T →+* K} {p : Parameters ρ k}
    {x y : T} {E : R} {i : Fin 3}

theorem Action.identity (j : P →+* K) (h : R →+* T) (π : T →+* K) :
    Action j h π (RingHom.id P) (RingHom.id T) :=
  ⟨fun _ => rfl, fun _ _ eq => eq⟩

variable [CharP P 5]

/-- Lift the three maps. The uniqueness of simple roots forces their relations. -/
theorem liftMoves (b : Bridge w p j h π) (r : RootAt p j h π 0 x y)
    (un : Universal p h x y) :
    ∃ H : Moves T, Action j h π k.g.X H.X ∧ Action j h π k.g.U H.U ∧
      Action j h π k.g.Z H.Z := by
  obtain ⟨X,hX⟩ := action_exists b r un k.g.X (fun a => (k.fix a).1)
  obtain ⟨U,hU⟩ := action_exists b r un k.g.U (fun a => (k.fix a).2.1)
  obtain ⟨Z,hZ⟩ := action_exists b r un k.g.Z (fun a => (k.fix a).2.2)
  have hid := Action.identity j h π
  refine ⟨⟨X,U,Z,?_,?_,?_,?_,?_⟩,hX,hU,hZ⟩
  · intro t
    exact DFunLike.congr_fun (action_eq b r un (hX.comp hU) (hU.comp (hU.comp hX)) k.g.XU) t
  · intro t
    exact DFunLike.congr_fun (action_eq b r un
      (hU.comp (hU.comp (hU.comp (hU.comp hU)))) hid k.g.U5) t
  · intro t
    exact DFunLike.congr_fun (action_eq b r un (hZ.comp hZ) hid k.g.Z2) t
  · intro t
    exact DFunLike.congr_fun (action_eq b r un (hZ.comp hX) (hX.comp hZ) k.g.ZX) t
  · intro t
    exact DFunLike.congr_fun (action_eq b r un (hZ.comp hU) (hU.comp hZ) k.g.ZU) t

theorem Action.stable (b : Bridge w p j h π) (r : RootAt p j h π i x y)
    {F : T →+* T} {g : P →+* P} (act : Action j h π g F) :
    localRing h x y (p.den i) ≤ (localRing h x y (p.den i)).comap F := by
  have hu := b.localUnit i
  obtain ⟨mx,my⟩ := roots_local b r (dvd_refl _) hu (dvd_refl _)
    (map_pair r.toPairRoot F act.base)
    ⟨_,act.reduces _ _ r.left⟩ ⟨_,act.reduces _ _ r.right⟩
  refine local_le (h:=h) (x:=x) (y:=y) (E:=p.den i)
    (S:=(localRing h x y (p.den i)).comap F) ?_ mx my ?_
  · intro a
    change F (h a) ∈ localRing h x y (p.den i)
    rw [act.base]
    exact local_base _ _ _ _ _
  · obtain ⟨u,eu⟩ := hu.exists_left_inv
    refine ⟨u,?_,eu⟩
    change F u ∈ localRing h x y (p.den i)
    apply local_inverse
    rw [←act.base (p.den i),←map_mul,eu,map_one]

end MO176296.LocalLift

/-! ## Restricting the action to the intersection -/

namespace MO176296.LocalLift

variable {R B T P K : Type} [CommRing R] [CommRing B] [CommRing T]
    [CommRing P] [Field K] {ρ : R →+* B} {φ : B →+* P} {n : ℕ}
    {w : Flag ρ n} {k : Block φ} {j : P →+* K}
    {h : R →+* T} {π : T →+* K} {p : Parameters ρ k}
    {x y : T} {E : R} {i : Fin 3}

variable [CharP P 5]

theorem preserves (b : Bridge w p j h π)
    {s t : Fin 3 → T} (r : ∀ i, RootAt p j h π i (s i) (t i))
    {a : Atlas π j (fun i => φ (k.a i * k.b i)) n}
    (ch : ∀ i, a.chart i = localRing h (s i) (t i) (p.den i))
    {F : T →+* T} {g : P →+* P} (act : Action j h π g F) :
    ∀ u : T, u ∈ ⨅ i, a.chart i → F u ∈ ⨅ i, a.chart i := by
  intro u hu
  apply Subring.mem_iInf.mpr
  intro i
  have hi := Subring.mem_iInf.mp hu i
  rw [ch i] at hi ⊢
  exact act.stable b (r i) hi

def restrict (S : Subring T) (F : T →+* T) (hf : ∀ u, u ∈ S → F u ∈ S) : S →+* S :=
  (F.comp S.subtype).codRestrict S fun u => hf u u.property

theorem restrictMoves (H : Moves T) (S : Subring T)
    (hX : ∀ u, u ∈ S → H.X u ∈ S) (hU : ∀ u, u ∈ S → H.U u ∈ S)
    (hZ : ∀ u, u ∈ S → H.Z u ∈ S) :
    ∃ G : Moves S, (∀ x : S, (G.X x).val = H.X x.val) ∧
      (∀ x : S, (G.U x).val = H.U x.val) ∧ (∀ x : S, (G.Z x).val = H.Z x.val) :=
  ⟨⟨restrict S H.X hX, restrict S H.U hU, restrict S H.Z hZ,
    fun x => Subtype.ext (H.XU x.val), fun x => Subtype.ext (H.U5 x.val),
    fun x => Subtype.ext (H.Z2 x.val), fun x => Subtype.ext (H.ZX x.val),
    fun x => Subtype.ext (H.ZU x.val)⟩,fun _ => rfl,fun _ => rfl, fun _ => rfl⟩

end MO176296.LocalLift

/-! ## The matrix obstruction -/

/-!
The matrix obstruction used for the counterexample to MathOverflow 176296.
The calculation works with any positive number of pairs. It needs only that
the kernel of reduction is nilpotent.
-/

namespace MO176296
open Matrix

variable {n : Type} [Fintype n] [DecidableEq n]
variable {R : Type} [CommRing R]

abbrev Mat (n R : Type) := Matrix (n ⊕ n) (n ⊕ n) R

def diagX (n R : Type) [Fintype n] [DecidableEq n] [CommRing R] : Mat n R :=
  fromBlocks 2 0 0 1

def transU (n R : Type) [Fintype n] [DecidableEq n] [CommRing R] : Mat n R :=
  fromBlocks 1 1 0 1

private theorem formQ :
    (1 + transU n R)^2 = (fromBlocks 4 4 0 4 : Mat n R) := by
  rw [transU, ← fromBlocks_one, fromBlocks_add, sq, fromBlocks_multiply,
      fromBlocks_inj]
  repeat' apply And.intro
  all_goals norm_num

private theorem killStep (Y : Mat n R) (h5 : 5 • Y = 0)
    (h : diagX n R * Y = (1 + transU n R)^2 * Y * diagX n R) : Y = 0 := by
  obtain ⟨A,B,C,D,rfl⟩ : ∃ A B C D : Matrix n n R, Y = fromBlocks A B C D :=
    ⟨_, _, _, _, (fromBlocks_toBlocks Y).symm⟩
  rw [diagX, formQ, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_multiply,
      fromBlocks_inj] at h
  obtain ⟨ha,hb,hc,hd⟩ := h
  have h5a : (5 : Matrix n n R) * A = 0 := by
    rw [show (5 : Matrix n n R) * A = 5 • A by
      simp]
    exact congrArg Matrix.toBlocks₁₁ h5
  have h5b : (5 : Matrix n n R) * B = 0 := by
    rw [show (5 : Matrix n n R) * B = 5 • B by
      simp]
    exact congrArg Matrix.toBlocks₁₂ h5
  have h5c : (5 : Matrix n n R) * C = 0 := by
    rw [show (5 : Matrix n n R) * C = 5 • C by
      simp]
    exact congrArg Matrix.toBlocks₂₁ h5
  have h5d : (5 : Matrix n n R) * D = 0 := by
    rw [show (5 : Matrix n n R) * D = 5 • D by
      simp]
    exact congrArg Matrix.toBlocks₂₂ h5
  simp only [zero_mul, one_mul, mul_zero, mul_one, zero_add, add_zero] at ha hb hc hd
  have hc0 : C = 0 := by
    calc
      C = 3 * (5*C) + 2 * (C - 4*C*2) := by noncomm_ring
      _ = 0 := by rw [h5c, sub_eq_zero.mpr hc]; simp
  have hd0 : D = 0 := by
    calc
      D = -(5*D) - 2 * (D - 4*D) := by noncomm_ring
      _ = 0 := by rw [h5d, sub_eq_zero.mpr hd]; simp
  simp only [hc0, hd0, mul_zero, add_zero] at ha hb
  have ha0 : A = 0 := by
    calc
      A = -(5*A) - (2*A - 4*A*2) := by noncomm_ring
      _ = 0 := by rw [h5a, sub_eq_zero.mpr ha]; simp
  have hb0 : B = 0 := by
    calc
      B = 5*B + 2 * (2*B - 4*B) := by noncomm_ring
      _ = 0 := by rw [h5b, sub_eq_zero.mpr hb]; simp
  rw [ha0,hb0,hc0,hd0]
  exact fromBlocks_zero


private theorem mapX {T : Type} [CommRing T] (f : R →+* T) :
    f.mapMatrix (diagX n R) = diagX n T := by
  rw [diagX, diagX, RingHom.mapMatrix_apply, fromBlocks_map]
  change fromBlocks (f.mapMatrix (2 : Matrix n n R)) (f.mapMatrix (0 : Matrix n n R))
    (f.mapMatrix (0 : Matrix n n R)) (f.mapMatrix (1 : Matrix n n R)) = _
  simp only [_root_.map_ofNat, _root_.map_zero, _root_.map_one]

private theorem mapU {T : Type} [CommRing T] (f : R →+* T) :
    f.mapMatrix (transU n R) = transU n T := by
  rw [transU, transU, RingHom.mapMatrix_apply, fromBlocks_map]
  change fromBlocks (f.mapMatrix (1 : Matrix n n R)) (f.mapMatrix (1 : Matrix n n R))
    (f.mapMatrix (0 : Matrix n n R)) (f.mapMatrix (1 : Matrix n n R)) = _
  simp

private def Red (I : Ideal R) (A : Mat n R) := (Ideal.Quotient.mk I).mapMatrix A

private theorem red_eq {I : Ideal R} {A B : Mat n R} :
    Red I A = Red I B ↔ ∀ i j, A i j - B i j ∈ I := by
  simp only [Red, ← Matrix.ext_iff, RingHom.mapMatrix_apply, Matrix.map_apply, Ideal.Quotient.eq]

private theorem red_zero {I : Ideal R} {A : Mat n R} :
    Red I A = 0 ↔ ∀ i j, A i j ∈ I := by
  rw [show (0 : Mat n (R ⧸ I)) = Red I (0 : Mat n R) by simp [Red], red_eq]
  simp

private theorem mulLeft {I J : Ideal R} {A B Y : Mat n R}
    (h : Red I A = Red I B) (hy : Red J Y = 0) :
    Red (I * J) (A * Y) = Red (I * J) (B * Y) := by
  rw [red_eq] at h ⊢
  rw [red_zero] at hy
  intro i j
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
  apply Ideal.sum_mem
  intro k _
  rw [← sub_mul]
  exact Ideal.mul_mem_mul (h i k) (hy k j)

private theorem mulRight {I J : Ideal R} {A B Y : Mat n R}
    (h : Red I A = Red I B) (hy : Red J Y = 0) :
    Red (I * J) (Y * A) = Red (I * J) (Y * B) := by
  rw [red_eq] at h ⊢
  rw [red_zero] at hy
  intro i j
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
  apply Ideal.sum_mem
  intro k _
  rw [← mul_sub, mul_comm (Y i k)]
  exact Ideal.mul_mem_mul (h k j) (hy i k)

private theorem liftZero (I : Ideal R) (X U Y : Mat n R)
    (h5 : (5 : R) ∈ I) (hx : Red I X = Red I (diagX n R))
    (hu : Red I U = Red I (transU n R))
    (he : X * Y = (1 + U)^2 * Y * X) (j : ℕ) :
    Red (I^j) Y = 0 := by
  induction j with
  | zero =>
    rw [red_zero, pow_zero, Ideal.one_eq_top]
    exact fun i j => Submodule.mem_top
  | succ j ih =>
    rw [pow_succ']
    have hq : Red I ((1 + U)^2) = Red I ((1 + transU n R)^2) := by
      simp only [Red, map_pow, map_add, map_one] at hu ⊢
      rw [hu]
    have h1 := mulLeft hx ih
    have h2 := mulLeft hq ih
    have h3 := mulRight hx ih
    have h4 : Red (I * I^j) (diagX n R * Y) =
        Red (I * I^j) (((1 + transU n R)^2) * (Y * diagX n R)) := by
      rw [← h1, he]
      simp only [Red, map_mul] at h2 h3 ⊢
      rw [h2, mul_assoc, h3]
    have hy5 : 5 • Red (I * I^j) Y = 0 := by
      have hy := red_zero.mp ih
      ext a b
      simp only [Red, RingHom.mapMatrix_apply, Matrix.smul_apply, Matrix.map_apply,
        Matrix.zero_apply, ← map_nsmul, Ideal.Quotient.eq_zero_iff_mem]
      simpa [nsmul_eq_mul] using Ideal.mul_mem_mul h5 (hy a b)
    apply killStep _ hy5
    simp only [Red, map_mul, map_pow, map_add, map_one, mapX, mapU] at h4 ⊢
    exact h4.trans (mul_assoc _ _ _).symm

theorem matrixObstruction [Nonempty n] (I : Ideal R) (hI : ∃ j : ℕ, I^j = ⊥)
    (X U : Mat n R) (h5 : (5 : R) ∈ I)
    (hx : (Ideal.Quotient.mk I).mapMatrix X = diagX n (R ⧸ I))
    (hu : (Ideal.Quotient.mk I).mapMatrix U = transU n (R ⧸ I))
    (hc : X * U = U^2 * X) (hp : U^5 = 1) : (5 : R) = 0 := by
  obtain ⟨j,hj⟩ := hI
  have hx' : Red I X = Red I (diagX n R) := hx.trans (mapX _).symm
  have hu' : Red I U = Red I (transU n R) := hu.trans (mapU _).symm
  have hc' : X * (U-1)^2 = (1+U)^2 * (U-1)^2 * X := by
    calc
      X * (U-1)^2 = (X*U)*U - 2*(X*U) + X := by noncomm_ring
      _ = _ := by rw [hc, mul_assoc (U^2) X U, hc]; noncomm_ring
  have hy := red_zero.mp (liftZero I X U ((U-1)^2) h5 hx' hu' hc' j)
  rw [hj] at hy
  have hz : (U-1)^2 = 0 := by
    ext a b
    exact Ideal.mem_bot.mp (hy a b)
  have hn : 5 • (U - 1) = 0 := by
    calc
      5 • (U-1) = U^5-1-(U^3+2*U^2+3*U+4)*(U-1)^2 := by
        rw [show (4 : Mat n R) = 1+1+1+1 by norm_num]
        noncomm_ring
      _ = _ := by rw [hp, hz]; simp
  let i : n := Classical.arbitrary n
  have ha : U (.inl i) (.inr i) - 1 ∈ I := by
    simpa [transU] using (red_eq.mp hu' (.inl i) (.inr i))
  have ha' : IsNilpotent (U (.inl i) (.inr i) - 1) := by
    refine ⟨j, Ideal.mem_bot.mp ?_⟩
    rw [← hj]
    exact Ideal.pow_mem_pow ha j
  have hu0 : IsUnit (U (.inl i) (.inr i)) := by
    simpa using ha'.isUnit_one_add
  have h := congrArg (fun M : Mat n R => M (.inl i) (.inr i)) hn
  apply hu0.mul_right_cancel
  simpa [nsmul_eq_mul] using h

end MO176296

/-! ## Passing to matrices on the conormal module -/

namespace MO176296
namespace MLin

variable {S P : Type} [CommRing S] [CommRing P] {π : S →+* P} {n : ℕ}
  {w : Six → S} {v : Six → P} {g : Moves P}

theorem nilKer (f : Flag π n) : (RingHom.ker π) ^ (n+1) = ⊥ := by
  have h : ∀ i, i ≤ n+1 → (RingHom.ker π) ^ i ≤ f.F i := by
    intro i hi
    induction i with
    | zero => rw [f.top]; exact le_top
    | succ i ih =>
      have hi' := Nat.le_of_succ_le_succ hi
      rw [pow_succ, Ideal.mul_le]
      intro x hx y hy
      obtain ⟨a,ha⟩ := (f.span i hi' x).mp (ih (Nat.le_of_succ_le hi) hx)
      have hxy := (f.faithful i hi' (a*y)).mpr (by
        rw [map_mul, RingHom.mem_ker.mp hy, mul_zero])
      rw [mul_right_comm a y] at hxy
      simpa only [sub_mul, sub_add_cancel] using
        add_mem (Ideal.mul_mem_right y _ ha) hxy
  exact le_bot_iff.mp ((h _ le_rfl).trans f.bot.le)

theorem five [CharP P 5] : (5 : P) = 0 := by
  simpa using CharP.cast_eq_zero P 5

/-- Antisymmetrization needs an inverse of 2 only after reduction. -/
theorem antisym [CharP P 5] (x : P) : 3 * (x - -x) = x := by
  calc
    _ = x + 5 * x := by ring
    _ = x := by rw [five, zero_mul, add_zero]

private theorem cancelSkew (b : Six → Six → S) (w : Six → S) :
    (∑ i, (∑ j, 3 * (b i j - b j i) * w j) * w i) = 0 := by
  simp only [mul_sub, sub_mul, Finset.sum_mul, Finset.sum_sub_distrib, sub_eq_zero]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => mul_right_comm _ _ _

private theorem liftRelation [CharP P 5] (f : Flag π n) (lin : LinearData v g)
    (hw : ∀ i, π (w i) = v i) (a : Six → S) (ha : π (∑ i, a i * w i) = 0) :
    ∃ d : Six → S, (∀ i, π (d i) = π (a i)) ∧
      (∀ i, d i ∈ Ideal.span (Set.range w)) ∧ (∑ i, d i * w i) = 0 := by
  simp only [map_sum, map_mul, hw] at ha
  obtain ⟨c,hc,he⟩ := lin.koszul (fun i => π (a i)) ha
  choose b hb using fun i j => f.onto (c i j)
  refine ⟨fun i => ∑ j, 3 * (b i j - b j i) * w j, ?_, ?_, cancelSkew b w⟩
  · intro i
    rw [he i, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_mul, map_ofNat, map_sub, hb, hb, hw, hc j i, antisym]
  · exact fun i => Ideal.mem_span_range_iff_exists_fun.mpr ⟨fun j => 3 * (b i j - b j i), rfl⟩

private theorem layerEval {I : Ideal S} {r a : Six → S} {z : S}
    (w : Six → S) (h : ∀ i, r i - a i * z ∈ I) :
    (∑ i, r i * w i) - (∑ i, a i * w i) * z ∈ I := by
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun i _ => ?_
  rw [mul_right_comm (a i), ← sub_mul]
  exact Ideal.mul_mem_right _ _ (h i)

/-- Move all coefficients up to the layer of the sum. Subtracting lifted
Koszul relations preserves their classes modulo the lifted variables. -/
private theorem tighten [CharP P 5] (f : Flag π n) (lin : LinearData v g)
    (hw : ∀ i, π (w i) = v i) (k : ℕ) (hk : k ≤ n+1)
    (r : Six → S) (hr : (∑ i, r i * w i) ∈ f.F k) :
    ∃ t : Six → S, (∀ i, t i ∈ f.F k) ∧
      (∑ i, t i * w i) = (∑ i, r i * w i) ∧
      ∀ i, r i - t i ∈ Ideal.span (Set.range w) := by
  induction k with
  | zero =>
    refine ⟨r, ?_, rfl, fun i => by rw [sub_self]; exact zero_mem _⟩
    rw [f.top]
    exact fun _ => Submodule.mem_top
  | succ k ih =>
    have hk' := Nat.le_of_succ_le_succ hk
    obtain ⟨t,ht,he,hd⟩ := ih (Nat.le_of_succ_le hk) (f.step k hk' hr)
    choose a ha using fun i => (f.span k hk' _).mp (ht i)
    have ht' : (∑ i, t i * w i) ∈ f.F (k+1) := he.symm ▸ hr
    have h0 : π (∑ i, a i * w i) = 0 := (f.faithful k hk' _).mp (by
      simpa only [sub_sub_cancel] using (f.F (k+1)).sub_mem ht' (layerEval w ha))
    obtain ⟨d,hdπ,hdw,hd0⟩ := liftRelation f lin hw a h0
    refine ⟨fun i => t i - d i * f.gen k, ?_, ?_, ?_⟩
    · intro i
      have hx := (f.faithful k hk' (a i - d i)).mpr (by rw [map_sub, hdπ, sub_self])
      rw [sub_mul] at hx
      simpa only [sub_add_sub_cancel] using add_mem (ha i) hx
    · simp only [sub_mul, mul_right_comm (d _) (f.gen k), Finset.sum_sub_distrib,
        ← Finset.sum_mul, hd0, zero_mul, sub_zero, he]
    · intro i
      rw [← sub_add_sub_cancel (r i) (t i) (t i - d i * f.gen k), sub_sub_cancel]
      exact add_mem (hd i) (Ideal.mul_mem_right _ _ (hdw i))

theorem coeffMem [CharP P 5] (f : Flag π n) (lin : LinearData v g)
    (hw : ∀ i, π (w i) = v i) (r : Six → S) (hr : (∑ i, r i * w i) = 0) :
    ∀ i, r i ∈ Ideal.span (Set.range w) := by
  obtain ⟨t,ht,_,hd⟩ := tighten f lin hw (n+1) le_rfl r (by rw [hr]; exact zero_mem _)
  intro i
  have hz : t i = 0 := Ideal.mem_bot.mp (f.bot ▸ ht i)
  simpa only [hz, sub_zero] using hd i

/-- In the last layer the chosen generator is 5. An expression for 5 in
the ideal would therefore give an expression for 1 after reduction. -/
theorem fiveNotMem [CharP P 5] (f : Flag π n) (lin : LinearData v g)
    (hw : ∀ i, π (w i) = v i) : (5 : S) ∉ Ideal.span (Set.range w) := by
  intro h5
  obtain ⟨r,hr⟩ := Ideal.mem_span_range_iff_exists_fun.mp h5
  have h : (∑ i, r i * w i) ∈ f.F n := by
    rw [hr, ← f.last, f.span n le_rfl]
    exact ⟨1, by rw [one_mul, sub_self]; exact zero_mem _⟩
  obtain ⟨t,ht,he,_⟩ := tighten f lin hw n (Nat.le_succ _) r h
  choose a ha using fun i => (f.span n le_rfl _).mp (ht i)
  have hz : π (1 - ∑ i, a i * w i) = 0 := by
    apply (f.faithful n le_rfl _).mp
    rw [sub_mul, one_mul]
    have hs := layerEval w ha
    rwa [he, hr, ← f.last] at hs
  simp only [map_sub, map_one, map_sum, map_mul, hw, sub_eq_zero] at hz
  exact lin.proper (Ideal.mem_span_range_iff_exists_fun.mpr ⟨fun i => π (a i), hz.symm⟩)

variable {h : Moves S}

abbrev vars (w : Six → S) := Ideal.span (Set.range w)
abbrev red (w : Six → S) := Ideal.Quotient.mk (vars w)

theorem liftVars (f : Flag π n) (hw : ∀ i, π (w i) = v i) {x : S}
    (hx : π x ∈ Ideal.span (Set.range v)) : ∃ d ∈ vars w, π d = π x := by
  apply (Ideal.mem_map_iff_of_surjective π f.onto).mp
  rwa [vars, Ideal.map_span, ← Set.range_comp, show π ∘ w = v from funext hw]

/-- Approximate a coefficient by a fixed one modulo the variables, then
correct the error in the next flag layer. -/
private theorem fixedReps (f : Flag π n) (hw : ∀ i, π (w i) = v i)
    (hg : ∀ i, i ≤ n → h.Fixed (f.gen i))
    (coeff : ∀ p : P, ∃ x : S, h.Fixed x ∧ p - π x ∈ Ideal.span (Set.range v)) :
    ∀ x : S, ∃ y : S, h.Fixed y ∧ x - y ∈ vars w := by
  have aux : ∀ i, i ≤ n+1 → ∀ x ∈ f.F i, ∃ y : S, h.Fixed y ∧ x - y ∈ vars w := by
    intro i hi
    induction hi using Nat.decreasingInduction with
    | self =>
      intro x hx
      rw [f.bot, Ideal.mem_bot] at hx
      subst x
      exact ⟨0, by simp [Moves.Fixed], by rw [sub_self]; exact zero_mem _⟩
    | of_succ i hi ih =>
      have hi' : i ≤ n := Nat.le_of_lt_succ hi
      intro x hx
      obtain ⟨a,ha⟩ := (f.span i hi' _).mp hx
      obtain ⟨y,hy,hyπ⟩ := coeff (π a)
      rw [← map_sub] at hyπ
      obtain ⟨d,hd,hdπ⟩ := liftVars f hw hyπ
      have he := (f.faithful i hi' (a-y-d)).mpr (by rw [map_sub, hdπ, sub_self])
      obtain ⟨z,hz,hzH⟩ := ih _ (add_mem ha he)
      refine ⟨z + y * f.gen i, ?_, ?_⟩
      · have ht := hg i hi'
        simp only [Moves.Fixed, map_mul, map_add, hz.1, hz.2.1, hz.2.2, hy.1, hy.2.1,
          hy.2.2, ht.1, ht.2.1, ht.2.2, and_self]
      · rw [show x - (z + y * f.gen i) =
            (x - a * f.gen i + (a-y-d) * f.gen i - z) + d * f.gen i by ring]
        exact add_mem hzH (Ideal.mul_mem_right _ _ hd)
  exact fun x => aux 0 (Nat.zero_le _) x (by rw [f.top]; exact Submodule.mem_top)

private theorem actsTrivially (rep : ∀ x : S, ∃ y : S, h.Fixed y ∧ x - y ∈ vars w)
    (D : S →+* S) (fixD : ∀ x, h.Fixed x → D x = x)
    (mem : ∀ i, D (w i) ∈ vars w) (x : S) : red w (D x) = red w x := by
  obtain ⟨y,hy,he⟩ := rep x
  have hs : vars w ≤ Ideal.comap D (vars w) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact mem i
  have hd : D x - y ∈ vars w := by
    rw [← fixD y hy, ← map_sub]
    exact hs he
  exact (Ideal.Quotient.eq.mpr hd).trans (Ideal.Quotient.eq.mpr he).symm

def Preserves (w : Six → S) (D : S →+* S) : Prop :=
  (∀ i, D (w i) ∈ vars w) ∧ ∀ x, red w (D x) = red w x

/-- The sign involution makes the lifted ideal stable under X and U.
Use actual differences so that their images vanish on the quotient. -/
theorem stableLifts [CharP P 5] (f : Flag π n) (lin : LinearData v g)
    (hg : ∀ i, i ≤ n → h.Fixed (f.gen i)) (hz : ∀ x, π (h.Z x) = g.Z (π x))
    (coeff : ∀ p : P, ∃ x : S, h.Fixed x ∧ p - π x ∈ Ideal.span (Set.range v)) :
    ∃ w : Six → S, (∀ i, π (w i) = v i) ∧ Preserves w h.X ∧ Preserves w h.U := by
  choose a ha using fun i => f.onto (v i)
  let w (i : Six) := 3 * (a i - h.Z (a i))
  have hw : ∀ i, π (w i) = v i := by
    intro i
    simp only [w, map_mul, map_ofNat, map_sub, hz, ha, lin.sign, antisym]
  have rep := fixedReps f hw hg coeff
  have hzw : ∀ i, h.Z (w i) ∈ vars w := by
    intro i
    have eq : h.Z (w i) = -w i := by
      simp only [w, map_mul, map_ofNat, map_sub, h.Z2]
      ring
    rw [eq]
    exact neg_mem (Ideal.subset_span (Set.mem_range_self i))
  have idz := actsTrivially rep h.Z (fun _ e => e.2.2) hzw
  have aux (D : S →+* S) (fixD : ∀ x, h.Fixed x → D x = x)
      (comm : ∀ x, h.Z (D x) = D (h.Z x)) : Preserves w D := by
    have mem : ∀ i, D (w i) ∈ vars w := by
      intro i
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change red w (D (3 * (a i - h.Z (a i)))) = 0
      rw [map_mul, map_sub, ← comm, map_mul, map_sub, idz, sub_self, mul_zero]
    exact ⟨mem, actsTrivially rep D fixD mem⟩
  exact ⟨w, hw, aux h.X (fun _ e => e.1) h.ZX, aux h.U (fun _ e => e.2.1) h.ZU⟩

variable {D E : S →+* S} {M N : Mat (Fin 3) (S ⧸ vars w)}

/-- Each column describes the image of one generator, with an exact
identity upstairs and only its coefficients retained modulo the ideal. -/
def Represents (w : Six → S) (D : S →+* S) (M : Mat (Fin 3) (S ⧸ vars w)) : Prop :=
  ∃ A : Mat (Fin 3) S, (red w).mapMatrix A = M ∧ ∀ j, D (w j) = ∑ i, A i j * w i

theorem represent (hd : Preserves w D) : ∃ M, Represents w D M := by
  choose a ha using fun j => Ideal.mem_span_range_iff_exists_fun.mp (hd.1 j)
  let A : Mat (Fin 3) S := Matrix.of fun i j => a j i
  exact ⟨(red w).mapMatrix A, A, rfl, fun j => (ha j).symm⟩

private theorem repOne (w : Six → S) : Represents w (RingHom.id S) 1 := by
  exact ⟨1, map_one _, fun j => by simp [Matrix.one_apply, ite_mul]⟩

/-- Before reduction the composite has matrix A times D(B). The action
of D on the second factor disappears in the quotient. -/
private theorem Represents.mul (hm : Represents w D M) (hn : Represents w E N)
    (hd : Preserves w D) : Represents w (D.comp E) (M * N) := by
  obtain ⟨A,rfl,hA⟩ := hm
  obtain ⟨B,rfl,hB⟩ := hn
  refine ⟨A * D.mapMatrix B, ?_, ?_⟩
  · rw [map_mul]
    congr 1
    exact Matrix.ext fun i j => hd.2 _
  · intro j
    rw [RingHom.comp_apply, hB, map_sum]
    simp only [map_mul, hA, Finset.mul_sum, Matrix.mul_apply, Finset.sum_mul,
      RingHom.mapMatrix_apply, Matrix.map_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    ring

private theorem repEq [CharP P 5] (f : Flag π n) (lin : LinearData v g)
    (hw : ∀ i, π (w i) = v i) (hm : Represents w D M) (hn : Represents w E N)
    (he : ∀ j, D (w j) = E (w j)) : M = N := by
  obtain ⟨A,rfl,hA⟩ := hm
  obtain ⟨B,rfl,hB⟩ := hn
  refine Matrix.ext fun i j => ?_
  change red w (A i j) = red w (B i j)
  apply Ideal.Quotient.eq.mpr
  refine coeffMem f lin hw (fun k => A k j - B k j) ?_ i
  simp only [sub_mul, Finset.sum_sub_distrib, ← hA, ← hB, he, sub_self]

theorem matrixRelations [CharP P 5] (f : Flag π n) (lin : LinearData v g)
    (hw : ∀ i, π (w i) = v i) (hx : Preserves w h.X) (hu : Preserves w h.U)
    (rx : Represents w h.X M) (ru : Represents w h.U N) :
    M * N = N^2 * M ∧ N^5 = 1 := by
  constructor
  · rw [sq, mul_assoc]
    exact repEq f lin hw (rx.mul ru hx) (ru.mul (ru.mul rx hu) hu) (fun j => h.XU _)
  · have r5 := ru.mul (ru.mul (ru.mul (ru.mul ru hu) hu) hu) hu
    rw [pow_succ', pow_succ', pow_succ', sq]
    exact repEq f lin hw r5 (repOne w) (fun j => h.U5 _)

abbrev residual (π : S →+* P) (w : Six → S) := (RingHom.ker π).map (red w)

/-- Two lifts of the same action on the variables over P differ, entry
by entry, by an element of the image of the reduction kernel. -/
private theorem Represents.reduce (hm : Represents w D M) (f : Flag π n) (lin : LinearData v g)
    (hw : ∀ i, π (w i) = v i) (B : Mat (Fin 3) S)
    (hB : ∀ j, π (D (w j)) = ∑ i, π (B i j) * v i) :
    (Ideal.Quotient.mk (residual π w)).mapMatrix M =
    (Ideal.Quotient.mk (residual π w)).mapMatrix ((red w).mapMatrix B) := by
  obtain ⟨A,rfl,hA⟩ := hm
  refine Matrix.ext fun i j => ?_
  have h0 : (∑ k, π (A k j - B k j) * v k) = 0 := by
    have hj := hB j
    simp only [hA, map_sum, map_mul, hw] at hj
    simp only [map_sub, sub_mul, Finset.sum_sub_distrib, hj, sub_self]
  obtain ⟨a,_,ha⟩ := lin.koszul (fun k => π (A k j - B k j)) h0
  have hz : π (A i j - B i j) ∈ Ideal.span (Set.range v) :=
    Ideal.mem_span_range_iff_exists_fun.mpr ⟨a i, (ha i).symm⟩
  obtain ⟨d,hd,hdπ⟩ := liftVars f hw hz
  have hd0 : red w d = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hd
  have hk : A i j - B i j - d ∈ RingHom.ker π := by
    rw [RingHom.mem_ker, map_sub, hdπ, sub_self]
  apply Ideal.Quotient.eq.mpr
  change red w (A i j) - red w (B i j) ∈ residual π w
  simpa only [map_sub, hd0, sub_zero] using Ideal.mem_map_of_mem (red w) hk

theorem reduceX (f : Flag π n) (lin : LinearData v g) (hw : ∀ i, π (w i) = v i)
    (hx : ∀ x, π (h.X x) = g.X (π x)) (rx : Represents w h.X M) :
    (Ideal.Quotient.mk (residual π w)).mapMatrix M = diagX (Fin 3) _ := by
  have hb : ∀ j, π (h.X (w j)) = ∑ i, π (diagX (Fin 3) S i j) * v i := by
    rintro (j|j) <;>
      simp [hx, hw, lin.Xx, lin.Xy, Fintype.sum_sum_type, diagX, Matrix.ofNat_apply,
        Matrix.one_apply, map_ofNat, apply_ite, ite_mul]
  refine (rx.reduce f lin hw _ hb).trans (Matrix.ext ?_)
  rintro (i|i) (j|j) <;> by_cases e : i = j <;>
    simp [RingHom.mapMatrix_apply, diagX, Matrix.ofNat_apply, e, map_ofNat]

theorem reduceU (f : Flag π n) (lin : LinearData v g) (hw : ∀ i, π (w i) = v i)
    (hu : ∀ x, π (h.U x) = g.U (π x)) (ru : Represents w h.U M) :
    (Ideal.Quotient.mk (residual π w)).mapMatrix M = transU (Fin 3) _ := by
  have hb : ∀ j, π (h.U (w j)) = ∑ i, π (transU (Fin 3) S i j) * v i := by
    rintro (j|j) <;>
      simp [hu, hw, lin.Ux, lin.Uy, Fintype.sum_sum_type, transU, Matrix.one_apply,
        apply_ite, ite_mul, add_comm]
  refine (ru.reduce f lin hw _ hb).trans (Matrix.ext ?_)
  rintro (i|i) (j|j) <;> by_cases e : i = j <;>
    simp [RingHom.mapMatrix_apply, transU, e]

end MLin

/-- A rank-one flag ending in 5 cannot carry lifts of the given action. -/
theorem noLinearLift {S P : Type} [CommRing S] [CommRing P] [IsDomain P] [CharP P 5]
    {π : S →+* P} {n : ℕ} (f : Flag π n) (h : Moves S) (g : Moves P) (v : Six → P)
    (lin : LinearData v g) (hg : ∀ i, i ≤ n → h.Fixed (f.gen i))
    (hx : ∀ x, π (h.X x) = g.X (π x)) (hu : ∀ x, π (h.U x) = g.U (π x))
    (hz : ∀ x, π (h.Z x) = g.Z (π x))
    (coeff : ∀ p : P, ∃ x : S, h.Fixed x ∧ p - π x ∈ Ideal.span (Set.range v)) : False := by
  obtain ⟨w,hw,hX,hU⟩ := MLin.stableLifts f lin hg hz coeff
  obtain ⟨X,rx⟩ := MLin.represent hX
  obtain ⟨U,ru⟩ := MLin.represent hU
  obtain ⟨hc,hp⟩ := MLin.matrixRelations f lin hw hX hU rx ru
  have hI : ∃ j : ℕ, MLin.residual π w ^ j = ⊥ := by
    refine ⟨n+1, ?_⟩
    rw [MLin.residual, ← Ideal.map_pow, MLin.nilKer f, Ideal.map_bot]
  have h5 : (5 : S ⧸ MLin.vars w) ∈ MLin.residual π w := by
    have hk : (5 : S) ∈ RingHom.ker π := by rw [RingHom.mem_ker, map_ofNat, MLin.five]
    simpa only [map_ofNat] using Ideal.mem_map_of_mem (MLin.red w) hk
  have hz5 := matrixObstruction _ hI X U h5
    (MLin.reduceX f lin hw hx rx) (MLin.reduceU f lin hw hu ru) hc hp
  apply MLin.fiveNotMem f lin hw
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_ofNat]
  exact hz5

end MO176296

/-! ## The universal pair algebra -/

namespace MO176296
namespace MRoot

open Polynomial

variable {R A S : Type} [CommRing R] [CommRing A] [CommRing S]

private theorem coord_bijective [Algebra R A] (b : PowerBasis R A) :
    Function.Bijective (fun c : Fin b.dim → R =>
      ∑ i, algebraMap R A (c i) * b.gen ^ i.val) := by
  have h : (fun c : Fin b.dim → R => ∑ i, algebraMap R A (c i) * b.gen ^ i.val) =
      b.basis.equivFun.symm := by
    funext c
    simp only [Module.Basis.equivFun_symm_apply, b.basis_eq_pow, Algebra.smul_def]
  rw [h]
  exact b.basis.equivFun.symm.bijective

-- The zero ring also has unique coordinates of any prescribed length.
private theorem adjoin_bijective (p : R[X]) (n : ℕ)
    (h : ∀ [Nontrivial R], p.Monic ∧ p.natDegree = n) :
    Function.Bijective (fun c : Fin n → R =>
      ∑ i, AdjoinRoot.of p (c i) * AdjoinRoot.root p ^ i.val) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · have := (AdjoinRoot.of p).codomain_trivial
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
  obtain ⟨hp, rfl⟩ := h
  exact coord_bijective (AdjoinRoot.powerBasis' hp)

private theorem tower_bijective (f : R →+* A) (g : A →+* S) (x : A) (y : S)
    (hx : Function.Bijective (fun c : Fin 4 → R => ∑ i, f (c i) * x ^ i.val))
    (hy : Function.Bijective (fun d : Fin 10 → A => ∑ j, g (d j) * y ^ j.val)) :
    Function.Bijective (pairSum (g.comp f) (g x) y) := by
  let e : (Fin 4 → Fin 10 → R) ≃ S :=
    (Equiv.piComm (fun _ _ => R)).trans
      (((Equiv.refl (Fin 10)).arrowCongr (Equiv.ofBijective _ hx)).trans
        (Equiv.ofBijective _ hy))
  have eqn : pairSum (g.comp f) (g x) y = e := by
    funext c
    change pairSum (g.comp f) (g x) y c =
      ∑ j : Fin 10, g (∑ i : Fin 4, f (c i j) * x ^ i.val) * y ^ j.val
    unfold pairSum
    rw [Finset.sum_comm]
    simp only [RingHom.comp_apply, map_sum, map_mul, map_pow, Finset.sum_mul]
  rw [eqn]
  exact e.bijective

private theorem second_degree [Nontrivial R] (a b : R) :
    ((X ^ 5 - C a * X) ^ 2 - C b).Monic ∧
      ((X ^ 5 - C a * X) ^ 2 - C b).natDegree = 10 := by
  have lt : (C a * X).natDegree < (X ^ 5 : R[X]).natDegree :=
    (natDegree_C_mul_le a X).trans_lt (by rw [natDegree_X, natDegree_X_pow]; decide)
  have m := (monic_X_pow 5).sub_of_left (degree_lt_degree lt)
  have d : ((X ^ 5 - C a * X) ^ 2).natDegree = 10 := by
    rw [m.natDegree_pow, natDegree_sub_eq_left_of_natDegree_lt lt, natDegree_X_pow]
  exact ⟨(m.pow 2).sub_of_left (degree_lt_degree (by rw [natDegree_C, d]; decide)),
    natDegree_sub_C.trans d⟩

private theorem eval_first (a : R) (f : R →+* S) (x : S) :
    (X ^ 4 - C a).eval₂ f x = 0 ↔ x ^ 4 = f a := by
  rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero]

private theorem eval_second (a b : R) (f : R →+* S) (y : S) :
    ((X ^ 5 - C a * X) ^ 2 - C b).eval₂ f y = 0 ↔ (y ^ 5 - f a * y) ^ 2 = f b := by
  simp only [eval₂_sub, eval₂_pow, eval₂_mul, eval₂_X, eval₂_C, sub_eq_zero]

end MRoot

open Polynomial MRoot in
theorem existsPair (R : Type) [CommRing R] (a b : R) :
    ∃ (S : Type) (_ : CommRing S) (f : R →+* S) (x y : S),
      Nonempty (PairAlgebra f a b x y) := by
  let p : R[X] := X ^ 4 - C a
  let f := AdjoinRoot.of p
  let q : (AdjoinRoot p)[X] := (X ^ 5 - C (f a) * X) ^ 2 - C (f b)
  let g := AdjoinRoot.of q
  refine ⟨AdjoinRoot q, inferInstance, g.comp f, g (AdjoinRoot.root p), AdjoinRoot.root q,
    ⟨{ first := ?_, second := ?_, basis := ?_, universal := ?_ }⟩⟩
  · have e : AdjoinRoot.root p ^ 4 = f a :=
      (eval_first a f _).mp (AdjoinRoot.eval₂_root p)
    rw [← map_pow, e, RingHom.comp_apply]
  · exact (eval_second (f a) (f b) g _).mp (AdjoinRoot.eval₂_root q)
  · have hp := adjoin_bijective p 4 (by
      intro
      exact ⟨monic_X_pow_sub_C a (by decide), natDegree_X_pow_sub_C⟩)
    have hq := adjoin_bijective q 10 (by
      intro
      exact second_degree (f a) (f b))
    exact (tower_bijective f g _ _ hp hq).existsUnique
  · intro T _ h u v huv
    have hu : p.eval₂ h u = 0 := (eval_first a h u).mpr huv.first
    let F := AdjoinRoot.lift h u hu
    have hv : q.eval₂ F v = 0 := by
      apply (eval_second (f a) (f b) F v).mpr
      simpa only [F, f, AdjoinRoot.lift_of] using huv.second
    let G := AdjoinRoot.lift F v hv
    have hG : ∀ r, G ((g.comp f) r) = h r := by
      intro r
      simp only [G, F, g, f, RingHom.comp_apply, AdjoinRoot.lift_of]
    have hx : G (g (AdjoinRoot.root p)) = u := by
      simp only [G, F, g, AdjoinRoot.lift_of, AdjoinRoot.lift_root]
    have hy : G (AdjoinRoot.root q) = v := AdjoinRoot.lift_root hv
    refine ⟨G, ⟨hG, hx, hy⟩, ?_⟩
    rintro H ⟨hH, hHx, hHy⟩
    exact AdjoinRoot.ringHom_ext (AdjoinRoot.ringHom_ext
      (RingHom.ext fun r => (hH r).trans (hG r).symm) (hHx.trans hx.symm)) (hHy.trans hy.symm)

end MO176296

/-! ## Independence by evaluation on conjugates -/

namespace MO176296
namespace MRoot

variable {P : Type} [CommRing P] [IsDomain P] [CharP P 5] {x y : P}

-- Four evaluations in x, with y already absorbed into the coefficients.
private theorem vanish_x (X : P →+* P) (hx : x ≠ 0) (hXx : X x = 2 * x)
    (d : Fin 4 → P) (hX : ∀ i, X (d i) = d i)
    (zero : (∑ i, d i * x ^ i.val) = 0) : d = 0 := by
  have inj : Function.Injective (fun i : Fin 4 => (2 : P) ^ i.val * x) := by
    have h : ∀ i j : Fin 4, (2 : ZMod 5) ^ i.val = 2 ^ j.val → i = j := by decide
    intro i j hij
    apply h i j
    apply ZMod.castHom_injective P
    rw [map_pow, map_pow, map_ofNat]
    exact mul_right_cancel₀ hx hij
  have orbit (n : ℕ) : (∑ i, d i * ((2 : P) ^ n * x) ^ i.val) = 0 := by
    induction n with
    | zero => simpa only [pow_zero, one_mul] using zero
    | succ n ih =>
      simpa only [map_sum, map_mul, map_pow, map_ofNat, hX, hXx, map_zero,
        pow_succ, mul_assoc] using congrArg X ih
  exact Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero inj (fun i => orbit i.val)

-- U separates the two signs: it adds x to one branch and subtracts x from the other.
private theorem vanish_y (U Z : P →+* P) (hx : x ≠ 0) (hUx : U x = x)
    (hUy : U y = y + x) (hZx : Z x = -x) (hZy : Z y = -y)
    (d : Fin 10 → P) (hU : ∀ i, U (d i) = d i) (hZ : ∀ i, Z (d i) = d i)
    (zero : (∑ i, d i * y ^ i.val) = 0) : d = 0 := by
  let z : Fin 5 → P := fun i => y + (i.val : P) * x
  have hz : Function.Injective z := by
    have h : ∀ i j : Fin 5, (i.val : ZMod 5) = (j.val : ZMod 5) → i = j := by decide
    intro i j hij
    apply h i j
    apply ZMod.castHom_injective P
    rw [map_natCast, map_natCast]
    exact mul_right_cancel₀ hx (add_left_cancel hij)
  have step (n : ℕ) : U (y + (n : P) * x) = y + ((n + 1 : ℕ) : P) * x := by
    rw [map_add, hUy, map_mul, map_natCast, hUx, Nat.cast_succ, add_mul, one_mul,
      ← add_assoc, add_right_comm]
  have shift (i : Fin 5) : U (z i) = z i + x := by
    simp only [z, step, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
  have sep (i j : Fin 5) : z i ≠ -z j := by
    intro eq
    have e := congrArg U eq
    rw [map_neg, shift, shift, eq, neg_add (z j) x] at e
    have h2 : (2 : P) ≠ 0 := by
      simpa only [map_ofNat, map_zero] using
        (ZMod.castHom_injective P).ne (show (2 : ZMod 5) ≠ 0 by decide)
    exact mul_ne_zero h2 hx ((two_mul x).trans (eq_neg_iff_add_eq_zero.mp (add_left_cancel e)))
  let w : Fin 5 ⊕ Fin 5 → P := Sum.elim z (fun i => -z i)
  have hw : Function.Injective w :=
    Sum.elim_injective.mpr ⟨hz, neg_injective.comp hz, sep⟩
  have orbit (n : ℕ) : (∑ i, d i * (y + (n : P) * x) ^ i.val) = 0 := by
    induction n with
    | zero => simpa only [Nat.cast_zero, zero_mul, add_zero] using zero
    | succ n ih =>
      simpa only [map_sum, map_mul, map_pow, hU, step, map_zero] using congrArg U ih
  have vanish (t : Fin 5 ⊕ Fin 5) : (∑ i, d i * w t ^ i.val) = 0 := by
    rcases t with t | t
    · exact orbit t.val
    · simpa only [w, Sum.elim_inr, z, map_sum, map_mul, map_pow, hZ, map_add,
        hZx, hZy, map_natCast, map_zero, mul_neg, neg_add] using congrArg Z (orbit t.val)
  let e := (finSumFinEquiv (m := 5) (n := 5)).symm
  exact Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero (hw.comp e.injective)
    (fun i => vanish (e i))

end MRoot

open MRoot in
theorem pair_independent {B P : Type} [CommRing B] [CommRing P] [IsDomain P] [CharP P 5]
    {φ : B →+* P} (k : Block φ) (l : Fin 3) (c : Fin 4 → Fin 10 → B)
    (zero : pairSum φ (k.v (.inl l)) (k.v (.inr l)) c = 0) : ∀ i j, c i j = 0 := by
  let x := k.v (.inl l)
  let y := k.v (.inr l)
  have hx : x ≠ 0 := by
    have hr : φ (k.a l * k.b l) ≠ 0 := k.reg.nz l
    rw [map_mul, k.ha] at hr
    exact (pow_ne_zero_iff (by decide : (4 : ℕ) ≠ 0)).mp (left_ne_zero_of_mul hr)
  let d : Fin 4 → P := fun i => ∑ j, φ (c i j) * y ^ j.val
  have hX (i) : k.g.X (d i) = d i := by
    have fix (b : B) := (k.fix b).1
    simp only [d, y, map_sum, map_mul, map_pow, k.lin.Xy, fix]
  have hzero : (∑ i, d i * x ^ i.val) = 0 := by
    simpa only [d, x, y, pairSum, Finset.sum_mul, mul_right_comm] using zero
  have hd := vanish_x k.g.X hx (k.lin.Xx l) d hX hzero
  intro i j
  have e := vanish_y k.g.U k.g.Z hx (k.lin.Ux l) (k.lin.Uy l)
    (k.lin.sign (.inl l)) (k.lin.sign (.inr l)) (fun t => φ (c i t))
    (fun t => (k.fix (c i t)).2.1) (fun t => (k.fix (c i t)).2.2) (congrFun hd i)
  exact k.inj ((congrFun e j).trans (map_zero φ).symm)

end MO176296

/-! ## Contradiction on a single block -/

namespace MO176296.LocalLift

variable {R B T P K : Type} [CommRing R] [CommRing B] [CommRing T]
    [CommRing P] [Field K] {ρ : R →+* B} {φ : B →+* P} {n : ℕ}
    {w : Flag ρ n} {k : Block φ} {j : P →+* K}
    {h : R →+* T} {π : T →+* K} {p : Parameters ρ k}
    {x y : T} {E : R} {i : Fin 3}

variable [IsDomain P] [CharP P 5]

/-- The charts agree on reduction and produce an equivariant flag on their intersection. -/
theorem obstruction (b : Bridge w p j h π) (r : RootAt p j h π 0 x y)
    (un : Universal p h x y) : False := by
  obtain ⟨H,hX,hU,hZ⟩ := liftMoves b r un
  choose s t rt using choose_roots b r
  obtain ⟨a,ag,ch⟩ := make_atlas b s t rt
  let S := ⨅ i, a.chart i
  obtain ⟨ψ,f,comm,gen⟩ := glueAtlas a k.reg
  obtain ⟨G,gX,gU,gZ⟩ := restrictMoves H S
    (preserves b rt ch hX) (preserves b rt ch hU) (preserves b rt ch hZ)
  have fixed (z : S) (q : R) (eq : z.val = h q) : G.Fixed z := by
    refine ⟨Subtype.ext ?_,Subtype.ext ?_,Subtype.ext ?_⟩
    · rw [gX,eq,hX.base]
    · rw [gU,eq,hU.base]
    · rw [gZ,eq,hZ.base]
  have equiv {F : T →+* T} {g : P →+* P} {L : S →+* S}
      (act : Action j h π g F) (e : ∀ z : S, (L z).val = F z.val) (z : S) :
      ψ (L z) = g (ψ z) := by
    apply b.inj
    rw [comm,e]
    exact act.reduces _ _ (comm z).symm
  refine noLinearLift f G k.g k.v k.lin
    (fun l hl => fixed _ _ ((gen l hl).trans (ag l)))
    (equiv hX gX) (equiv hU gU) (equiv hZ gZ) ?_
  intro u
  obtain ⟨v,hv⟩ := all_coeff k u
  obtain ⟨q,rfl⟩ := w.onto v
  have mem : h q ∈ S := by
    apply Subring.mem_iInf.mpr
    intro i
    rw [ch]
    exact local_base _ _ _ _ _
  let z : S := ⟨h q,mem⟩
  refine ⟨z,fixed z q rfl,?_⟩
  have he : ψ z = φ (ρ q) := b.inj ((comm z).trans (b.comm q))
  rw [he]
  exact hv

theorem noFlag (w : Flag ρ n) (k : Block φ) : False := by
  choose a ha using fun i => w.onto (k.a i)
  choose c hc using fun i => w.onto (k.b i)
  let p : Parameters ρ k :=
    ⟨a,c,ha,hc,pair_independent k,fun i => existsPair R (a i) (c i)⟩
  let j := algebraMap P (FractionRing P)
  obtain ⟨T,cT,h,π,x,y,b,r,un⟩ := ambient_exists w p j
    (IsFractionRing.injective P (FractionRing P))
  exact obstruction b r un

end MO176296.LocalLift

/-! ## The counterexample -/

namespace MO176296

/-- The Nagata construction has a fresh block on every nonempty principal open.
The flag forced by any cover is impossible on that block. -/
theorem notLiftable :
    ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : IsNoetherianRing A)
      (_ : CharP A 5) (_ : Countable A), ¬ Liftable A := by
  obtain ⟨A,cA,dA,nA,pA,qA,opens⟩ := nagata
  refine ⟨A,cA,dA,nA,pA,qA,?_⟩
  intro cover
  obtain ⟨s,hs,R,cR,ρ,n,⟨w⟩⟩ := spread cover
  obtain ⟨T,cT,dT,pT,U,φ,piece⟩ := opens s hs
  have dB : IsDomain (Localization.Away s) := IsLocalization.Away.isDomain _ hs
  have dP := isDomainPiece piece
  have pP := charPiece piece
  obtain ⟨k⟩ := blockOfPiece piece
  exact LocalLift.noFlag w k

/-- Glue to a characteristic-zero domain over a common residue field. -/
theorem negative : ¬ Goal := by
  obtain ⟨A,cA,dA,nA,pA,qA,h⟩ := notLiftable
  obtain ⟨I,hI⟩ := Ideal.exists_maximal A
  let := Ideal.Quotient.field I
  let f := Ideal.Quotient.mk I
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  have qK : Countable (A ⧸ I) := hf.countable
  have pK : CharP (A ⧸ I) 5 := CharP.of_ringHom_of_ne_zero f 5 (by decide)
  obtain ⟨V,cV,dV,nV,oV,g,hg⟩ := fieldLift (A ⧸ I)
  exact disproofOfNotLiftable f g hf hg h

end MO176296

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_176296.main) := by
  exact MO176296.negative
