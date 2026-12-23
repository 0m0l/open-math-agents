import OMAStatements.S_mo_187286
import Mathlib.Analysis.Polynomial.Basic
import Mathlib

/-!
## Constructing the lookup table from the polynomial coefficients

Here is a uniform finite preprocessing procedure for the fixed f,g. A table
stores failure forever, or one witness of minimum height H. We give the
procedure because existence of a separate finite-state device for every pair
would not by itself show how to generate it.

If g = 0, test whether f splits over the integers and return 0 if it does.
Integer-root testing can use a Cauchy root bound and repeated exact division
by X-r. In what follows write d = deg f and e = deg g. Every possible h has
degree at most d-e, since otherwise the top term of gh cannot cancel against f.

Divide f by g in Q[X] and clear denominators, obtaining D f = Q g + T
with D a positive integer and either T = 0 or deg T < e. When T is nonzero,
every root x of f+gh satisfies g(x) | T(x). Let S(P) be the sum of absolute
values of all coefficients of P except its leading coefficient, and let
U(P) include the leading coefficient as well. Put R = max(1,S(g)+U(T),S(T)).
For |x| > R, the leading term bound gives
|g(x)| >= (|lc(g)| |x| - S(g)) |x|^(e-1) > U(T) |x|^(e-1) >= |T(x)|.
Similarly T(x) is nonzero (immediate for constant T). Thus all roots lie
in [-R,R]. Enumerate d-element multisets of offsets in this interval and
form their monic root products P. For a solution f+gh = A P, the equation
A rem(P,g) = rem(f,g) in Q[X] requires rem(P,g) to be nonzero. Any nonzero
coefficient determines A. Check that A is a nonzero integer, the remainder
identity holds and (AP-f)/g has integral coefficients. Keep the candidate
of minimum height, or return failure when there are no candidates.

When T = 0, let c = lc(g) and P = g/c. Any solution forces P to be a monic
product of linear factors with integral roots: g divides the nonzero split
polynomial in Q[X], so its monic irreducible factors are among those of the
latter. Test this condition, rejecting otherwise. The monic integer P divides
f in Q[X] and hence in Z[X] by monic long division. Write f = P f1. It
remains to make f1+c h split with degree d-e. Put m=|c|. Enumerate multisets
of d-e residues modulo m. For each, multiply the corresponding linear factors
and scale by the least positive lift of lc(f1) modulo m (use m for residue 0).
Check congruence with f1 coefficientwise. Passing gives a witness h by exact
division by c. Conversely every witness appears modulo m in this search,
by reducing its roots and its leading coefficient. A successful lift bounds
the height of the optimum. Search the finite coefficient box up to that bound
and degree at most d-e for a witness of smallest height.

The three algebraic lemmas below establish finiteness of the possible roots,
uniqueness of the scalar, and preservation of splitting and degree during
the modular lift. The whole preprocessing program and its time complexity
are not asserted by OMA.solution. The theorem checks the online device:
its states record min(H, magnitude of the prefix), it reads exactly one
magnitude bit per transition, and it returns a valid answer for every input.
-/

open Polynomial Set

namespace OMA187286Root

/-- All integral roots for the entire affine family lie in a single finite set
when pseudo-division gives a nonzero remainder of smaller degree. -/
theorem finite_possible_roots (f g q r : ℤ[X]) (A : ℤ)
    (hid : C A*f=q*g+r) (hr : r ≠ 0) (hd : r.degree < g.degree) :
    {x : ℤ | ∃ h : ℤ[X], (f+g*h).IsRoot x}.Finite := by
  refine ((finite_setOfPred_isRoot hr).union (finite_abs_eval_le_of_degree_lt hd)).subset ?_
  rintro x ⟨h,hx⟩
  have he := congrArg (eval x) hid
  simp only [eval_add,eval_mul,eval_C] at he
  change eval x (f+g*h) = 0 at hx
  simp only [eval_add,eval_mul] at hx
  have div : g.eval x ∣ r.eval x := by
    refine ⟨-(A*h.eval x+q.eval x),?_⟩
    linear_combination A*hx-he
  by_cases hz : r.eval x = 0
  · exact Or.inl hz
  · right
    change |g.eval x| ≤ |r.eval x|
    by_contra hle
    exact hz (Int.eq_zero_of_abs_lt_dvd ((abs_dvd _ _).mpr div) (lt_of_not_ge hle))

end OMA187286Root

namespace SplittingQueries

open Polynomial

/-- If the remainder of f modulo g over a field does not vanish, a proposed
monic factor product admits at most one leading coefficient. The argument
does not require monicity of P. -/
theorem uniqueScalar {K : Type*} [Field K] {f g P : K[X]} {a b : K}
    (h : ¬ g ∣ f) (ha : g ∣ C a * P - f) (hb : g ∣ C b * P - f) : a = b := by
  by_contra hn
  have hd : g ∣ C (a-b) * P := by
    convert dvd_sub ha hb using 1 <;> rw [map_sub] <;> ring
  have hp : g ∣ P := by
    calc
      g ∣ C (a-b)⁻¹ * (C (a-b) * P) := dvd_mul_of_dvd_right hd _
      _ = P := by rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hn), map_one, one_mul]
  apply h
  have hca : g ∣ C a * P := dvd_mul_of_dvd_right hp _
  convert dvd_sub hca ha using 1 <;> ring

theorem uniqueIntegerLeading {f g P : ℤ[X]} {a b : ℤ}
    (h : ¬ g.map (Int.castRingHom ℚ) ∣ f.map (Int.castRingHom ℚ))
    (ha : g ∣ C a * P - f) (hb : g ∣ C b * P - f) : a = b := by
  let φ := Int.castRingHom ℚ
  have lift (t : ℤ) (ht : g ∣ C t * P - f) :
      g.map φ ∣ C (t : ℚ) * P.map φ - f.map φ := by
    obtain ⟨q, hq⟩ := ht
    refine ⟨q.map φ, ?_⟩
    simpa [φ] using congrArg (fun r : ℤ[X] => r.map φ) hq
  exact_mod_cast uniqueScalar h (lift a ha) (lift b hb)

end SplittingQueries

namespace OMA187286Lift
open Polynomial

noncomputable def factored (l : Multiset ℤ) : ℤ[X] := (l.map (X - C ·)).prod

private theorem factored_degree (l : Multiset ℤ) : (factored l).natDegree = l.card := by
  induction l using Multiset.induction_on with
  | empty => simp [factored]
  | cons a t ih =>
    have ht : (factored t).Monic := by
      apply monic_multiset_prod_of_monic
      intro b _
      exact monic_X_sub_C b
    change (factored (a ::ₘ t)).natDegree = _
    rw [show factored (a ::ₘ t) = (X-C a)*factored t by simp [factored],
      natDegree_mul (monic_X_sub_C a).ne_zero ht.ne_zero, ih]
    rw [natDegree_X_sub_C]; simp [Nat.add_comm]

private theorem factored_cast (m : ℕ) (l : Multiset ℤ) :
    (factored (l.map (fun x : ℤ => x % (m:ℤ)))).map (Int.castRingHom (ZMod m)) =
    (factored l).map (Int.castRingHom (ZMod m)) := by
  induction l using Multiset.induction_on with
  | empty => simp [factored]
  | cons a t ih =>
    have key : C (((a % (m:ℤ) : ℤ) : ZMod m)) = (C (a : ZMod m) : (ZMod m)[X]) :=
      congrArg C (ZMod.intCast_mod a m)
    rw [Multiset.map_cons]
    rw [show ∀ (b : ℤ) (s : Multiset ℤ), factored (b ::ₘ s) = (X-C b)*factored s by
      intro b s; simp [factored]]
    rw [show factored (a ::ₘ t) = (X-C a)*factored t by simp [factored]]
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_sub,
      Polynomial.map_C, Polynomial.map_C, ih]
    rw [show (Int.castRingHom (ZMod m)) (a % (m:ℤ)) = (Int.castRingHom (ZMod m)) a from ZMod.intCast_mod a m]

theorem finite_lift (m : ℕ) (hm : 0 < m) (p : ℤ[X]) (hs : p.Splits) :
    ∃ (z : ℤ) (l : Multiset ℤ), 0 < z ∧ z ≤ (m : ℤ) ∧
      (∀ a ∈ l, 0 ≤ a ∧ a < (m : ℤ)) ∧ l.card = p.natDegree ∧
      (C z * factored l).natDegree = p.natDegree ∧ (C z * factored l).Splits ∧
      (C z * factored l).map (Int.castRingHom (ZMod m)) = p.map (Int.castRingHom (ZMod m)) := by
  let t := p.leadingCoeff % (m : ℤ)
  let z := if t = 0 then (m : ℤ) else t
  let l := p.roots.map (fun a : ℤ => a % (m : ℤ))
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have ht₀ : 0 ≤ t := Int.emod_nonneg _ (by omega)
  have ht₁ : t < (m : ℤ) := Int.emod_lt_of_pos _ hm'
  have hz : 0 < z ∧ z ≤ (m : ℤ) := by dsimp [z]; split <;> omega
  have hcard : l.card = p.natDegree := by simp [l, hs.natDegree_eq_card_roots]
  refine ⟨z,l,hz.1,hz.2,?_,hcard,?_,?_,?_⟩
  · intro a ha
    obtain ⟨b,_,rfl⟩ := Multiset.mem_map.mp ha
    exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hm'⟩
  · rw [natDegree_C_mul (by omega : z ≠ 0), factored_degree, hcard]
  · apply Splits.C_mul
    apply Splits.multisetProd
    intro a ha
    obtain ⟨b,_,rfl⟩ := Multiset.mem_map.mp ha
    exact Splits.X_sub_C b
  · have hcast : (z : ZMod m) = (p.leadingCoeff : ZMod m) := by
      rw [← ZMod.intCast_mod p.leadingCoeff m]
      change (z : ZMod m) = (t : ZMod m)
      dsimp [z]; split <;> simp_all
    conv_rhs => rw [hs.eq_prod_roots]
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C]
    change C (z : ZMod m) * _ = C (p.leadingCoeff : ZMod m) * _
    rw [hcast, factored_cast]
    rfl

end OMA187286Lift

open OMA.S_mo_187286 Polynomial

namespace SplittingQueries

private abbrev machine (cap : ℕ) (answer : Option ℤ[X]) : Transducer where
  states := cap+1
  start := ⟨0, by omega⟩
  step s bit := ⟨min cap (2*s.val + bit.toNat), Nat.lt_succ_of_le (min_le_left _ _)⟩
  output s := if s.val = cap then answer else none

private lemma min_step (b cap n : ℕ) : min cap (2 * min cap n + b) = min cap (2*n+b) := by
  by_cases hn : n ≤ cap
  · rw [min_eq_right hn]
  · have hc : cap ≤ n := by omega
    rw [min_eq_left hc, min_eq_left (by omega), min_eq_left (by omega)]

private lemma machine_reads (c : ℕ) (a : Option ℤ[X]) (bits : List Bool) :
    ∀ n : ℕ,
    (machine c a).runFrom ⟨min c n,Nat.lt_succ_of_le (min_le_left _ _)⟩ bits =
      (if c ≤ magnitude n bits then a else none, bits.length) := by
  induction bits with
  | nil =>
    intro n
    by_cases hn : c ≤ n <;> simp [Transducer.runFrom,machine,magnitude,min_eq_left_iff,hn]
  | cons b tail ih =>
    intro n
    change (((machine c a).runFrom ⟨min c (2 * min c n + b.toNat),_⟩ tail).1,
      ((machine c a).runFrom ⟨min c (2 * min c n + b.toNat),_⟩ tail).2+1) = _
    have h := ih (2*n+b.toNat)
    have he : (⟨min c (2 * min c n + b.toNat), Nat.lt_succ_of_le (min_le_left _ _)⟩ : Fin (c+1)) =
        ⟨min c (2*n+b.toNat),Nat.lt_succ_of_le (min_le_left _ _)⟩ := Fin.ext (min_step _ _ _)
    rw [he,h]
    rfl

private lemma query_reads (c : ℕ) (a : Option ℤ[X]) (bits : List Bool) :
    (machine c a).runFrom (machine c a).start bits =
      (if c ≤ magnitude 0 bits then a else none, bits.length) := by
  simpa [machine] using machine_reads c a bits 0

private lemma witness_mono {f g h : ℤ[X]} {i j : ℕ} (hij : i ≤ j)
    (w : BoundedWitness f g i h) : BoundedWitness f g j h :=
  ⟨fun n => (w.1 n).trans hij,w.2⟩

end SplittingQueries

open SplittingQueries in
theorem OMA.solution : type_of% @OMA.S_mo_187286.main := by
  classical
  intro f g _
  let good (t : ℕ) := ∃ h, BoundedWitness f g t h
  by_cases hex : ∃ t, good t
  · let c := Nat.find hex
    obtain ⟨h,hh⟩ := Nat.find_spec hex
    refine ⟨machine c (some h), fun bits => ?_⟩
    rw [query_reads]
    by_cases hc : c ≤ magnitude 0 bits
    · simp [hc]
      exact ⟨witness_mono hc hh,h,witness_mono hc hh⟩
    · have hnot : ¬good (magnitude 0 bits) := fun hw => hc (Nat.find_min' hex hw)
      simp [hc,hnot,good] at *
  · refine ⟨machine 0 none, fun bits => ?_⟩
    rw [query_reads]
    simp
    exact fun h hh => hex ⟨_,h,hh⟩
