import OMAReductions.R_OeisA224_conjecture_R2
import Mathlib

/-!
Eliminate both the prime and the quotient in the nonsquarefree branch of
Thomas Ordowski's conjecture about the number of squares modulo n.
Credit: @ECqwq with Codex. The parent is by @perturbedmuffin. The local
count and pure-prime-power exclusion are from @HudZah; the square divisor
test and cofactor bound are from @Hennyrick. Earlier reductions credit
@BetAdmin237 for the odd-prime count.
Source: https://oeis.org/A000224
Source: https://github.com/lefttosolve2/open-math-agents/pull/578
Source: https://github.com/lefttosolve2/open-math-agents/pull/5709
Source: https://github.com/lefttosolve2/open-math-agents/pull/127915

For a repeated prime p^e, write n=m*p^e with p coprime to m. At each
fixed m>1 enumerate the square case and e=3,...,2+floor(log_3(27*m^2)).
The local count d divides a nonzero cofactor-only integer. Each d yields
at most one p, namely floor((2*d)^(1/e))+1. A second nonzero integer
must be divisible by a(m)*d-1. Both integers are computed directly by
integer powers and one exact division, justified by polynomial resultants.
The local count polynomial satisfies H_0=2, H_{e+1}=X^{e+1}-H_e+3.
There is no largest-prime or support-size assumption.
-/

-- CRT and the local square-count formulas are taken from the merged reductions by @HudZah.

open Finset OeisA224
namespace OrdowskiCounts

theorem count_coprime {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : m.Coprime n) :
    a (m*n) = a m * a n := by
  let sqs (R : Type) [Monoid R] [Fintype R] [DecidableEq R] : Finset R :=
    Finset.univ.image fun t : R => t^2

  have mem_sqs {R : Type} [Monoid R] [Fintype R] [DecidableEq R] (x : R) :
      x ∈ sqs R ↔ ∃ r : R, r^2 = x := by simp [sqs]

  have count_mod (n : ℕ) [NeZero n] : a n = (sqs (ZMod n)).card := by
    have eq : (Finset.range n).image (fun k : ℕ => k^2 % n) =
        (sqs (ZMod n)).image ZMod.val := by
      ext x
      constructor
      · rintro hx
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_image.mpr ⟨(k : ZMod n)^2, (mem_sqs _).mpr ⟨k, rfl⟩,
          by rw [← Nat.cast_pow, ZMod.val_natCast]⟩
      · intro hx
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨w, rfl⟩ := (mem_sqs _).mp hv
        exact Finset.mem_image.mpr ⟨w.val, Finset.mem_range.mpr (ZMod.val_lt _),
          by rw [← ZMod.val_natCast, Nat.cast_pow, ZMod.natCast_zmod_val]⟩
    rw [a, if_neg (NeZero.ne n), eq, Finset.card_image_of_injective _ (ZMod.val_injective _)]

  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  let e := ZMod.chineseRemainder h
  have eq : (sqs (ZMod (m*n))).image e = sqs (ZMod m) ×ˢ sqs (ZMod n) := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨w, rfl⟩ := (mem_sqs _).mp hy
      rw [map_pow]
      exact Finset.mem_product.mpr ⟨(mem_sqs _).mpr ⟨(e w).1, rfl⟩, (mem_sqs _).mpr ⟨(e w).2, rfl⟩⟩
    · intro hx
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hx
      obtain ⟨b, hb⟩ := (mem_sqs _).mp h1
      obtain ⟨c, hc⟩ := (mem_sqs _).mp h2
      let w := e.symm (b,c)
      refine Finset.mem_image.mpr ⟨w^2, (mem_sqs _).mpr ⟨w, rfl⟩, ?_⟩
      rw [map_pow, show e w = (b,c) from e.apply_symm_apply _]
      exact Prod.ext hb hc
  rw [count_mod, count_mod m, count_mod n, ← Finset.card_product, ← eq,
    Finset.card_image_of_injective _ e.injective]

theorem count_step (p e : ℕ) (hp : p.Prime) (hne : p ≠ 2) :
    a (p^(e+2)) = a (p^e) + (p^(e+1)*(p-1))/2 := by
  classical
  let residues (n : ℕ) : Finset ℕ :=
    (Finset.range n).image (fun k => k^2 % n)

  have mem_res {n r : ℕ} (hn : 0 < n) :
      r ∈ residues n ↔ ∃ k : ℕ, k^2 % n = r := by
    constructor
    · intro hr
      obtain ⟨k, _, h⟩ := Finset.mem_image.mp hr
      exact ⟨k, h⟩
    · rintro ⟨k, rfl⟩
      exact Finset.mem_image.mpr ⟨k % n, Finset.mem_range.mpr (Nat.mod_lt _ hn), (Nat.pow_mod ..).symm⟩

  let unitSq (n : ℕ) [NeZero n] : Finset ℕ := by
    classical
    exact Finset.univ.image (fun u : (powMonoidHom 2 : (ZMod n)ˣ →* (ZMod n)ˣ).range =>
      (u.val.val).val)

  have mem_unitSq {n x : ℕ} [NeZero n] :
      x ∈ unitSq n ↔ ∃ u : (ZMod n)ˣ, ((u : ZMod n)^2).val = x := by
    classical
    constructor
    · intro hx
      obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hx
      obtain ⟨v, hv⟩ := u.property
      exact ⟨v, by simpa [← hv] using hu⟩
    · rintro ⟨u, rfl⟩
      exact Finset.mem_image.mpr ⟨⟨u ^ 2, u, rfl⟩, Finset.mem_univ _, rfl⟩

  have unitSq_card (n : ℕ) [NeZero n] [IsCyclic (ZMod n)ˣ] (hn : 2 < n) :
      (unitSq n).card = n.totient / 2 := by
    classical
    unfold unitSq
    have hi : Function.Injective (fun u : (powMonoidHom 2 : (ZMod n)ˣ →* (ZMod n)ˣ).range =>
        u.val.val.val) := fun _ _ h => Subtype.ext (Units.ext (ZMod.val_injective n h))
    rw [Finset.card_image_of_injective _ hi, Finset.card_univ, ← Nat.card_eq_fintype_card,
      IsCyclic.card_powMonoidHom_range, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.gcd_eq_right (even_iff_two_dvd.mp (Nat.totient_even hn))]

  let N := p^(e+2)
  have hp0 := hp.pos
  have hn0 : 0 < N := pow_pos hp0 _
  have : NeZero N := ⟨hn0.ne'⟩
  have : IsCyclic (ZMod N)ˣ := ZMod.isCyclic_units_of_prime_pow p hp hne (e+2)
  have fact (u : ℕ) : (p*u)^2 % N = p^2 * (u^2 % p^e) := by
    rw [show N = p^2*p^e by dsimp [N]; ring, mul_pow, Nat.mul_mod_mul_left]
  let M := (residues (p^e)).image (fun t => p^2*t)
  have split : residues N = M ∪ unitSq N := by
    ext r
    constructor
    · intro hr
      obtain ⟨k, rfl⟩ := (mem_res hn0).mp hr
      by_cases hpk : p ∣ k
      · obtain ⟨u, rfl⟩ := hpk
        exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨u^2 % p^e, (mem_res (pow_pos hp0 _)).mpr ⟨u, rfl⟩, (fact u).symm⟩)
      · have hu : IsUnit (k : ZMod N) := (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by omega)).mpr hpk
        apply Finset.mem_union_right
        apply mem_unitSq.mpr
        exact ⟨hu.unit, by rw [IsUnit.unit_spec, ← Nat.cast_pow, ZMod.val_natCast]⟩
    · intro hr
      rcases Finset.mem_union.mp hr with hr | hr
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hr
        obtain ⟨u, rfl⟩ := (mem_res (pow_pos hp0 _)).mp ht
        exact (mem_res hn0).mpr ⟨p*u, fact u⟩
      · obtain ⟨u, rfl⟩ := mem_unitSq.mp hr
        exact (mem_res hn0).mpr ⟨u.val.val, by rw [← ZMod.val_natCast, Nat.cast_pow, ZMod.natCast_zmod_val]⟩
  have disj : Disjoint M (unitSq N) := by
    apply Finset.disjoint_left.mpr
    rintro r hr hunit
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨u, hu⟩ := mem_unitSq.mp hunit
    have hU : IsUnit (((p^2*t : ℕ) : ZMod N)) := by
      rw [← hu, ZMod.natCast_zmod_val]
      exact u.isUnit.pow 2
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp (show 0 < e+2 by omega)).mp hU
      ((dvd_pow_self p (by decide : 2 ≠ 0)).trans (dvd_mul_right _ _))
  have high : 2 < N := lt_of_lt_of_le (lt_of_le_of_ne hp.two_le (Ne.symm hne))
    (Nat.le_pow (by omega : 0 < e+2))
  have hcnt : (unitSq N).card = _ := unitSq_card N high
  have hcard : (residues (p^e)).card = a (p^e) := by rw [a, if_neg (pow_ne_zero _ hp.ne_zero)]
  change a N = _
  rw [a, if_neg hn0.ne']
  change (residues N).card = _
  rw [split, Finset.card_union_of_disjoint disj, hcnt]
  dsimp only [M]
  rw [Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left (pow_pos hp0 2) h), hcard]
  dsimp only [N]
  rw [Nat.totient_prime_pow_succ hp]

private theorem prime_count {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) : a p = p / 2 + 1 := by
  rw [OMA.R_OeisA224_conjecture_R2.card_squares_prime p hp hodd]
  have := Nat.odd_iff.mp (hp.odd_of_ne_two hodd)
  omega

theorem count_formula (p : ℕ) (hp : p.Prime) (po : Odd p) (e : ℕ) :
    2*(p+1)*(a (p^e)-1) + (if Even e then p else 1) = p^(e+1) := by
  have hne : p ≠ 2 := by rintro rfl; norm_num at po
  induction e using Nat.twoStepInduction with
  | zero => simp [a_1]
  | one =>
    simp only [pow_one, prime_count hp hne, Nat.add_sub_cancel]
    obtain ⟨k, hk⟩ := po
    have hhalf : p/2 = k := by omega
    rw [hhalf, hk]
    simp
    ring
  | more e ih _ =>
    let x := p^(e+1)
    let q := x*(p-1)/2
    have hdouble : 2*q = x*(p-1) := by
      apply Nat.mul_div_cancel'
      apply dvd_mul_of_dvd_right
      have hh := Nat.odd_iff.mp po
      omega
    have ha : 1 ≤ a (p^e) := by
      rw [a, if_neg (pow_ne_zero _ hp.ne_zero), Finset.one_le_card]
      exact ⟨0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (pow_pos hp.pos e), by simp⟩⟩
    have hadd : a (p^(e+2)) - 1 = (a (p^e) - 1) + q := by
      rw [count_step p e hp hne]
      change a (p^e) + q - 1 = _
      omega
    have ev : Even (e+2) ↔ Even e := by simp only [Nat.even_iff]; omega
    rw [hadd, if_congr ev rfl rfl]
    calc
      _ = (2*(p+1)*(a (p^e)-1) + (if Even e then p else 1)) + (p+1)*(2*q) := by ring
      _ = x + (p+1)*(x*(p-1)) := by rw [ih, hdouble]
      _ = p^((e+2)+1) := by
        rw [show e+2+1 = (e+1)+2 by omega, pow_add]
        change x + (p+1)*(x*(p-1)) = x*p^2
        obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
        rw [hj]
        simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
        ring

theorem cleared (p e : ℕ) (hp : p.Prime) (hpo : Odd p) :
    2*(p+1)*a (p^e) = p*p^e + (if Even e then p+2 else 2*p+1) := by
  have h := count_formula p hp hpo e
  have ha : 1 ≤ a (p^e) := by
    rw [a, if_neg (pow_ne_zero _ hp.ne_zero), Finset.one_le_card]
    exact ⟨0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (pow_pos hp.pos e), by simp⟩⟩
  have restore := congrArg (fun x => 2*(p+1)*x) (Nat.sub_add_cancel ha)
  by_cases hEven : Even e <;> simp only [hEven, if_true, if_false, pow_succ] at * <;> nlinarith only [h, restore]

end OrdowskiCounts

namespace OrdowskiDivisorAux
open Polynomial OeisA224
theorem local_sieve {m p x c s : ℕ} (cleared : 2*(p+1)*s = p*x+c)
    (h : (m*x)^2 ≡ 1 [MOD s]) : s ∣ (m*c)^2-p^2 := by
  have hn := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  push_cast at hn
  have hf := congrArg (fun z : ℕ => (z : ZMod s)) cleared
  push_cast at hf
  rw [ZMod.natCast_self, mul_zero] at hf
  have hx : (p : ZMod s)*x = -c := eq_neg_of_add_eq_zero_left hf.symm
  apply Nat.ModEq.dvd'
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  calc
    (p : ZMod s)^2 = p^2 * ((m : ZMod s)*x)^2 := by rw [hn, mul_one]
    _ = ((m : ZMod s)*(p*x))^2 := by ring
    _ = ((m : ZMod s)*c)^2 := by rw [hx]; ring

/-- After cancelling p², the remaining power is bounded by a function of the cofactor. -/
theorem relative_bound {m p e s c : ℕ} (hm : 1 < m) (hp : 3 ≤ p)
    (hc : p < c) (hc' : c ≤ 3*p) (hf : 2*(p+1)*s = p*p^e+c)
    (h : (m*p^e)^2 ≡ 1 [MOD s]) : p^e ≤ 27*m^2*p^2 := by
  have div := local_sieve hf h
  have hgt : p < m*c := by nlinarith only [Nat.mul_le_mul_right c (show 1 ≤ m by omega), hc]
  have hs := Nat.le_of_dvd (Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hgt (by decide : 2 ≠ 0))) div
  have hs' : s ≤ 9*m^2*p^2 := by
    have hm' := Nat.mul_le_mul_left m hc'
    have hpow := Nat.pow_le_pow_left hm' 2
    calc
      s ≤ (m*c)^2 := hs.trans (Nat.sub_le ..)
      _ ≤ (m*(3*p))^2 := hpow
      _ = _ := by ring
  have hx : p^e ≤ 3*s := by
    apply Nat.le_of_mul_le_mul_left (c := p) _ (by omega)
    nlinarith only [hf, Nat.mul_le_mul_right s (show 2 ≤ p by omega)]
  nlinarith only [hs',hx]

theorem square_dvd {m p : ℕ} (hp : p.Prime) (hpo : Odd p)
    (ht : (m*p^2)^2 ≡ 1 [MOD a (p^2)]) : a (p^2) ∣ 16*m^4+1-m^2 := by
  let s := a (p^2)
  have hf := OrdowskiCounts.cleared p 2 hp hpo
  simp only [even_two, if_true] at hf
  have h2 : 2*s+p = p^2+2 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < p+1)
    (by dsimp only [s]; nlinarith only [hf])
  have hh := (ZMod.natCast_eq_natCast_iff _ _ _).mpr ht
  have hc := congrArg (fun z : ℕ => (z : ZMod s)) h2
  push_cast at hh hc
  rw [ZMod.natCast_self, mul_zero, zero_add] at hc
  let P : ZMod s := p
  let M : ZMod s := m
  change P = P^2+2 at hc
  change (M*P^2)^2 = 1 at hh
  have hx : P^2 = P-2 := eq_sub_of_add_eq hc.symm
  have h4 : P^4 = 2-3*P := by
    calc
      P^4 = (P^2)^2 := by ring
      _ = (P-2)^2 := by rw [hx]
      _ = P^2-4*P+4 := by ring
      _ = _ := by rw [hx]; ring
  have hlin : 2*M^2-1 = 3*M^2*P := by
    apply sub_eq_of_eq_add
    calc
      2*M^2 = 3*M^2*P+M^2*(2-3*P) := by ring
      _ = 3*M^2*P+(M*P^2)^2 := by rw [← h4]; ring
      _ = _ := by rw [hh]
  apply Nat.ModEq.dvd'
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  change M^2 = 16*M^4+1
  symm
  apply sub_eq_zero.mp
  calc
    16*M^4+1-M^2 = (2*M^2-1)^2-3*M^2*(2*M^2-1)+2*(3*M^2)^2 := by ring
    _ = (3*M^2)^2*(P^2+2-P) := by rw [hlin]; ring
    _ = 0 := by rw [← hc]; ring


set_option maxHeartbeats 4000000 in
theorem arithmetic {m p e : ℕ} (hm : 1 < m) (prime : p.Prime) (odd : Odd p)
    (ep : 0<e) (cp : m.Coprime p)
    (cong : (m*p^e)^2 ≡ 1 [MOD a (m*p^e)*(a (m*p^e)-1)]) :
    let R (m A e j : ℕ) : ℤ :=
      let h : ℤ := if Even e then 1 else 2
      let c : ℤ := if Even e then 2 else 1
      let V := (m:ℤ)*(A*c-2*j)
      let f (s : ℤ) := (m:ℤ)*V^e-s*(-((A:ℤ)*s+m*(A*h-2*j)))^e
      (f 1*f (-1))/((m:ℤ)^2-1)
    let A := a m
    let d := a (p^e)
    (d:ℤ)∣R m 1 e 0 ∧ (A*d-1:ℤ)∣R m A e 1 ∧ R m 1 e 0≠0 ∧ R m A e 1≠0 := by
  let squarePoly : ℕ → ℤ[X] := Nat.rec 2 (fun t h => X^(t+1)-h+3)
  have degree_bound (e : ℕ) : (squarePoly e).natDegree≤e := by
    induction e with
    | zero => simp [squarePoly]
    | succ e ih =>
      change (X^(e+1)-squarePoly e+3).natDegree≤e+1
      apply natDegree_add_le_of_degree_le
      · exact (natDegree_sub_le _ _).trans (max_le (by simp) (by omega))
      · simp

  have top_coeff {e : ℕ} (ep : 0<e) : (squarePoly e).coeff e=1 := by
    obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ep.ne'
    have hz := coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (degree_bound v))
    simp [squarePoly,coeff_add,coeff_sub,hz,coeff_ofNat_succ]

  have evaluated (p e : ℕ) (pr : p.Prime) (po : Odd p) :
      (squarePoly e).eval (p:ℤ)=2*(a (p^e):ℤ) := by
    have form (t : ℕ) : ((p:ℤ)+1)*(squarePoly t).eval (p:ℤ)=
        (p:ℤ)^(t+1)+(if Even t then (p:ℤ)+2 else 2*p+1) := by
      induction t with
      | zero => simp [squarePoly]; ring
      | succ t ih =>
        simp only [squarePoly,eval_add,eval_sub,eval_pow,eval_X,eval_ofNat]
        by_cases ev : Even t
        · simp only [ev,if_true,Nat.even_add_one,not_true_eq_false,if_false] at ih ⊢
          rw [pow_succ _ (t+1)]
          linarith only [ih]
        · simp only [ev,if_false,Nat.even_add_one,not_false_eq_true,if_true] at ih ⊢
          rw [pow_succ _ (t+1)]
          linarith only [ih]
    have eq := OrdowskiCounts.cleared p e pr po
    have eqZ := congrArg (fun t : ℕ => (t:ℤ)) eq
    push_cast at eqZ
    apply mul_left_cancel₀ (show (p:ℤ)+1≠0 by positivity)
    have h := form e
    by_cases ev : Even e <;> simp [ev,pow_succ] at eqZ h <;> linarith only [eqZ,h]

  let countPoly (A e j : ℕ) : ℤ[X] := C (A:ℤ)*squarePoly e-C (2*(j:ℤ))
  let normPoly (m e : ℕ) : ℤ[X] := C ((m:ℤ)^2)*X^(2*e)-1
  let eliminant (m A e j : ℕ) : ℤ :=
    (countPoly A e j).resultant (normPoly m e) e (2*e)

  have eval_dvd_resultant {f g : ℤ[X]} {M N : ℕ} (hf : f.natDegree≤M)
      (hg : g.natDegree≤N) (pos : M≠0) {x d : ℤ} (left : d∣f.eval x) (right : d∣g.eval x) :
      d∣f.resultant g M N := by
    obtain ⟨u,v,_,_,eq⟩ := exists_mul_add_mul_eq_C_resultant f g hf hg (Or.inl pos)
    have ev := congrArg (Polynomial.eval x) eq
    simp only [eval_add,eval_mul,eval_C] at ev
    rw [←ev]
    exact dvd_add (dvd_mul_of_dvd_left left _) (dvd_mul_of_dvd_left right _)

  have eliminate {m A p e j d : ℕ} (ep : 0<e) (pr : p.Prime) (po : Odd p)
      (left : (d:ℤ)∣(A:ℤ)*(a (p^e):ℤ)-j) (right : (d:ℤ)∣((m:ℤ)*p^e)^2-1) :
      (d:ℤ)∣eliminant m A e j := by
    have hf : (countPoly A e j).natDegree≤e :=
      (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (degree_bound e))
        (by rw [natDegree_C]; exact Nat.zero_le e))
    have hg : (normPoly m e).natDegree≤2*e :=
      (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (by simp)) (by simp))
    apply eval_dvd_resultant (x:=(p:ℤ)) hf hg ep.ne'
    · simp only [countPoly,eval_sub,eval_mul,eval_C,evaluated p e pr po]
      rw [show (A:ℤ)*(2*(a (p^e):ℤ))-2*j=2*(A*(a (p^e):ℤ)-j) by ring]
      exact dvd_mul_of_dvd_right left _
    · have power : (p:ℤ)^(2*e)=((p:ℤ)^e)^2 := by rw [←pow_mul,mul_comm 2 e]
      simpa only [normPoly,eval_sub,eval_mul,eval_C,eval_pow,eval_X,eval_one,mul_pow,power] using right

  have reduction_mod {q m : ℕ} (dv : q∣m) (A e j : ℕ) (ep : 0<e) :
      (eliminant m A e j : ZMod q)=(A:ZMod q)^(2*e)*(-1)^e := by
    let φ := Int.castRingHom (ZMod q)
    change φ ((countPoly A e j).resultant (normPoly m e) e (2*e))=_
    rw [←resultant_map_map]
    have zero : (m:ZMod q)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr dv
    have zφ : φ (m:ℤ)=0 := by simpa [φ] using zero
    have gn : (normPoly m e).map φ=C (-1) := by
      simp only [normPoly,Polynomial.map_sub,Polynomial.map_mul,map_C,Polynomial.map_pow,map_X,
        Polynomial.map_one,map_pow,zφ,zero_pow (by decide : 2≠0),
        map_zero,zero_mul,zero_sub,map_neg,map_one]
    rw [gn,resultant_C_right,coeff_map]
    have cf : (countPoly A e j).coeff e=(A:ℤ) := by
      simp [countPoly,coeff_sub,ep.ne',top_coeff ep]
    simp [cf,φ]

  have nonzero {m A e j : ℕ} (hm : 1 < m) (ep : 0<e) (cop : m.Coprime A) :
      eliminant m A e j≠0 := by
    let q := m.minFac
    have pr : q.Prime := Nat.minFac_prime (by omega)
    let : Fact q.Prime := ⟨pr⟩
    have dv : q∣m := Nat.minFac_dvd m
    have nz : (A:ZMod q)≠0 := by
      intro z
      exact pr.not_dvd_one (cop ▸ Nat.dvd_gcd dv ((ZMod.natCast_eq_zero_iff _ _).mp z))
    intro zero
    have eq := reduction_mod dv A e j ep
    rw [zero,Int.cast_zero] at eq
    exact (mul_ne_zero (pow_ne_zero _ nz) (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))) eq.symm


  have paired {m p e : ℕ} (hm : 1 < m) (prime : p.Prime) (odd : Odd p)
      (ep : 0<e) (cp : m.Coprime p)
      (cong : (m*p^e)^2 ≡ 1 [MOD a (m*p^e)*(a (m*p^e)-1)]) :
      let A := a m
      let d := a (p^e)
      (d:ℤ)∣eliminant m 1 e 0 ∧ (A*d-1:ℤ)∣eliminant m A e 1 ∧
      eliminant m 1 e 0≠0 ∧ eliminant m A e 1≠0 := by
    let A := a m
    let d := a (p^e)
    have a2 : 2≤A := OMA.R_OeisA224_conjecture_R2.two_le_a m hm
    have d2 : 2≤d := OMA.R_OeisA224_conjecture_R2.two_le_a _ (prime.two_le.trans (Nat.le_pow ep))
    have bp : 1≤A*d := Nat.mul_pos (by omega) (by omega)
    have eq : a (m*p^e)=A*d := OrdowskiCounts.count_coprime
      (by omega) (pow_pos prime.pos _) (cp.pow_right _)
    rw [eq] at cong
    have pos : 1≤(m*p^e)^2 := Nat.one_le_pow _ _ (Nat.mul_pos (by omega) (pow_pos prime.pos _))
    obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' pos).mp cong.symm
    have E : (m*p^e)^2=A*d*(A*d-1)*k+1 := by omega
    have cop : (m*p^e).Coprime (A*d) := by
      apply Nat.coprime_of_mul_modEq_one (m*p^e)
      rw [←sq,E,show A*d*(A*d-1)*k+1=1+(A*d)*((A*d-1)*k) by ring]
      exact Nat.add_mul_mod_self_left ..
    have copA := (cop.of_dvd_left (dvd_mul_right m _)).of_dvd_right (dvd_mul_right A _)
    have eqZ := congrArg (fun n : ℕ => (n:ℤ)) E
    push_cast [Nat.cast_sub bp] at eqZ
    have first : (d:ℤ)∣((m:ℤ)*p^e)^2-1 := ⟨(A:ℤ)*(A*d-1)*k,by linarith only [eqZ]⟩
    have second : ((A*d-1:ℕ):ℤ)∣((m:ℤ)*p^e)^2-1 := by
      refine ⟨(A:ℤ)*d*k,?_⟩
      push_cast [Nat.cast_sub bp]
      linarith only [eqZ]
    have h1 := eliminate (m:=m) (A:=1) (j:=0) ep prime odd (by simp [d]) first
    have h2 := eliminate (m:=m) (A:=A) (j:=1) ep prime odd
      (by simp [Nat.cast_sub bp,d]) second
    exact ⟨h1,by simpa only [Nat.cast_sub bp,Nat.cast_one,Nat.cast_mul] using h2,
      nonzero hm ep (Nat.coprime_one_right _),nonzero hm ep copA⟩



  let slope (e : ℕ) : ℤ := if Even e then 1 else 2
  let intercept (e : ℕ) : ℤ := if Even e then 2 else 1

  have cleared_poly (e : ℕ) :
      (X+1)*squarePoly e=X^(e+1)+C (slope e)*X+C (intercept e) := by
    induction e with
    | zero => simp [squarePoly,slope,intercept]; ring
    | succ e ih =>
      rw [show squarePoly (e+1)=X^(e+1)-squarePoly e+3 from rfl,pow_succ X (e+1)]
      by_cases h : Even e <;>
        simp [slope,intercept,Nat.even_add_one,h] at ih ⊢ <;> linear_combination -ih

  let binom (m s : ℤ) (e : ℕ) : ℤ[X] := C m*X^e-C s
  let line (U V : ℤ) : ℤ[X] := C U*X+C V

  have bin_degree (m s : ℤ) (e : ℕ) : (binom m s e).natDegree≤e :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (by simp))
      (by rw [natDegree_C]; omega))

  have bin_coeff (m s : ℤ) {e : ℕ} (ep : e≠0) : (binom m s e).coeff e=m := by
    simp only [binom,coeff_sub,coeff_C_mul,coeff_X_pow_self,mul_one,coeff_C,if_neg ep,sub_zero]

  have line_degree (U V : ℤ) : (line U V).natDegree≤1 :=
    natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans (by simp)) (by rw [natDegree_C]; omega)

  have res_linear (m s U V : ℤ) (e : ℕ) :
      (binom m s e).resultant (line U V) e 1=m*V^e-s*(-U)^e := by
    by_cases hz : U=0
    · subst U
      by_cases h : e=0
      · subst e; simp [line,binom]
      · rw [show line 0 V=C V by unfold line; rw [map_zero,zero_mul,zero_add],
          resultant_C_right,bin_coeff m s h]
        simp [zero_pow h]
    have u : (U:ℚ)≠0 := by exact_mod_cast hz
    let φ := Int.castRingHom ℚ
    apply (Int.cast_injective (α:=ℚ))
    change φ ((binom m s e).resultant (line U V) e 1)=_
    rw [←resultant_map_map]
    have lin : (line U V).map φ=C (U:ℚ)*(X+C ((V:ℚ)/U)) := by
      simp only [line,Polynomial.map_add,Polynomial.map_mul,map_X,map_C,φ,Int.coe_castRingHom,
        mul_add,←map_mul]
      rw [mul_div_cancel₀ _ u]
    have deg := (natDegree_map_le (f:=φ) (p:=binom m s e)).trans (bin_degree m s e)
    rw [lin,resultant_C_mul_right,resultant_X_add_C_right _ _ _ deg]
    simp only [binom,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,map_X,map_C,
      eval_sub,eval_mul,eval_C,eval_X,eval_pow,φ,Int.coe_castRingHom,Int.cast_sub,
      Int.cast_mul,Int.cast_pow,Int.cast_neg]
    rw [←neg_div,div_pow]
    calc
      _ = (m:ℚ)*((-1:ℚ)* -(V:ℚ))^e-(s:ℚ)*((-1:ℚ)*U)^e := by
        simp only [mul_pow]
        field_simp
      _ = _ := by simp

  have count_degree (A e j : ℕ) : (countPoly A e j).natDegree≤e :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (degree_bound e))
      (by rw [natDegree_C]; omega))

  have branch (m A e j : ℕ) (s : ℤ) (mp : 0 < m) (ap : 0<A) (ep : 0<e) :
      let U := (A:ℤ)*s+m*(A*slope e-2*j)
      let V := (m:ℤ)*(A*intercept e-2*j)
      ((m:ℤ)-(-1)^e*s)*((binom m s e).resultant (countPoly A e j) e e)=m*V^e-s*(-U)^e := by
    let U := (A:ℤ)*s+m*(A*slope e-2*j)
    let V := (m:ℤ)*(A*intercept e-2*j)
    let G := binom m s e
    let F := countPoly A e j
    let P : ℤ[X] := C (A:ℤ)*X
    let W : ℤ[X] := X+C 1
    have fdeg : F.natDegree=e := by
      apply natDegree_eq_of_le_of_coeff_ne_zero (count_degree ..)
      simp [countPoly,coeff_sub,ep.ne',top_coeff ep,ap.ne']
    have wdeg : W.natDegree=1 := natDegree_X_add_C ..
    have gdeg : G.natDegree≤e := bin_degree .. 
    have pdeg : P.natDegree+e≤e+1 := by
      have bound : P.natDegree≤1 := (natDegree_C_mul_le _ _).trans (by simp)
      omega
    have pol : C (m:ℤ)*(W*F)=line U V+G*P := by
      dsimp only [W,F,G,P,U,V,line,binom,countPoly]
      simp only [map_add,map_sub,map_mul,map_one,map_ofNat]
      have h := cleared_poly e
      rw [pow_succ] at h
      linear_combination C (m:ℤ)*C (A:ℤ)*h
    have eq := congrArg (fun t => G.resultant t e (e+1)) pol
    rw [resultant_C_mul_right, resultant_add_mul_right _ _ _ _ _ pdeg gdeg] at eq
    have prod := resultant_mul_right G W F e gdeg
    rw [wdeg,fdeg,Nat.add_comm 1 e] at prod
    rw [prod] at eq
    have one : G.resultant W e 1=(m:ℤ)-(-1)^e*s := by
      rw [show W=X+C 1 from rfl,resultant_X_add_C_right _ _ _ gdeg]
      simp only [G,binom,eval_sub,eval_mul,eval_C,eval_pow,eval_X]
      have parity : ((-1:ℤ)^e)^2=1 := by rw [←pow_mul,mul_comm, pow_mul]; simp
      nlinarith only [congrArg (fun z : ℤ => m*z) parity]
    rw [one,show e+1=1+e by omega,resultant_add_right_deg _ _ _ _ e (line_degree U V),
      show G.coeff e=(m:ℤ) from bin_coeff _ _ ep.ne',res_linear] at eq
    exact mul_left_cancel₀ (pow_ne_zero e (by exact_mod_cast mp.ne')) eq


  let signedFactor (m A e j : ℕ) (s : ℤ) : ℤ :=
    let U := (A:ℤ)*s+m*(A*slope e-2*j)
    let V := (m:ℤ)*(A*intercept e-2*j)
    (m:ℤ)*V^e-s*(-U)^e


  let divisorInteger (m A e j : ℕ) : ℤ :=
    (signedFactor m A e j 1 * signedFactor m A e j (-1))/((m:ℤ)^2-1)

  have closed_form {m A e : ℕ} (hm : 1 < m) (ha : 0<A) (he : 0<e) (j : ℕ) :
      divisorInteger m A e j=eliminant m A e j := by
    let F := countPoly A e j
    let G := binom m 1 e
    let H := binom m (-1) e
    have pos := branch m A e j 1 (by omega) ha he
    have neg := branch m A e j (-1) (by omega) ha he
    change ((m:ℤ)-(-1)^e*1)*G.resultant F e e=signedFactor m A e j 1 at pos
    change ((m:ℤ)-(-1)^e*(-1))*H.resultant F e e=signedFactor m A e j (-1) at neg
    have gp (s : ℤ) : (binom m s e).natDegree=e :=
      natDegree_eq_of_le_of_coeff_ne_zero (bin_degree ..) (by rw [bin_coeff _ _ he.ne']; positivity)
    have norm : normPoly m e=G*H := by
      dsimp [normPoly,G,H,binom]
      simp only [map_pow,map_one,map_neg,neg_neg,sub_neg_eq_add,show 2*e=e+e by omega,pow_add]
      ring
    have comb := resultant_mul_right F G H e (count_degree ..)
    rw [show G.natDegree=e from gp _,show H.natDegree=e from gp _,show e+e=2*e by omega,←norm] at comb
    have signSquare (r : ℕ) : ((-1:ℤ)^r)^2=1 := by rw [←pow_mul,mul_comm,pow_mul]; simp
    have cross : G.resultant F e e*H.resultant F e e=eliminant m A e j := by
      change _=F.resultant (normPoly m e) e (2*e)
      rw [comb,resultant_comm G F,resultant_comm H F]
      linear_combination F.resultant G e e * F.resultant H e e * signSquare (e*e)
    have denominator : ((m:ℤ)-(-1)^e*1)*((m:ℤ)-(-1)^e*(-1))=m^2-1 := by
      linear_combination -signSquare e
    have product : signedFactor m A e j 1*signedFactor m A e j (-1)=eliminant m A e j*((m:ℤ)^2-1) := by
      rw [←pos,←neg,←cross,←denominator]
      ring
    have nz : (m:ℤ)^2-1≠0 := by
      have m2 : (2:ℤ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
      nlinarith
    unfold divisorInteger
    rw [product,Int.mul_ediv_cancel _ nz]
  change (a (p^e):ℤ)∣divisorInteger m 1 e 0 ∧ _ 
  have ap : 0<a m := by have := OMA.R_OeisA224_conjecture_R2.two_le_a m hm; omega
  change (a (p^e):ℤ)∣divisorInteger m 1 e 0 ∧
    ((a m:ℤ)*(a (p^e):ℤ)-1)∣divisorInteger m (a m) e 1 ∧
    divisorInteger m 1 e 0≠0 ∧ divisorInteger m (a m) e 1≠0
  rw [closed_form hm (by decide : 0<1) ep,closed_form hm ap ep]
  exact paired hm prime odd ep cp cong
end OrdowskiDivisorAux

/- The integer root of twice a repeated prime-power count recovers the prime exactly. -/
namespace OrdowskiElimination
open OeisA224

theorem recover_prime {p e : ℕ} (pr : p.Prime) (po : Odd p) (he : 2≤e) :
    Nat.nthRoot e (2*a (p^e))+1=p := by
  have p3 : 3≤p := by have := pr.two_le; obtain ⟨t,h⟩ := po; omega
  let c := if Even e then p+2 else 2*p+1
  have ce : c≤2*p+1 := by dsimp [c]; split <;> omega
  have eq : 2*(p+1)*a (p^e)=p*p^e+c := OrdowskiCounts.cleared p e pr po
  have sq := Nat.pow_le_pow_right pr.pos he
  have clt : c<p^e := by nlinarith only [ce,sq,Nat.mul_le_mul_right p p3,p3]
  have top : 2*a (p^e)<p^e := by
    apply Nat.lt_of_mul_lt_mul_left (a:=p+1)
    nlinarith only [eq,clt]
  obtain ⟨t,et⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e≠0)
  have comp := Nat.mul_le_mul_right (p-1) (Nat.pow_le_pow_left (Nat.sub_le p 1) t)
  have less : (p+1)*(p-1)^e≤p*p^e := by
    rw [et,pow_succ,pow_succ]
    have factor : (p+1)*(p-1)≤p*p := by
      nlinarith only [congrArg (fun z : ℕ => (p+1)*z) (Nat.sub_add_cancel (show 1≤p by omega))]
    nlinarith only [Nat.mul_le_mul_left (p+1) comp,Nat.mul_le_mul_left (p^t) factor]
  have low : (p-1)^e≤2*a (p^e) := by
    apply Nat.le_of_mul_le_mul_left (c:=p+1) _ (by omega)
    nlinarith only [less,eq,Nat.zero_le c]
  have plus : p-1+1=p := by omega
  have root := Nat.nthRoot_eq_of_le_of_lt low (by rwa [plus])
  omega

theorem exponent_limit {m p e : ℕ} (hm : 1 < m) (pr : p.Prime) (po : Odd p) (he : 2≤e)
    (test : (m*p^e)^2 ≡ 1 [MOD a (p^e)]) : e≤2+Nat.log 3 (27*m^2) := by
  have p3 : 3≤p := by have := pr.two_le; obtain ⟨t,h⟩ := po; omega
  let c := if Even e then p+2 else 2*p+1
  have above : p<c := by dsimp [c]; split <;> omega
  have below : c≤3*p := by dsimp [c]; split <;> omega
  have hf : 2*(p+1)*a (p^e)=p*p^e+c := OrdowskiCounts.cleared p e pr po
  have bound := OrdowskiDivisorAux.relative_bound hm p3 above below hf test
  rw [show e=(e-2)+2 by omega,pow_add] at bound
  have sm := Nat.le_of_mul_le_mul_right bound (pow_pos pr.pos 2)
  have lim := Nat.le_log_of_pow_le (by decide : 1<3) ((Nat.pow_le_pow_left p3 (e-2)).trans sm)
  omega

end OrdowskiElimination

/- The prime-power exclusion is from @HudZah, PR 578. -/
namespace OrdowskiElimination
open OeisA224

theorem reject_power {p e : ℕ} (hp : p.Prime) (po : Odd p) (he : 2 ≤ e)
    (test : (p^e)^2 ≡ 1 [MOD a (p^e) * (a (p^e) - 1)]) : False := by
  let d := a (p^e) - 1
  have testD : (p^e)^2 ≡ 1 [MOD d] := test.of_mul_left _
  have form := OrdowskiCounts.count_formula p hp po e
  change 2 * (p + 1) * d + (if Even e then p else 1) = p^(e+1) at form
  have hp2 : 2 < p := lt_of_le_of_ne hp.two_le (by intro h; subst p; norm_num at po)
  by_cases ev : Even e
  · rw [if_pos ev] at form
    have pdiv : p ∣ 2 * (p+1) * d := by
      apply (Nat.dvd_add_iff_left (dvd_refl p)).mpr
      rw [form]
      exact dvd_pow_self _ (by omega)
    have pd : p ∣ d := by
      rcases hp.dvd_mul.mp pdiv with h | h
      · rcases hp.dvd_mul.mp h with h | h
        · exact (not_le.mpr hp2 (Nat.le_of_dvd (by decide) h)).elim
        · have : p ∣ 1 := by simpa using (Nat.dvd_sub h (dvd_refl p))
          exact (hp.not_dvd_one this).elim
      · exact h
    have zero : (p^e)^2 ≡ 0 [MOD p] :=
      Nat.modEq_zero_iff_dvd.mpr ((dvd_pow_self p (by omega : e ≠ 0)).trans (dvd_pow_self _ (by decide)))
    have bad : p ∣ 1 := Nat.modEq_zero_iff_dvd.mp ((testD.of_dvd pd).symm.trans zero)
    exact hp.not_dvd_one bad
  · rw [if_neg ev] at form
    have he3 : 3 ≤ e := by
      by_contra! h
      have : e = 2 := by omega
      simp_all
    have hp4 : p^4 ≤ p^(e+1) := Nat.pow_le_pow_right hp.pos (by omega)
    have hd : p^2 < d := by
      by_contra! h
      have b := Nat.mul_le_mul_left (2*(p+1)) h
      have strict : 2*(p+1)*p^2+1 < p^4 := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 3 ≤ p by omega)
        rw [hk]
        nlinarith only [Nat.zero_le k, Nat.zero_le (k^2), Nat.zero_le (k^3), Nat.zero_le (k^4)]
      omega
    have r : (p^e * p) ≡ 1 [MOD d] := by
      rw [← pow_succ, ← form]
      simp [Nat.ModEq, Nat.add_mod]
    have r2 := r.pow 2
    have te := testD.mul_right (p^2)
    have eq : p^2 ≡ 1 [MOD d] := by
      simpa [mul_pow] using te.symm.trans (by simpa [mul_pow] using r2)
    change p^2 % d = 1 % d at eq
    have hpSq : 1 < p^2 := by nlinarith
    rw [Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt (by omega)] at eq
    omega


theorem split_repeated {n : ℕ} (odd : Odd n) (cop : n.Coprime (a n)) (sf : ¬Squarefree n) :
    ∃ p e d : ℕ, p.Prime ∧ Odd p ∧ 2≤e ∧ 0<d ∧ Odd d ∧ d.Coprime (a d) ∧
      d.Coprime p ∧ d<n ∧ d*p^e=n ∧ a n=a d*a (p^e) := by
  have nz : n≠0 := by rintro rfl; simp at odd
  have ex : ∃ p, 1<n.factorization p := by
    by_contra! h
    exact sf (Nat.squarefree_of_factorization_le_one nz h)
  obtain ⟨p,exp⟩ := ex
  have pr : p.Prime := by
    by_contra h
    rw [Nat.factorization_eq_zero_of_not_prime n h] at exp
    omega
  let e := n.factorization p
  let d := ordCompl[p] n
  have dp : 0<d := Nat.ordCompl_pos p nz
  have pd := (Nat.coprime_ordCompl pr nz).symm
  have e2 : 2≤e := by exact exp
  have nval : d*p^e=n := by rw [mul_comm]; exact Nat.ordProj_mul_ordCompl_eq_self n p
  have dvd : p∣n := pr.dvd_iff_one_le_factorization nz |>.mpr (by omega)
  have po := Odd.of_dvd_nat odd dvd
  have dd := Nat.ordCompl_dvd n p
  have od : Odd d := Odd.of_dvd_nat odd dd
  have pwp : 0<p^e := pow_pos pr.pos _
  have big : 1<p^e := one_lt_pow₀ pr.one_lt (by omega)
  have smaller : d<n := by rw [←nval]; simpa using Nat.mul_lt_mul_of_pos_left big dp
  have aval : a n=a d*a (p^e) := nval ▸
    OrdowskiCounts.count_coprime dp pwp (pd.pow_right _)
  have cd : d.Coprime (a d) := cop.of_dvd dd (aval ▸ dvd_mul_right _ _)
  exact ⟨p,e,d,pr,po,e2,dp,od,cd,pd,smaller,nval,aval⟩

end OrdowskiElimination

namespace OMA.R_OeisA224_conjecture_R2_H4_R1
open OeisA224 OrdowskiElimination

def H1 : Prop := ∀ m d : ℕ,
  let R (m A e j : ℕ) : ℤ :=
    let h : ℤ := if Even e then 1 else 2
    let c : ℤ := if Even e then 2 else 1
    let V := (m:ℤ)*(A*c-2*j)
    let f (s : ℤ) := (m:ℤ)*V^e-s*(-((A:ℤ)*s+m*(A*h-2*j)))^e
    (f 1*f (-1))/((m:ℤ)^2-1)
  let e : ℕ := 2
  d ∣ 16*m^4+1-m^2 →
  let A := a m
  let b := A*d
  let p := Nat.nthRoot e (2*d)+1
  let x := p^e
  1 < m → Odd m → m.Coprime A → 2≤d →
  (A*d-1:ℤ)∣R m A e 1 →
  ¬IsPrimePow b → ¬IsPrimePow (b-1) →
  p.Prime → Odd p → m.Coprime p →
  2*(p+1)*d=p*x+(if Even e then p+2 else 2*p+1) →
  (m*x)^2≡1 [MOD b] → ¬(m*x)^2≡1 [MOD b-1]

def H2 : Prop := ∀ m e d : ℕ,
  let R (m A e j : ℕ) : ℤ :=
    let h : ℤ := if Even e then 1 else 2
    let c : ℤ := if Even e then 2 else 1
    let V := (m:ℤ)*(A*c-2*j)
    let f (s : ℤ) := (m:ℤ)*V^e-s*(-((A:ℤ)*s+m*(A*h-2*j)))^e
    (f 1*f (-1))/((m:ℤ)^2-1)
  3≤e → e≤2+Nat.log 3 (27*m^2) → d∈(R m 1 e 0).natAbs.divisors →
  let A := a m
  let b := A*d
  let p := Nat.nthRoot e (2*d)+1
  let x := p^e
  1 < m → Odd m → m.Coprime A → 2≤d →
  (A*d-1:ℤ)∣R m A e 1 →
  ¬IsPrimePow b → ¬IsPrimePow (b-1) →
  p.Prime → Odd p → m.Coprime p →
  2*(p+1)*d=p*x+(if Even e then p+2 else 2*p+1) →
  (m*x)^2≡1 [MOD b] → ¬(m*x)^2≡1 [MOD b-1]

theorem main : H1 → H2 → OMA.R_OeisA224_conjecture_R2.H4 := by
  intro two high n k hn odd _ composite predecessor nonsquare _ _ _ E
  have test : n^2 ≡ 1 [MOD a n*(a n-1)] := by
    rw [E,show a n*(a n-1)*k+1=1+(a n*(a n-1))*k by ring]
    exact Nat.add_mul_mod_self_left ..
  have cn : n.Coprime (a n) := by
    apply Nat.coprime_of_mul_modEq_one n
    exact (by simpa only [←sq] using test.of_mul_right _)
  obtain ⟨p,e,m,pr,po,he,mp,mo,cm,cp,_,nv,av⟩ := split_repeated odd cn nonsquare
  subst n
  by_cases small : m=1
  · subst m
    simp only [one_mul] at test
    exact reject_power pr po he test
  have hm : 1 < m := by omega
  let d := a (p^e)
  have d2 : 2≤d := OMA.R_OeisA224_conjecture_R2.two_le_a _ (pr.two_le.trans (Nat.le_pow (by omega)))
  let R (m A e j : ℕ) : ℤ :=
    let h : ℤ := if Even e then 1 else 2
    let c : ℤ := if Even e then 2 else 1
    let V := (m:ℤ)*(A*c-2*j)
    let f (s : ℤ) := (m:ℤ)*V^e-s*(-((A:ℤ)*s+m*(A*h-2*j)))^e
    (f 1*f (-1))/((m:ℤ)^2-1)
  let DivisorTest (m e d : ℕ) : Prop :=
    let A := a m
    let b := A*d
    let p := Nat.nthRoot e (2*d)+1
    let x := p^e
    1 < m → Odd m → m.Coprime A → 2≤d →
    (A*d-1:ℤ)∣R m A e 1 →
    ¬IsPrimePow b → ¬IsPrimePow (b-1) →
    p.Prime → Odd p → m.Coprime p →
    2*(p+1)*d=p*x+(if Even e then p+2 else 2*p+1) →
    (m*x)^2≡1 [MOD b] → ¬(m*x)^2≡1 [MOD b-1]
  have pair := OrdowskiDivisorAux.arithmetic hm pr po (by omega : 0<e) cp test
  change (d:ℤ)∣R m 1 e 0 ∧ ((a m:ℤ)*d-1)∣R m (a m) e 1 ∧ R m 1 e 0≠0 ∧ _ at pair
  obtain ⟨ddiv,bdiv,nonzeroD,_⟩ := pair
  have member : d∈(R m 1 e 0).natAbs.divisors := by
    apply Nat.mem_divisors.mpr
    exact ⟨by simpa using Int.natAbs_dvd_natAbs.mpr ddiv,Int.natAbs_ne_zero.mpr nonzeroD⟩
  rw [av] at test composite predecessor
  have localD : (m*p^e)^2≡1 [MOD d] := (test.of_mul_right _).of_mul_left _
  have localB := test.of_mul_right _
  have last := test.of_mul_left _
  have hypothesis : DivisorTest m e d := by
    rcases eq_or_lt_of_le he with eq|gt
    · subst e
      exact two m d (OrdowskiDivisorAux.square_dvd pr po localD)
    · exact high m e d gt (exponent_limit hm pr po he localD) member
  dsimp only [DivisorTest] at hypothesis
  rw [show Nat.nthRoot e (2*d)+1=p from recover_prime pr po he] at hypothesis
  exact hypothesis hm mo cm d2 bdiv composite predecessor pr po cp
    (OrdowskiCounts.cleared p e pr po) localB last

end OMA.R_OeisA224_conjecture_R2_H4_R1
