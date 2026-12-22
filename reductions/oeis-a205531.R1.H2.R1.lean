import OMAReductions.R_oeis_a205531_R1
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-! # A fixed-cofactor obstruction for Underwood's 4.X Selfridge conjecture

For n = kq, q prime, reduction modulo q of the two quadratic norms gives
a^(k+1)=a² and b^(k+1)=b², where a+b=10 in the prime field. The (k+1)²
monomials a^i b^j form a finite family closed under multiplying by a or b.
Multiplication by 10 sends every monomial to the sum of its two neighbors.

Partition the residues 0,...,q-1 into 12 bins, and record the bins of every
monomial scaled by t modulo q. If two such profiles agree, their coordinate
differences satisfy the same equations over the integers, since all resulting
discrepancies have absolute value less than q. Repeatedly applying the equation
at a largest absolute coordinate forces every difference to vanish. The
constant monomial then gives equality of the two scalars. Counting profiles
bounds q by 12^((k+1)^2). Cofactors 2 and 3 even force q ≤ 12.

Sources: https://oeis.org/A205531 and https://t5k.org/bios/page.php?id=181 .
The original formal statement is due to @scipher888, and the split into the two
directions of the conjecture is due to @thread3d. -/
/-! A finite cofactor sieve for the dual norm equations in the Underwood
primality problem (OEIS A205531). The argument uses 12 bins per coordinate
to lift a short modular equation to the integers. -/
namespace OMA.Underwood

theorem equal_bin_close {q a b : Nat} (hq : 0 < q)
    (h : 12*a/q=12*b/q) :
    -(q:Int) < 12*((a:Int)-b) ∧ 12*((a:Int)-b) < q := by
  have ha := Nat.mod_add_div (12*a) q
  have hb := Nat.mod_add_div (12*b) q
  rw [h] at ha
  have hm := Nat.mod_lt (12*a) hq
  have hn := Nat.mod_lt (12*b) hq
  omega

private theorem small_multiple {q : Nat} {z : Int} (hd : (q:Int) ∣ z)
    (hl : -(q:Int) < z) (hu : z < q) : z=0 := by
  by_cases hn : 0 < z
  · have := Int.le_of_dvd hn hd;omega
  · by_cases hneg : z < 0
    · have := Int.le_of_dvd (show 0 < -z by omega) (Int.dvd_neg.mpr hd);omega
    · omega

/-- A bounded integer solution to the lifted equations must vanish. -/
private theorem dominated {ι : Type} (D : ι→Int) (f g : ι→ι)
    (rel : ∀ i, 10*D i=D (f i)+D (g i)) (B : Nat)
    (bd : ∀ i, (D i).natAbs ≤ B) : ∀ i,D i=0 := by
  induction B with
  | zero =>
    intro i
    have := bd i
    cases hi : D i <;> simp_all
  | succ B ih =>
    apply ih
    intro i
    have h := congrArg Int.natAbs (rel i)
    rw [Int.natAbs_mul] at h
    have norm := Int.natAbs_add_le (D (f i)) (D (g i))
    have a := bd (f i)
    have b := bd (g i)
    change 10*(D i).natAbs = _ at h
    omega

/-- Coloring q labels by their coordinate bins is injective when each label
supplies a separating coordinate and satisfies the two-neighbor congruence. -/
theorem boxes_injective {ι : Type} (q : Nat) (hq : 0 < q)
    (v : Fin q → ι → Nat) (f g : ι → ι) (base : ι)
    (small : ∀ t i, v t i < q) (idc : ∀ t, v t base=t.val)
    (rel : ∀ t i, (q:Int) ∣ 10*(v t i:Int)-v t (f i)-v t (g i)) :
    Function.Injective (fun t i => 12*v t i/q) := by
  intro t u he
  let D (i : ι) : Int := (v t i:Int)-v u i
  have close (i) : -(q:Int) < 12*D i ∧ 12*D i < q :=
    equal_bin_close hq (congrFun he i)
  have exactRel (i) : 10*D i=D (f i)+D (g i) := by
    let z := 10*D i-D (f i)-D (g i)
    have div : (q:Int) ∣ z := by
      have de := Int.dvd_sub (rel t i) (rel u i)
      rwa [show z = (10*(v t i:Int)-v t (f i)-v t (g i))-(10*(v u i:Int)-v u (f i)-v u (g i)) by dsimp [z,D];omega]
    have a := close i
    have b := close (f i)
    have c := close (g i)
    have zero := small_multiple div (by dsimp [z];omega) (by dsimp [z];omega)
    dsimp [z] at zero
    omega
  have bd (i) : (D i).natAbs ≤ q := by
    have a := small t i
    have b := small u i
    dsimp [D]
    by_cases h : (0:Int) ≤ (v t i:Int)-v u i
    · have := Int.natAbs_of_nonneg h;omega
    · have abs := Int.natAbs_of_nonneg (show 0 ≤ -((v t i:Int)-v u i) by omega)
      rw [Int.natAbs_neg] at abs
      omega
  have h := dominated D f g exactRel q bd base
  dsimp [D] at h
  rw [idc,idc] at h
  apply Fin.ext
  omega

end OMA.Underwood

namespace OMA.Underwood

theorem weight_injection (q k : Nat) (hq : 0 < q) (hk : 2 ≤ k) (a b : Int)
    (hs : (q:Int) ∣ 10-a-b) (ha : (q:Int) ∣ a^(k+1)-a^2)
    (hb : (q:Int) ∣ b^(k+1)-b^2) :
    ∃ f : Fin q → (Fin (k+1) × Fin (k+1)) → Nat,
      Function.Injective f ∧ ∀ t i, f t i < 12 := by
  let shift (i : Fin (k+1)) : Fin (k+1) :=
    if h : i.val < k then ⟨i.val+1,by omega⟩ else ⟨2,by omega⟩
  have wrap (z : Int) (hz : (q:Int) ∣ z^(k+1)-z^2) (i : Fin (k+1)) :
      (q:Int) ∣ z^(i.val+1)-z^(shift i).val := by
    by_cases h : i.val < k
    · simp [shift,h]
    · have he : i.val=k := by have := i.isLt;omega
      simpa [shift,h,he] using hz
  let I := Fin (k+1) × Fin (k+1)
  let w (i : I) := a^i.1.val*b^i.2.val
  let F (i : I) : I := (shift i.1,i.2)
  let G (i : I) : I := (i.1,shift i.2)
  let e : I := (0,0)
  have we : w e=1 := by simp [w,e]
  have lin (i : I) : (q:Int) ∣ 10*w i-w (F i)-w (G i) := by
    have h1 := Int.dvd_mul_of_dvd_left (c := w i) hs
    have h2 := Int.dvd_mul_of_dvd_left (c := b^i.2.val) (wrap a ha i.1)
    have h3 := Int.dvd_mul_of_dvd_right (b := a^i.1.val) (wrap b hb i.2)
    have h := Int.dvd_add (Int.dvd_add h1 h2) h3
    have he : (10-a-b)*w i+(a^(i.1.val+1)-a^(shift i.1).val)*b^i.2.val+
        a^i.1.val*(b^(i.2.val+1)-b^(shift i.2).val) = 10*w i-w (F i)-w (G i) := by
      dsimp [w,F,G];simp only [Int.pow_succ];grind +ring
    rwa [he] at h
  let rep (t : Fin q) (i : I) := (t.val:Int)*w i
  let v (t : Fin q) (i : I) := ((rep t i)%(q:Int)).toNat
  have qp : 0 < (q:Int) := by omega
  have castV (t i) : (v t i:Int) = rep t i%q :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have small (t i) : v t i < q := by
    have := Int.emod_lt_of_pos (rep t i) qp;have := castV t i;omega
  have idc (t : Fin q) : v t e=t.val := by
    have lt := t.isLt
    simp [v,rep,we,Int.emod_eq_of_lt (show (0:Int) ≤ t.val by omega) (show (t.val:Int) < q by omega)]
  have residual (t i) : (q:Int) ∣ rep t i-(v t i:Int) := by
    refine ⟨(rep t i)/q,?_⟩
    rw [castV];have := Int.mul_ediv_add_emod (rep t i) q;omega
  have rel (t : Fin q) (i : I) : (q:Int) ∣ 10*(v t i:Int)-v t (F i)-v t (G i) := by
    have hl := Int.dvd_mul_of_dvd_right (b := (t.val:Int)) (lin i)
    have h := Int.dvd_add (Int.dvd_add (Int.dvd_sub hl
      (Int.dvd_mul_of_dvd_right (b := 10) (residual t i))) (residual t (F i))) (residual t (G i))
    have he : (t.val:Int)*(10*w i-w (F i)-w (G i))-10*(rep t i-(v t i:Int))+
        (rep t (F i)-(v t (F i):Int))+(rep t (G i)-(v t (G i):Int)) =
        10*(v t i:Int)-v t (F i)-v t (G i) := by
      dsimp [rep];grind +ring
    rwa [he] at h
  refine ⟨fun t i => 12*v t i/q, boxes_injective q hq v F G e small idc rel,?_⟩
  intro t i
  exact (Nat.div_lt_iff_lt_mul hq).mpr (Nat.mul_lt_mul_of_pos_left (small t i) (by decide))

end OMA.Underwood

namespace OMA.Underwood

private theorem bounded_encoding (base : Nat) (hb : 0 < base) (n : Nat) :
    ∃ code : (Fin n→Nat)→Nat,
      (∀ f, (∀ i, f i < base) → code f < base^n) ∧
      (∀ f g, (∀ i, f i < base) → (∀ i, g i < base) → code f=code g → f=g) := by
  induction n with
  | zero => exact ⟨fun _ => 0,by simp,fun _ _ _ _ _ => funext (fun i => Fin.elim0 i)⟩
  | succ n ih =>
    obtain ⟨old,small,inj⟩ := ih
    let code (f : Fin (n+1)→Nat) := f 0+base*old (fun i => f i.succ)
    refine ⟨code,?_,?_⟩
    · intro f hf
      have he := small (fun i => f i.succ) (fun i => hf i.succ)
      have hm := Nat.mul_le_mul_left base (Nat.succ_le_of_lt he)
      simp only [Nat.mul_succ] at hm
      have hn := hf 0
      dsimp [code]
      rw [Nat.pow_succ,Nat.mul_comm (base^n) base]
      omega
    · intro f g hf hg h
      have heads := congrArg (·%base) h
      simp only [code,Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0),Nat.mod_eq_of_lt (hg 0)] at heads
      simp only [code,heads,Nat.add_left_cancel_iff] at h
      have tails := inj (fun i => f i.succ) (fun i => g i.succ) (fun i => hf i.succ)
        (fun i => hg i.succ) (Nat.eq_of_mul_eq_mul_left hb h)
      exact funext (Fin.cases heads (fun j => congrFun tails j))

private theorem length_le (B : Nat) (l : List Nat) (h : l.Nodup) (hbound : ∀ i ∈ l,i < B) :
    l.length ≤ B := by
  induction B generalizing l with
  | zero =>
    cases l with
    | nil => simp
    | cons n l => have := hbound n (by simp);omega
  | succ B ih =>
    by_cases hm : B∈l
    · have small (x) (hx : x∈l.erase B) : x < B := by
        have := hbound x (List.mem_of_mem_erase hx)
        have diff : x≠B := fun e => h.not_mem_erase (by simpa only [e] using hx : B∈l.erase B)
        omega
      have hl := ih _ (h.erase B) small
      rw [List.length_erase_of_mem hm] at hl;omega
    · have hl := ih l h (fun x hx => by have := hbound x hx; have diff : x≠B := fun e => hm (e ▸ hx);omega)
      omega

private theorem inj_ofFn_nodup (m : Nat) (f : Fin m→Nat) (inj : Function.Injective f) :
    (List.ofFn f).Nodup := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ,List.nodup_cons]
    constructor
    · intro mem
      obtain ⟨i,e⟩ := List.mem_ofFn.mp mem
      have bad := congrArg Fin.val (inj e)
      simp at bad
    · exact ih _ (fun i j e => Fin.succ_inj.mp (inj e))

/-- A composite with fixed cofactor k can have only finitely many prime
factors q whenever the two norm congruences hold at q. -/
theorem cofactor_bound (q k : Nat) (hq : 0 < q) (hk : 2 ≤ k) (a b : Int)
    (hs : (q:Int) ∣ 10-a-b) (ha : (q:Int) ∣ a^(k+1)-a^2)
    (hb : (q:Int) ∣ b^(k+1)-b^2) :
    q ≤ 12^((k+1)^2) := by
  obtain ⟨f,inj,small⟩ := weight_injection q k hq hk a b hs ha hb
  have bp : 0 < 12^(k+1) := Nat.pow_pos (by decide)
  obtain ⟨inner,inner_lt,inner_inj⟩ := bounded_encoding 12 (by decide) (k+1)
  obtain ⟨outer,outer_lt,outer_inj⟩ := bounded_encoding _ bp (k+1)
  let row (t : Fin q) (i : Fin (k+1)) := inner (fun j => f t (i,j))
  let pack (t : Fin q) := outer (row t)
  have rsmall t i : row t i < 12^(k+1) := inner_lt _ (fun j => small t (i,j))
  have packed (t : Fin q) : pack t < 12^((k+1)^2) := by
    have h := outer_lt (row t) (rsmall t)
    simpa [pack, Nat.pow_two,Nat.pow_mul] using h
  have pInj : Function.Injective pack := by
    intro t u he
    have rows := outer_inj _ _ (rsmall t) (rsmall u) he
    apply inj
    funext ⟨i,j⟩
    have cols := inner_inj _ _
      (fun j => small t (i,j)) (fun j => small u (i,j)) (congrFun rows i)
    exact congrFun cols j
  have h := length_le _ (List.ofFn pack) (inj_ofFn_nodup q pack pInj) (fun z hz => by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz;exact packed i)
  simpa using h

end OMA.Underwood

/-! A witness for Paul Underwood's 4.X Selfridge conjecture forces two norm
congruences at every prime divisor. At any fixed cofactor these exclude all
sufficiently large prime divisors. Source: OEIS A205531 and Underwood's original
Prime Pages statement, as formalized by @scipher888. -/
namespace OMA.Underwood

open Polynomial OMA.S_oeis_a205531

private theorem scalar_norm {R : Type*} [CommRing R] (s : R) (m : Nat)
    (hd : (X^2-C s*X+1 : R[X]) ∣ (X+C 2)^m-C (5+2*s)) :
    (5+2*s)^m=(5+2*s)^2 := by
  let w : QuadraticAlgebra R (-1) s := QuadraticAlgebra.omega
  let φ := algebraMap R (QuadraticAlgebra R (-1) s)
  let ev := eval₂RingHom φ w
  have evX : ev X=w := by simp [ev]
  have evC (t : R) : ev (C t)=φ t := by simp [ev]
  have root : w^2-φ s*w+1=0 := by
    change (QuadraticAlgebra.omega : QuadraticAlgebra R (-1) s)^2 -
      algebraMap R (QuadraticAlgebra R (-1) s) s * QuadraticAlgebra.omega + 1=0
    rw [pow_two,QuadraticAlgebra.omega_mul_omega_eq_algebraMap,map_neg,map_one]
    ring
  obtain ⟨v,hv⟩ := hd
  have eqn := congrArg ev hv
  simp only [map_sub,map_add,map_mul,map_pow,map_one,evC,evX,root,zero_mul] at eqn
  have eq0 : (w+φ 2)^m=φ (5+2*s) := by
    simpa only [map_add,map_mul] using (sub_eq_zero.mp eqn)
  have nm : QuadraticAlgebra.norm (w+φ 2)=5+2*s := by
    have hre : (w+φ 2).re=(0:R)+2 := rfl
    have him : (w+φ 2).im=(1:R)+0 := rfl
    rw [QuadraticAlgebra.norm_def,hre,him]
    ring
  have norms := congrArg (QuadraticAlgebra.norm (R := R) (a := -1) (b := s)) eq0
  rw [map_pow,nm] at norms
  exact norms.trans (QuadraticAlgebra.norm_algebraMap _)

theorem witness_norms {n y : Nat} (hw : IsUnderwoodWitness n y) :
    (5+2*(y:ZMod n))^(n+1)=(5+2*(y:ZMod n))^2 ∧
    (5-2*(y:ZMod n))^(n+1)=(5-2*(y:ZMod n))^2 := by
  refine ⟨scalar_norm _ _ hw.2.1,?_⟩
  have h : (X^2-C (-(y:ZMod n))*X+1 : (ZMod n)[X]) ∣
      (X+C 2)^(n+1)-C (5+2*(-(y:ZMod n))) := by
    simpa only [map_neg,neg_mul,sub_neg_eq_add,mul_neg,←sub_eq_add_neg] using hw.2.2
  simpa only [mul_neg,←sub_eq_add_neg] using scalar_norm _ _ h

theorem witness_cofactor_norms {k q y : Nat} (hq : q.Prime)
    (hw : IsUnderwoodWitness (k*q) y) :
    (5+2*(y:ZMod q))^(k+1)=(5+2*(y:ZMod q))^2 ∧
    (5-2*(y:ZMod q))^(k+1)=(5-2*(y:ZMod q))^2 := by
  letI : Fact q.Prime := ⟨hq⟩
  let φ := ZMod.castHom (show q ∣ k*q from Nat.dvd_mul_left q k) (ZMod q)
  have shrink (z : ZMod q) : z^(k*q+1)=z^(k+1) := by
    rw [Nat.mul_comm k q, pow_succ, pow_mul, ZMod.pow_card, ←pow_succ]
  have reduce (a : ZMod (k*q)) (hn : a^(k*q+1)=a^2) :
      (φ a)^(k+1)=(φ a)^2 := by
    have h := congrArg φ hn
    simpa only [map_pow,shrink] using h
  obtain ⟨first,second⟩ := witness_norms hw
  exact ⟨by simpa only [map_add,map_mul,map_natCast,map_ofNat] using reduce _ first,
    by simpa only [map_sub,map_mul,map_natCast,map_ofNat] using reduce _ second⟩

private theorem fixed_small_cofactor {q k : Nat} (hq : q.Prime) (hk : k=2 ∨ k=3)
    (a b : ZMod q) (hab : a+b=10) (ha : a^(k+1)=a^2) (hb : b^(k+1)=b^2) : q ≤ 12 := by
  letI : Fact q.Prime := ⟨hq⟩
  have roots (t : ZMod q) (ht : t^(k+1)=t^2) : t=0 ∨ t=1 ∨ t= -1 := by
    have poly : t*t*(t-1)*(t+1)=0 := by
      rcases hk with rfl|rfl
      · linear_combination (t+1)*ht
      · linear_combination ht
    simpa only [mul_eq_zero,sub_eq_zero,add_eq_zero_iff_eq_neg,or_self,or_assoc] using poly
  have bound (z : Int) (positive : 0 < z) (upper : z ≤ 12) (hz : (z:ZMod q)=0) : q ≤ 12 := by
    have := Int.le_of_dvd positive ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz)
    omega
  rcases roots a ha with rfl|rfl|rfl <;> rcases roots b hb with rfl|rfl|rfl
  all_goals first
    | apply bound 8 (by decide) (by decide); push_cast; linear_combination -hab
    | apply bound 9 (by decide) (by decide); push_cast; linear_combination -hab
    | apply bound 10 (by decide) (by decide); push_cast; linear_combination -hab
    | apply bound 11 (by decide) (by decide); push_cast; linear_combination -hab
    | apply bound 12 (by decide) (by decide); push_cast; linear_combination -hab

theorem witness_prime_factor_bound {k q y : Nat} (hq : q.Prime) (hk : 2 ≤ k)
    (hw : IsUnderwoodWitness (k*q) y) : q ≤ if k ≤ 3 then 12 else 12^((k+1)^2) := by
  obtain ⟨first,second⟩ := witness_cofactor_norms hq hw
  by_cases small : k ≤ 3
  · rw [if_pos small]
    exact fixed_small_cofactor hq (by omega) _ _ (by ring) first second
  · rw [if_neg small]
    have reduce (a : Int) (hn : (a:ZMod q)^(k+1)=(a:ZMod q)^2) :
        (q:Int) ∣ a^(k+1)-a^2 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp
      push_cast
      exact sub_eq_zero.mpr hn
    apply cofactor_bound q k hq.pos hk (5+2*(y:Int)) (5-2*(y:Int))
    · simp [show (10:Int)-(5+2*(y:Int))-(5-2*(y:Int))=0 by ring]
    · apply reduce
      push_cast
      exact first
    · apply reduce
      push_cast
      exact second

end OMA.Underwood




namespace OMA.Underwood
open Polynomial OMA.S_oeis_a205531

/-- A root of the cofactor norm equation over the prime field is zero or a
root of unity of order dividing both shifted primes. -/
theorem gcd_root {p q : Nat} (hp : p.Prime) (hq : q.Prime) (t : ZMod q)
    (h : t^(p+1)=t^2) : t^(Nat.gcd (p-1) (q-1)+1)=t := by
  letI : Fact q.Prime := ⟨hq⟩
  by_cases ht : t=0
  · simp [ht]
  have e : p+1=(p-1)+2 := by have := hp.two_le;omega
  have eq : t^(p-1)*t^2=1*t^2 := by simpa only [←pow_add,←e,one_mul] using h
  have one : t^(p-1)=1 := mul_right_cancel₀ (pow_ne_zero 2 ht) eq
  have d1 := (orderOf_dvd_iff_pow_eq_one).mpr one
  have d2 := (orderOf_dvd_iff_pow_eq_one).mpr (ZMod.pow_card_sub_one_eq_one ht)
  rw [pow_succ,(orderOf_dvd_iff_pow_eq_one).mp (Nat.dvd_gcd d1 d2),one_mul]

private theorem factor_dvd_eval {p q y : Nat} (hp : p.Prime) (hq : q.Prime)
    (hw : IsUnderwoodWitness (p*q) y) {M : Int} (U V : Int → Int)
    (cert : ∀ z, U z*(z^(Nat.gcd (p-1) (q-1)+1)-z) +
      V z*((10-z)^(Nat.gcd (p-1) (q-1)+1)-(10-z))=M) : (q:Int)∣M := by
  obtain ⟨h1,h2⟩ := witness_cofactor_norms hq hw
  let z := 5+2*(y:Int)
  have a : (z:ZMod q)^(Nat.gcd (p-1) (q-1)+1)=(z:ZMod q) := by
    simpa [z] using gcd_root hp hq _ h1
  have b : (10-(z:ZMod q))^(Nat.gcd (p-1) (q-1)+1)=10-(z:ZMod q) := by
    have comp : (10:ZMod q)-(z:ZMod q)=5-2*(y:ZMod q) := by dsimp [z];push_cast;ring
    rw [comp];exact gcd_root hp hq _ h2
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd M q).mp
  have h := congrArg (Int.castRingHom (ZMod q)) (cert z)
  simp only [map_add,map_mul,map_sub,map_pow,map_ofNat,Int.coe_castRingHom] at h
  simpa only [a,b,sub_self,mul_zero,add_zero] using h.symm

/-- Every integer-valued Bézout identity for the two fixed-gcd polynomials
forces the product of the distinct primes to divide the constant. -/
theorem semiprime_dvd_evaluations {p q y : Nat} (hp : p.Prime) (hq : q.Prime) (ne : p≠q)
    (hw : IsUnderwoodWitness (p*q) y) {M : Int} (U V : Int → Int)
    (cert : ∀ z, U z*(z^(Nat.gcd (p-1) (q-1)+1)-z) +
      V z*((10-z)^(Nat.gcd (p-1) (q-1)+1)-(10-z))=M) : ((p*q:Nat):Int)∣M := by
  have qd := factor_dvd_eval hp hq hw U V cert
  have pd := factor_dvd_eval hq hp (by simpa only [Nat.mul_comm] using hw) U V
    (by simpa only [Nat.gcd_comm (q-1) (p-1)] using cert)
  exact Int.natCast_dvd.mpr (((Nat.coprime_primes hp hq).mpr ne).mul_dvd_of_dvd_of_dvd
    (Int.natCast_dvd.mp pd) (Int.natCast_dvd.mp qd))

/-- The polynomial-ring form of the fixed-gcd eliminant obstruction. -/
theorem semiprime_dvd_eliminant {p q y g : Nat} (hp : p.Prime) (hq : q.Prime) (ne : p≠q)
    (hw : IsUnderwoodWitness (p*q) y) (hg : g=Nat.gcd (p-1) (q-1))
    (U V : Polynomial Int) {M : Int}
    (cert : U*(X^(g+1)-X)+V*((10-X)^(g+1)-(10-X))=C M) : ((p*q:Nat):Int)∣M := by
  subst g
  apply semiprime_dvd_evaluations hp hq ne hw (fun z => U.eval z) (fun z => V.eval z)
  intro z
  have h := congrArg (evalRingHom z) cert
  simpa using h

end OMA.Underwood



namespace OMA.Underwood
open OMA.S_oeis_a205531

/-- A square denominator gives a nonnegative Kronecker symbol, including the
project convention at zero and the factor at two. -/
theorem kronecker_square_nonneg (a : Int) (n : Nat) : 0 ≤ kronecker a (n^2) := by
  by_cases zero : n = 0
  · subst n
    change (0:Int) ≤ if |a| = 1 then 1 else 0
    split <;> decide
  let v := n.factorization 2
  obtain ⟨t,ht⟩ : 2^v ∣ n := Nat.ordProj_dvd n 2
  have e : (n^2).factorization 2 = v+v := by
    simp [v, Nat.factorization_pow, two_nsmul]
  have quot : n^2 / 2^(v+v) = t^2 := by
    calc
      n^2 / 2^(v+v) = ((2^v * t)^2) / (2^v)^2 := by
        rw [←ht, pow_add, pow_two (2^v)]
      _ = t^2 := by rw [Nat.mul_pow,Nat.mul_div_cancel_left _ (by positivity)]
  unfold kronecker
  rw [if_neg (pow_ne_zero _ zero)]
  dsimp only
  rw [e, quot, pow_add, jacobiSym.pow_right]
  exact mul_nonneg (mul_self_nonneg _) (sq_nonneg _)

/-- In particular perfect squares cannot have a 4.X Selfridge witness. -/
theorem no_square_witness (n y : Nat) : ¬ IsUnderwoodWitness (n^2) y := by
  intro h
  have nn := kronecker_square_nonneg ((y:Int)^2-4) n
  rw [h.1] at nn
  omega

end OMA.Underwood

namespace OMA.Underwood
open OMA.S_oeis_a205531
theorem witness_gcd_roots {p q y : Nat} (hp : p.Prime) (hq : q.Prime)
    (hw : IsUnderwoodWitness (p*q) y) :
    (5+2*(y:ZMod q))^(Nat.gcd (p-1) (q-1)+1)=5+2*(y:ZMod q) ∧
    (5-2*(y:ZMod q))^(Nat.gcd (p-1) (q-1)+1)=5-2*(y:ZMod q) := by
  obtain ⟨u,v⟩ := witness_cofactor_norms hq hw
  exact ⟨gcd_root hp hq _ u,gcd_root hp hq _ v⟩
end OMA.Underwood



namespace OMA.Underwood
open OMA.S_oeis_a205531

/-- For each fixed gcd, both primes in any semiprime witness lie in an
explicit finite interval. -/
theorem semiprime_fixed_gcd_bound {p q y g : Nat} (hp : p.Prime) (hq : q.Prime)
    (hw : IsUnderwoodWitness (p*q) y) (eg : g=Nat.gcd (p-1) (q-1)) :
    p ≤ 12^((g+2)^2) ∧ q ≤ 12^((g+2)^2) := by
  have pos : 0 < g := eg ▸ Nat.gcd_pos_of_pos_left _ (by have := hp.two_le;omega)
  have bound (r : Nat) (rp : r.Prime)
      (first : (5+2*(y:ZMod r))^(g+1)=5+2*(y:ZMod r))
      (second : (5-2*(y:ZMod r))^(g+1)=5-2*(y:ZMod r)) : r ≤ 12^((g+2)^2) := by
    have scalar (x : Int) (root : (x:ZMod r)^(g+1)=(x:ZMod r)) :
        (r:Int)∣x^(g+1+1)-x^2 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mp
      push_cast
      rw [pow_succ,root,pow_two,sub_self]
    apply cofactor_bound r (g+1) rp.pos (by omega) (5+2*(y:Int)) (5-2*(y:Int))
    · simp [show (10:Int)-(5+2*(y:Int))-(5-2*(y:Int))=0 by ring]
    · apply scalar;push_cast;exact first
    · apply scalar;push_cast;exact second
  have qroots := witness_gcd_roots hp hq hw
  have proots := witness_gcd_roots hq hp (by simpa only [Nat.mul_comm] using hw)
  rw [Nat.gcd_comm (q-1) (p-1)] at proots
  rw [←eg] at proots qroots
  exact ⟨bound _ hp proots.1 proots.2,bound _ hq qroots.1 qroots.2⟩

end OMA.Underwood

namespace OMA.R_oeis_a205531_R1_H2_R1

open OMA.S_oeis_a205531

/-- Remaining distinct-prime products with large common divisor. -/
def H1 : Prop := ∀ k q y : Nat, k.Prime → q.Prime → k < q →
  let g := Nat.gcd (k-1) (q-1)
  30 < g → q ≤ 12^((g+2)^2) → ¬ IsUnderwoodWitness (k*q) y

/-- At least three prime factors counted with multiplicity, with q chosen largest. -/
def H2 : Prop := ∀ k q y : Nat, 2 ≤ k → ¬k.Prime → q.Prime →
  (∀ r : Nat, r.Prime → r ∣ k → r ≤ q) →
  q ≤ (if k ≤ 3 then 12 else 12^((k+1)^2)) → ¬ IsUnderwoodWitness (k*q) y

/-- The bounded common-divisor range admitting a finite certificate. -/
def H3 : Prop := ∀ k q y : Nat, k.Prime → q.Prime → k < q →
  let g := Nat.gcd (k-1) (q-1)
  g ≤ 30 → q ≤ 12^((g+2)^2) → ¬ IsUnderwoodWitness (k*q) y

theorem main : H1 → H2 → H3 → OMA.R_oeis_a205531_R1.H2 := by
  intro semiprime composite finiteCases n hw
  obtain ⟨y,hy⟩ := hw
  by_contra nonprime
  have n0 : n≠0 := by
    rintro rfl
    have h : (if |(y:Int)^2-4|=1 then (1:Int) else 0) = -1 := hy.1
    split at h <;> omega
  have n1 : n≠1 := by
    rintro rfl
    have h := hy.1
    simpa [kronecker] using h
  obtain ⟨r,rp,rd⟩ := Nat.exists_prime_and_dvd n1
  have mem : r∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨rp,rd,n0⟩
  let q := n.primeFactors.max' ⟨r,mem⟩
  have member : q∈n.primeFactors := Finset.max'_mem _ _
  obtain ⟨qp,qd,_⟩ := Nat.mem_primeFactors.mp member
  obtain ⟨k,e⟩ := qd
  have nk : n=k*q := e.trans (Nat.mul_comm ..)
  have wk : IsUnderwoodWitness (k*q) y := nk ▸ hy
  have hk : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> simp_all
  have largest (p : Nat) (pp : p.Prime) (pd : p ∣ k) : p ≤ q := by
    have pn : p ∣ n := nk ▸ dvd_trans pd (dvd_mul_right k q)
    exact Finset.le_max' _ _ (Nat.mem_primeFactors.mpr ⟨pp,pn,n0⟩)
  have cap := OMA.Underwood.witness_prime_factor_bound qp hk wk
  by_cases pk : k.Prime
  · have ne : k ≠ q := by
      rintro rfl
      exact OMA.Underwood.no_square_witness _ y (by simpa only [Nat.pow_two] using wk)
    have lt := Nat.lt_of_le_of_ne (largest k pk dvd_rfl) ne
    have bounds := OMA.Underwood.semiprime_fixed_gcd_bound pk qp wk rfl
    by_cases small : Nat.gcd (k-1) (q-1) ≤ 30
    · exact finiteCases k q y pk qp lt small bounds.2 wk
    · exact semiprime k q y pk qp lt (by omega) bounds.2 wk
  · exact composite k q y hk pk qp largest cap wk

end OMA.R_oeis_a205531_R1_H2_R1
