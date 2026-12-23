import OMAStatements.S_oeis_a266528
import Mathlib.NumberTheory.LSeries.PrimesInAP

namespace OMA.R_oeis_a266528_R1

/-- On positive primitive levels search over the square and cube only. -/
def H1 : Prop := ∀ m : ℤ, 0 < m →
    (∀ d : ℕ, 2 ≤ d → ¬ (d : ℤ)^30 ∣ m) →
    (∀ u : ℤ, 0 < u → m ≠ u^2 ∧ m ≠ u^3) →
    ∃ (t : ℕ) (y z : ℤ), let p := 5*t+2
      let s := y^2+z^3-m
      p.Prime ∧ 0 < y ∧ 0 < z ∧ 0 < s ∧ s < p ∧
        (((s : ZMod p)^(4*t+1)).val)^5 < p

/-- On negative primitive levels search over the fifth power and square only. -/
def H2 : Prop := ∀ m : ℤ, m < 0 →
    (∀ d : ℕ, 2 ≤ d → ¬ (d : ℤ)^30 ∣ m) →
    (∀ u : ℤ, 0 < u → m ≠ -432*u^6) →
    ∃ (t : ℕ) (x y : ℤ), let p := 3*t+2
      let s := m+x^5-y^2
      p.Prime ∧ 0 < x ∧ 0 < y ∧ 0 < s ∧ s < p ∧
        (((s : ZMod p)^(2*t+1)).val)^3 < p

lemma inverse_power {p d e k : ℕ} (prime : p.Prime)
    (exp : e*d = (p-1)*k+1) (a : ZMod p) : (a^e)^d=a := by
  let : Fact p.Prime := ⟨prime⟩
  rw [← pow_mul,exp,pow_succ,pow_mul]
  by_cases h : a=0
  · simp [h]
  · simp [ZMod.pow_card_sub_one_eq_one h]

lemma recover {p d e k : ℕ} (prime : p.Prime)
    (exp : e*d = (p-1)*k+1) {s : ℤ} (pos : 0<s) (small : s<p)
    (short : (((s : ZMod p)^e).val)^d < p) :
    ∃ u : ℤ, 0<u ∧ u^d=s := by
  let : Fact p.Prime := ⟨prime⟩
  let r := ((s : ZMod p)^e).val
  have congr : ((r^d : ℕ) : ZMod p) = (s.toNat : ZMod p) := by
    rw [Nat.cast_pow,show (r : ZMod p)=(s : ZMod p)^e from ZMod.natCast_zmod_val _,
      inverse_power prime exp,← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
  have eq := congrArg ZMod.val congr
  rw [ZMod.val_natCast_of_lt short,ZMod.val_natCast_of_lt (by omega)] at eq
  change r^d = s.toNat at eq
  have eqz : (r : ℤ)^d=s := by rw [← Nat.cast_pow,eq,Int.toNat_of_nonneg pos.le]
  refine ⟨r,?_,eqz⟩
  by_contra! h
  have zero : r=0 := by omega
  have hd : d≠0 := by intro h; simp [h] at exp
  simp [zero,hd] at eqz
  omega

/-- Arbitrarily large primes in the two progressions show that every genuine
positive solution succeeds in its corresponding two-variable search. -/
lemma necessary (sol : type_of% @OMA.S_oeis_a266528.main) : H1 ∧ H2 := by
  constructor
  · intro m _ _ _
    obtain ⟨x,y,z,hx,hy,hz,eq⟩ := sol m
    obtain ⟨p,large,hp,hm⟩ := Nat.forall_exists_prime_gt_and_modEq
      (x.toNat^5+x.toNat) (q:=5) (a:=2) (by decide) (by decide)
    change p%5=2%5 at hm
    let t := p/5
    have pe : 5*t+2=p := by dsimp [t]; omega
    refine ⟨t,y,z,?_⟩
    dsimp only
    rw [pe,show y^2+z^3-m=x^5 by linarith]
    have small : x.toNat^5 < p := by omega
    have cast : (x.toNat : ℤ)=x := Int.toNat_of_nonneg hx.le
    have less : x^5 < (p : ℤ) := by rw [← cast]; exact_mod_cast small
    refine ⟨hp,hy,hz,by positivity,less,?_⟩
    rw [Int.cast_pow,← pow_mul, Nat.mul_comm 5, pow_mul,
      inverse_power (k:=4) hp (by omega),← cast, Int.cast_natCast,
      ZMod.val_natCast_of_lt (by omega)]
    exact small
  · intro m _ _ _
    obtain ⟨x,y,z,hx,hy,hz,eq⟩ := sol m
    obtain ⟨p,large,hp,hm⟩ := Nat.forall_exists_prime_gt_and_modEq
      (z.toNat^3+z.toNat) (q:=3) (a:=2) (by decide) (by decide)
    change p%3=2%3 at hm
    let t := p/3
    have pe : 3*t+2=p := by dsimp [t]; omega
    refine ⟨t,x,y,?_⟩
    dsimp only
    rw [pe,show m+x^5-y^2=z^3 by linarith]
    have small : z.toNat^3 < p := by omega
    have cast : (z.toNat : ℤ)=z := Int.toNat_of_nonneg hz.le
    have less : z^3 < (p : ℤ) := by rw [← cast]; exact_mod_cast small
    refine ⟨hp,hx,hy,by positivity,less,?_⟩
    rw [Int.cast_pow,← pow_mul, Nat.mul_comm 3, pow_mul,
      inverse_power (k:=2) hp (by omega),← cast, Int.cast_natCast,
      ZMod.val_natCast_of_lt (by omega)]
    exact small

/-- The cancelling square in the cubic expansion leaves exactly -432u⁶. -/
lemma negative_family {u : ℤ} (hu : 0<u) :
    ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -432*u^6+x^5=y^2+z^3 := by
  have h : 1 ≤ u^3 := by have hpos := pow_pos hu 3; omega
  refine ⟨(12*u)^3,6*u^3*(12^5*u^3-6),u^2*(12^5*u^3-12),by positivity,?_,?_,by ring⟩
  · exact mul_pos (by positivity) (by linarith)
  · exact mul_pos (by positivity) (by linarith)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a266528.main := by
  intro plus minus m
  generalize size : m.natAbs=n
  induction n using Nat.strong_induction_on generalizing m with
  | h n ih =>
    by_cases zero : m=0
    · subst m
      exact ⟨8,104,28,by decide,by decide,by decide,by decide⟩
    by_cases primitive : ∀ d : ℕ, 2 ≤ d → ¬ (d : ℤ)^30 ∣ m
    · by_cases pos : 0 < m
      · by_cases special : ∃ u : ℤ, 0<u ∧ (m=u^2 ∨ m=u^3)
        · obtain ⟨u,hu,h|h⟩ := special
          · exact ⟨1,u,1,by decide,hu,by decide,by rw [h]; ring⟩
          · exact ⟨1,1,u,by decide,by decide,hu,by rw [h]; ring⟩
        obtain ⟨t,y,z,hp,hy,hz,hs,lt,short⟩ := plus m pos primitive (by push_neg at special; exact special)
        obtain ⟨x,hx,eq⟩ := recover (k:=4) hp (by omega) hs lt short
        exact ⟨x,y,z,hx,hy,hz,by linarith⟩
      · by_cases family : ∃ u : ℤ, 0<u ∧ m = -432*u^6
        · obtain ⟨u,hu,rfl⟩ := family
          exact negative_family hu
        obtain ⟨t,x,y,hp,hx,hy,hs,lt,short⟩ := minus m (by omega) primitive (by push_neg at family; exact family)
        obtain ⟨z,hz,eq⟩ := recover (k:=2) hp (by omega) hs lt short
        exact ⟨x,y,z,hx,hy,hz,by linarith⟩
    · push_neg at primitive
      obtain ⟨d,hd,v,hv⟩ := primitive
      have nv : v ≠ 0 := by intro h; simp [h] at hv; contradiction
      have mag := congrArg Int.natAbs hv
      simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,size] at mag
      have big : 1 < d^30 := one_lt_pow₀ (by omega) (by decide)
      have vpos : 0 < v.natAbs := Int.natAbs_pos.mpr nv
      have less : v.natAbs < n := by nlinarith [Nat.mul_le_mul_right v.natAbs (show 2 ≤ d^30 by omega)]
      obtain ⟨x,y,z,hx,hy,hz,eq⟩ := ih v.natAbs less v rfl
      refine ⟨(d:ℤ)^6*x,(d:ℤ)^15*y,(d:ℤ)^10*z,by positivity,by positivity,by positivity,?_⟩
      rw [hv]
      linear_combination (d:ℤ)^30 * eq

end OMA.R_oeis_a266528_R1
