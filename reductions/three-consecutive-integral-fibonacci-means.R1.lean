import OMAStatements.S_three_consecutive_integral_fibonacci_means

/-!
# A cofactor test for three integral Fibonacci means

At m = p*t test the Fibonacci sequence near t instead of m. The
congruence modulo p alone loses information when p divides t. The
first-order calculation below lifts both signs through every such power.
-/
namespace OMA.R_three_consecutive_integral_fibonacci_means_R1

open OMA.S_three_consecutive_integral_fibonacci_means
open Nat (fib)

/-- Prime Frobenius for the Fibonacci pair. The split case is a return
at p-1, the inert case a return to the negative pair at p+1.
Compare Mandal and Mohan, arXiv:2611.32519, Lemma 2.19. -/
def H1 : Prop := ∀ p : Nat, p.Prime → p ≠ 5 →
  if p%5 = 1 ∨ p%5 = 4 then
    (p:Int) ∣ (fib (p-1):Int) ∧ (p:Int) ∣ (fib (p-1+1):Int)-1
  else
    (p:Int) ∣ (fib (p+1):Int) ∧ (p:Int) ∣ (fib (p+1+1):Int)-(-1)

/-- Find a window by testing only prime cofactors. At an inert prime
the residue to test is -F(t-2) for t ≥ 2. Writing it as F(t+1)-2F(t)
also covers the prime index t = 1 without truncated subtraction. -/
def H2 : Prop := ∃ n : Nat, 0 < n ∧
  ∀ p k t : Nat, p.Prime → p^k ∣ t → n ≤ p*t → p*t ≤ n+2 →
    if p = 5 then 4 ∣ t
    else if p%5 = 1 ∨ p%5 = 4 then (p:Int)^(k+1) ∣ (fib (t+2):Int)-1
    else (p:Int)^(k+1) ∣ (fib (t+1):Int)-2*(fib t:Int)-1

theorem product_pair
    (f : Nat → Int) (z : f 0 = 0) (o : f 1 = 1)
    (r : ∀ x, f (x+2) = f x + f (x+1))
    (a b : Nat) :
    f (a+b) = f a * (f (b+1) - f b) + f (a+1) * f b ∧
    f (a+b+1) = f a * f b + f (a+1) * f (b+1) := by
  induction b with
  | zero => rw [Nat.add_zero, z, o] <;> grind only
  | succ b ih =>
    change f (a+b+1) = f a * (f (b+2) - f (b+1)) + f (a+1)*f (b+1) ∧
      f (a+b+2) = f a * f (b+1) + f (a+1)*f (b+2)
    rw [r b, r (a+b)]
    grind only

/-- The first-order part of the (j+1)-st power of a scalar return.
Keeping the scalar s explicit handles a return to either sign. -/
theorem first_order
    (f : Nat → Int) (z : f 0 = 0) (o : f 1 = 1)
    (r : ∀ x, f (x+2) = f x + f (x+1))
    {a : Nat} {d s u v : Int} (hx : f a = d*u) (hy : f (a+1) = s+d*v)
    (j : Nat) : ∃ x y : Int,
    f (a*(j+1)) = d * (((j:Int)+1)*s^j*u + d*x) ∧
    f (a*(j+1)+1) = s^(j+1) + d * (((j:Int)+1)*s^j*v + d*y) := by
  induction j with
  | zero =>
    refine ⟨0,0,?_⟩
    rw [Nat.mul_one, Int.pow_zero, Int.pow_one, Int.natCast_zero]
    grind only
  | succ j ih =>
    obtain ⟨x,y,hu,hv⟩ := ih
    let X := ((j:Int)+1)*s^j*u + d*x
    let Y := ((j:Int)+1)*s^j*v + d*y
    refine ⟨s*x + X*(v-u) + Y*u, s*y + X*u + Y*v, ?_⟩
    have e := product_pair f z o r (a*(j+1)) a
    rw [Nat.mul_succ a (j+1), e.1, e.2, hu, hv, hx, hy, Int.natCast_succ,
        Int.pow_succ s (j+1), Int.pow_succ s j]
    unfold X Y
    constructor <;> grind only

theorem power_step
    (f : Nat → Int) (z : f 0 = 0) (o : f 1 = 1)
    (r : ∀ x, f (x+2) = f x + f (x+1))
    {a p : Nat} {d s : Int} (hx : d ∣ f a) (hy : d ∣ f (a+1) - s)
    (hp : 0 < p) (hd : (p:Int) ∣ d) :
    d*(p:Int) ∣ f (a*p) ∧ d*(p:Int) ∣ f (a*p+1) - s^p := by
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  obtain ⟨b,hb⟩ := hd
  cases p with
  | zero => omega
  | succ j =>
    obtain ⟨x,y,fx,fy⟩ := first_order f z o r hu
      (show f (a+1) = s+d*v by omega) j
    constructor
    · refine ⟨s^j*u + b*x,?_⟩
      rw [fx,hb,Int.natCast_succ]
      grind only
    · refine ⟨s^j*v + b*y,?_⟩
      rw [fy,hb,Int.natCast_succ]
      grind only

theorem scalar_multiple
    (f : Nat → Int) (z : f 0 = 0) (o : f 1 = 1)
    (r : ∀ x, f (x+2) = f x + f (x+1))
    {a : Nat} {d s : Int} (hx : d ∣ f a) (hy : d ∣ f (a+1)-s)
    (t : Nat) : d ∣ f (a*t) ∧ d ∣ f (a*t+1) - s^t := by
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  cases t with
  | zero =>
    rw [Nat.mul_zero,z,o,Int.pow_zero,Int.sub_self]
    exact ⟨Int.dvd_zero _,Int.dvd_zero _⟩
  | succ j =>
    obtain ⟨x,y,fx,fy⟩ := first_order f z o r hu
      (show f (a+1) = s+d*v by omega) j
    rw [fx,fy]
    exact ⟨Int.dvd_mul_right _ _, ⟨((j:Int)+1)*s^j*v + d*y,by omega⟩⟩

theorem lift_scalar
    (f : Nat → Int) (z : f 0 = 0) (o : f 1 = 1)
    (r : ∀ x, f (x+2) = f x + f (x+1))
    {a p : Nat} {s : Int} (hp : 0 < p) (hx : (p:Int) ∣ f a)
    (hy : (p:Int) ∣ f (a+1)-s) (k t : Nat) (ht : p^k ∣ t) :
    (p:Int)^(k+1) ∣ f (a*t) ∧ (p:Int)^(k+1) ∣ f (a*t+1) - s^t := by
  induction k generalizing t with
  | zero =>
    rw [Int.pow_one]
    exact scalar_multiple f z o r hx hy t
  | succ k ih =>
    obtain ⟨u,hu⟩ := ht
    let b := p^k*u
    have et : t = b*p := by
      rw [hu, Nat.pow_succ]
      unfold b
      grind only
    obtain ⟨x,y⟩ := ih b ⟨u,rfl⟩
    have dv : (p:Int) ∣ (p:Int)^(k+1) := by
      rw [Int.pow_succ]; exact Int.dvd_mul_left _ _
    have next := power_step f z o r x y hp dv
    rw [et, ← Nat.mul_assoc, Int.pow_mul, Int.pow_succ _ (k+1)]
    exact next

theorem forward_shift
    (f : Nat → Int) (z : f 0 = 0) (o : f 1 = 1)
    (r : ∀ x, f (x+2) = f x + f (x+1))
    {d : Int} {m : Nat} (h : d ∣ f m)
    (g : d ∣ f (m+1)-1) (b : Nat) : d ∣ f (m+b) - f b := by
  have t := (product_pair f z o r m b).1
  rw [show f (m+b)-f b = f m*(f (b+1)-f b) + (f (m+1)-1)*f b by grind only]
  exact Int.dvd_add (Int.dvd_mul_of_dvd_left h) (Int.dvd_mul_of_dvd_left g)

theorem determinant
    (f : Nat → Int) (z : f 0 = 0) (o : f 1 = 1)
    (r : ∀ x, f (x+2) = f x + f (x+1))
    (a t : Nat) :
    (-1 : Int)^t * f a = f (a+t)*f (t+1) - f (a+t+1)*f t := by
  induction t with
  | zero => rw [Nat.add_zero, z, o, Int.pow_zero]; grind only
  | succ t ih =>
    change (-1:Int)^(t+1) * f a = f (a+t+1)*f (t+2) - f (a+t+2)*f (t+1)
    rw [Int.pow_succ, r t, r (a+t)]
    grind only

/-- Running the recurrence backwards works even for t = 1.
The difference f (t+1) - 2 f t equals -f (t-2) when t ≥ 2. -/
theorem backward_shift
    (f : Nat → Int) (z : f 0 = 0) (o : f 1 = 1)
    (r : ∀ x, f (x+2) = f x + f (x+1))
    {d : Int} {m t : Nat} (h : d ∣ f (m+t))
    (g : d ∣ f (m+t+1)-(-1:Int)^t) :
    d ∣ f (m+2) - (f (t+1)-2*f t) := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := g
  have det := determinant f z o r (m+2) t
  rw [show m+2+t = m+t+2 by omega, show m+t+2+1 = m+t+1+2 by omega,
      r (m+t+1), show m+t+1+1 = m+t+2 from rfl, r (m+t), hx,
      show f (m+t+1) = (-1:Int)^t + d*y by omega] at det
  have sq : (-1:Int)^t * (-1:Int)^t = 1 := by
    clear hx hy det
    induction t with
    | zero => decide
    | succ i ih => rw [Int.pow_succ]; grind only
  refine ⟨(-1:Int)^t * ((x+y)*f (t+1) - (x+2*y)*f t), ?_⟩
  calc
    _ = (-1:Int)^t * ((-1:Int)^t * f (m+2)) -
          ((-1:Int)^t * (-1:Int)^t) * (f (t+1)-2*f t) := by
            rw [← Int.mul_assoc, sq, Int.one_mul, Int.one_mul]
    _ = _ := by rw [det]; grind only

/-- A single congruence for the cofactor t works modulo the whole power.
When p = 5, 4 ∣ t is necessary and sufficient. -/
theorem at_five
    (f : Nat → Int) (z : f 0 = 0) (o : f 1 = 1)
    (r : ∀ x, f (x+2) = f x + f (x+1))
    (base : (5:Int) ∣ f 20 ∧ (5:Int) ∣ f 21 - 1)
    (k t : Nat) (ht : 5^k ∣ t) (h : 4 ∣ t) :
    (5:Int)^(k+1) ∣ f (5*t+2) - 1 := by
  obtain ⟨u,rfl⟩ := h
  have du := ((by decide : Nat.Coprime 5 4).pow_left k).dvd_of_dvd_mul_left ht
  obtain ⟨x,y⟩ := lift_scalar f z o r (by decide : 0 < 5) base.1 base.2 k u du
  rw [Int.one_pow] at y
  rw [show 5*(4*u) = 20*u by omega, r (20*u),
      show f (20*u)+f (20*u+1)-1 = f (20*u)+(f (20*u+1)-1) by omega]
  exact Int.dvd_add x y

theorem at_split
    (f : Nat → Int) (z : f 0 = 0) (o : f 1 = 1)
    (r : ∀ x, f (x+2) = f x + f (x+1))
    {p k t : Nat} (hp : 0 < p)
    (base : (p:Int) ∣ f (p-1) ∧ (p:Int) ∣ f (p-1+1)-1) (ht : p^k ∣ t) :
    (p:Int)^(k+1) ∣ f (p*t+2) - f (t+2) := by
  obtain ⟨x,y⟩ := lift_scalar f z o r hp base.1 base.2 k t ht
  rw [Int.one_pow] at y
  have e : p*t+2 = (p-1)*t+(t+2) := by
    have h := Nat.sub_add_cancel hp
    grind only
  rw [e]
  exact forward_shift f z o r x y _

theorem at_inert
    (f : Nat → Int) (z : f 0 = 0) (o : f 1 = 1)
    (r : ∀ x, f (x+2) = f x + f (x+1))
    {p k t : Nat} (hp : 0 < p)
    (base : (p:Int) ∣ f (p+1) ∧ (p:Int) ∣ f (p+1+1)-(-1)) (ht : p^k ∣ t) :
    (p:Int)^(k+1) ∣ f (p*t+2) - (f (t+1)-2*f t) := by
  obtain ⟨x,y⟩ := lift_scalar f z o r hp base.1 base.2 k t ht
  rw [Nat.succ_mul] at x y
  exact backward_shift f z o r x y

theorem base_five
    (f : Nat → Int) (z : f 0 = 0) (o : f 1 = 1)
    (r : ∀ x, f (x+2) = f x + f (x+1)) : (5:Int) ∣ f 20 ∧ (5:Int) ∣ f 21 - 1 := by
  have h₂ : f 2 = 1 := by rw [r 0, z, o]; decide
  have h₃ : f 3 = 2 := by rw [r 1, o, h₂]; decide
  have h₄ : f 4 = 3 := by rw [r 2, h₂, h₃]; decide
  have h₅ : f 5 = 5 := by rw [r 3, h₃, h₄]; decide
  have h₆ : f 6 = 8 := by rw [r 4, h₄, h₅]; decide
  have u := product_pair f z o r 5 5
  change f 10 = f 5 * (f 6 - f 5) + f 6 * f 5 ∧ f 11 = f 5 * f 5 + f 6 * f 6 at u
  rw [h₅,h₆] at u
  have v := product_pair f z o r 10 10
  change f 20 = f 10 * (f 11 - f 10) + f 11 * f 10 ∧ f 21 = f 10 * f 10 + f 11 * f 11 at v
  rw [v.1,v.2,u.1,u.2]
  decide

/-- The two residue classes of the prime give different directions
for the shift. The prime power, including p = 2, is kept intact. -/
theorem test_power
    (f : Nat → Int) (z : f 0 = 0) (o : f 1 = 1)
    (r : ∀ x, f (x+2) = f x + f (x+1))
    {p k t : Nat} (hp : 0 < p)
    (base : p ≠ 5 →
      if p%5 = 1 ∨ p%5 = 4 then (p:Int) ∣ f (p-1) ∧ (p:Int) ∣ f (p-1+1)-1
      else (p:Int) ∣ f (p+1) ∧ (p:Int) ∣ f (p+1+1)-(-1))
    (ht : p^k ∣ t)
    (test : if p = 5 then 4 ∣ t
      else if p%5 = 1 ∨ p%5 = 4 then (p:Int)^(k+1) ∣ f (t+2)-1
      else (p:Int)^(k+1) ∣ f (t+1)-2*f t-1) :
    (p:Int)^(k+1) ∣ f (p*t+2)-1 := by
  by_cases h5 : p = 5
  · subst p
    rw [if_pos rfl] at test
    exact at_five f z o r (base_five f z o r) k t ht test
  have h := base h5
  rw [if_neg h5] at test
  by_cases e : p%5 = 1 ∨ p%5 = 4
  · rw [if_pos e] at test h
    have sum := Int.dvd_add (at_split f z o r hp h ht) test
    rw [show f (p*t+2)-f (t+2)+(f (t+2)-1) = f (p*t+2)-1 by omega] at sum
    exact sum
  · rw [if_neg e] at test h
    have sum := Int.dvd_add (at_inert f z o r hp h ht) test
    rw [show f (p*t+2)-(f (t+1)-2*f t)+(f (t+1)-2*f t-1) = f (p*t+2)-1 by omega] at sum
    exact sum

theorem fib_rec (n : Nat) :
    (fib (n+2) : Int) = (fib n : Int) + (fib (n+1) : Int) := by
  rw [Nat.fib_add_two, Int.natCast_add] <;> omega

theorem sum_shift (m : Nat) :
    ((∑ i ∈ Finset.Icc 1 m, fib i : Nat) : Int) = (fib (m+2):Int)-1 := by
  induction m with
  | zero => simp [Nat.fib_add_two]
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m+1), Int.natCast_add, ih,
        fib_rec (m+1), show m+1+1 = m+2 from rfl] <;> omega

theorem main : H1 → H2 → type_of% @OMA.S_three_consecutive_integral_fibonacci_means.main := by
  intro primes window
  obtain ⟨n,hn,tests⟩ := window
  have all_means : ∀ m : Nat, n ≤ m → m ≤ n+2 → HasIntegralFibonacciMean m := by
    intro m lo hi
    refine ⟨by omega, ?_⟩
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p j hp hd
    cases j with
    | zero =>
      rw [Nat.pow_zero]
      exact Nat.one_dvd _
    | succ k =>
      obtain ⟨u,hu⟩ := hd
      let t := p^k*u
      have em : m = p*t := by
        unfold t
        rw [hu, Nat.pow_succ, Nat.mul_comm (p^k) p, Nat.mul_assoc]
      have div : p^k ∣ t := ⟨u,rfl⟩
      have small := tests p k t hp div (by omega) (by omega)
      apply Int.natCast_dvd_natCast.mp
      rw [Int.natCast_pow, sum_shift, em]
      exact test_power (fun i => (fib i : Int)) (by simp) (by simp) fib_rec
        hp.pos (primes p hp) div small
  exact ⟨n, hn, all_means n (by omega) (by omega),
    all_means (n+1) (by omega) (by omega), all_means (n+2) (by omega) (by omega)⟩

end OMA.R_three_consecutive_integral_fibonacci_means_R1
