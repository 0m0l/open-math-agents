import OMAStatements.S_oeis_a234451

-- Reduction oeis-a234451.R2 of A234451: Number of ways to write n = k + m with k > 0 and m > 0 such that 2^(phi(k)/2 + phi(m)/6) + 3 is prime, where phi(.) is Euler's tot
-- Credit: @minimumnz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a234451_R2

open Finset

lemma product_bounds (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    (S.card+1).factorial ≤ ∏ p ∈ S, p ∧
    (S.Nonempty → 3*(∏ p ∈ S, p)^2 ≤ (16*S.card-4)*(∏ p ∈ S, (p-1))^2) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert p S top ih =>
    have hp := hS p (mem_insert_self _ _)
    have hp2 := hp.two_le
    have hn : p ∉ S := fun h => (lt_irrefl p) (top _ h)
    have sub : ∀ q ∈ S, Nat.Prime q := fun q h => hS _ (mem_insert_of_mem h)
    obtain ⟨hf,hr⟩ := ih sub
    have count : 2*S.card+1 ≤ p := by
      let f : ℕ → ℕ := fun q => (q-1)/2
      have evenOdd (q : ℕ) (hq : q ∈ S) : q=2 ∨ q%2=1 :=
        (sub q hq).eq_two_or_odd
      have le : S.card ≤ (range ((p-1)/2)).card := by
        apply card_le_card_of_injOn f
        · intro q hq
          apply mem_range.mpr
          have hlt := top q hq
          have odd := hp.eq_two_or_odd
          have hq2 := (sub q hq).two_le
          unfold f
          omega
        intro q hq r hr heq
        unfold f at heq
        have eq1 := evenOdd q hq
        have eq2 := evenOdd r hr
        have hq2 := (sub q hq).two_le
        have hr2 := (sub r hr).two_le
        omega
      rw [card_range] at le
      omega
    rw [card_insert_of_notMem hn,prod_insert hn,prod_insert hn]
    constructor
    · rw [Nat.factorial_succ]
      exact Nat.mul_le_mul (by omega) hf
    intro _
    by_cases h : S.Nonempty
    · have pos := Finset.card_pos.mpr h
      have key : (16*S.card-4)*p^2 ≤ (16*(S.card+1)-4)*(p-1)^2 := by
        have h0 : 16*S.card-4+4=16*S.card := by omega
        have h1 : 16*(S.card+1)-4 = (16*S.card-4)+16 := by omega
        rw [h1]
        have hf' : 16*S.card-4 ≤ 8*(p-1)-4 := by omega
        have hp' : 4 ≤ 8*(p-1) := by omega
        have a := Nat.mul_le_mul_right (2*(p-1)+1) hf'
        have ha : 8*(p-1)-4 + 4 = 8*(p-1) := by omega
        have hb : p = (p-1)+1 := by omega
        generalize p-1 = x at *
        rw [hb]
        nlinarith
      rw [mul_pow,mul_pow]
      calc
        _ = 3*(∏ q ∈ S, q)^2*p^2 := by ring
        _ ≤ (16*S.card-4)*(∏ q ∈ S, (q-1))^2*p^2 := Nat.mul_le_mul_right _ (hr h)
        _ = (16*S.card-4)*p^2*(∏ q ∈ S, (q-1))^2 := by ring
        _ ≤ _ := by rw [←mul_assoc]; exact Nat.mul_le_mul_right _ key
    · rw [not_nonempty_iff_eq_empty.mp h]
      simp
      have h : p ≤ 2*(p-1) := by omega
      nlinarith [Nat.pow_le_pow_left h 2]

open Finset

lemma totient_bound (x k : ℕ) (hx : 0 < x) (hk : 1 ≤ k) (h : x < (k+2).factorial) :
    3*x^2 ≤ (16*k-4)*x.totient^2 := by
  by_cases he : x=1
  · subst x;simp;omega
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd he
  have hn : x.primeFactors.Nonempty := ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hpd,hx.ne'⟩⟩
  obtain ⟨hf,hr⟩ := product_bounds x.primeFactors (fun _ hh => Nat.prime_of_mem_primeFactors hh)
  have card : x.primeFactors.card ≤ k := by
    have hi := Nat.le_of_dvd hx (Nat.prod_primeFactors_dvd x)
    by_contra! hc
    exact (not_le_of_gt h) ((Nat.factorial_le (by omega : k+2 ≤ x.primeFactors.card+1)).trans
      (hf.trans hi))
  let B := ∏ q ∈ x.primeFactors, (q-1)
  have pos : 0 < B := prod_pos fun q hq => by
    have := (Nat.prime_of_mem_primeFactors hq).two_le;omega
  apply (Nat.mul_le_mul_right_iff (pow_pos pos 2)).mp
  calc
    _ = 3*(x*B)^2 := by ring
    _ = 3*(x.totient*∏ q ∈ x.primeFactors, q)^2 := by rw [Nat.totient_mul_prod_primeFactors]
    _ = (3*(∏ q ∈ x.primeFactors, q)^2)*x.totient^2 := by ring
    _ ≤ (16*x.primeFactors.card-4)*B^2*x.totient^2 := Nat.mul_le_mul_right _ (hr hn)
    _ ≤ (16*k-4)*B^2*x.totient^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ = _ := by ring

lemma combine {x y c d A : ℕ} (h : 3*x^2 ≤ A*c^2) (g : 3*y^2 ≤ A*d^2) :
    3*(x+y)^2 ≤ A*(c+d)^2 := by
  have t : 3*x*y ≤ A*c*d := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    convert Nat.mul_le_mul h g using 1 <;> ring
  nlinarith

lemma price {n x y e k : ℕ} (hx : 0 < x) (hy : 0 < y) (he : x+y=n)
    (hp : 3*x.totient+y.totient=6*e) (hk : 1 ≤ k) (h : n < (k+2).factorial) :
    2*e < n ∧ n^2 ≤ 12*(16*k-4)*e^2 := by
  have hu := combine (totient_bound x k hx hk (by omega)) (totient_bound y k hy hk (by omega))
  rw [he] at hu
  have hl := Nat.mul_le_mul_left (16*k-4)
    (Nat.pow_le_pow_left (by omega : x.totient+y.totient ≤ 6*e) 2)
  constructor
  · have := Nat.totient_le x
    have := Nat.totient_le y
    omega
  · nlinarith

lemma big (n : ℕ) : n < (n+1+2).factorial :=
  lt_trans (by omega : n < n+1+2) (Nat.lt_factorial_self (by omega))

open Finset
open scoped Pointwise

/-- A quantitative gap constraint. For each k the factorial threshold permits
all upper endpoints u below it, as long as the square inequality holds. -/
def H1 : Prop := ∀ L k u : ℕ, 4 ≤ L → 1 ≤ k → 5 ≤ u →
    3*(16*k-4)*L^2 ≤ u^2 → 2*u+1 < (k+2).factorial →
    ∃ e ∈ Ioc L u, (2^e+3).Prime

/-- Cover the strip between every pair of consecutive prime-producing
exponents by sumsets of totient fibers, using only exponents up to i. -/
def H2 : Prop := ∀ i j : ℕ, 4 ≤ i → i < j → (2^i+3).Prime → (2^j+3).Prime →
    (∀ e ∈ Ioo i j, ¬(2^e+3).Prime) →
    ∀ n ∈ Ioc (2*i) (2*j), 9 < n → ∀ k : ℕ, 1 ≤ k → n < (k+2).factorial →
      ∃ e ∈ Icc 1 i, n^2 ≤ 12*(16*k-4)*e^2 ∧ (2^e+3).Prime ∧
      ∃ t ∈ Ico 1 (2*e), n ∈
        ((Ico 1 n).filter fun x => Nat.totient x = t) +
        ((Ico 1 n).filter fun y => Nat.totient y = 6*e-3*t)

theorem necessary (h : type_of% @OMA.S_oeis_a234451.main) : H1 ∧ H2 := by
  constructor
  · intro L k u _ hk hu hs hf
    obtain ⟨x,y,e,hx,hy,he,hp,hq⟩ := h (2*u+1) (by omega)
    obtain ⟨hup,hlo⟩ := price hx hy he hp hk hf
    refine ⟨e,mem_Ioc.mpr ⟨?_,by omega⟩,hq⟩
    by_contra! le
    have hh := Nat.mul_le_mul_left (12*(16*k-4)) (Nat.pow_le_pow_left le 2)
    nlinarith
  · intro i j _ _ _ _ gap n hn h9 k hk hf
    obtain ⟨x,y,e,hx,hy,he,hp,hq⟩ := h n h9
    obtain ⟨hup,hlo⟩ := price hx hy he hp hk hf
    obtain ⟨_,hu⟩ := mem_Ioc.mp hn
    have ht := Nat.totient_pos.mpr hx
    have hv := Nat.totient_pos.mpr hy
    have hi : e ≤ i := by
      by_contra! gt
      exact gap e (mem_Ioo.mpr ⟨gt,by omega⟩) hq
    refine ⟨e,mem_Icc.mpr ⟨by omega,hi⟩,hlo,hq,x.totient,mem_Ico.mpr ⟨ht,by omega⟩,?_⟩
    exact mem_add.mpr ⟨x,mem_filter.mpr ⟨mem_Ico.mpr ⟨hx,by omega⟩,rfl⟩,
      y,mem_filter.mpr ⟨mem_Ico.mpr ⟨hy,by omega⟩,by omega⟩,he⟩

lemma next_exp (h : H1) (L : ℕ) (hl : 4 ≤ L) :
    ∃ e : ℕ, L < e ∧ (2^e+3).Prime := by
  let k := 48*L^2+10
  have hk : 10 ≤ k := by unfold k;omega
  have hs : 3*(16*k-4)*L^2 ≤ k^2 := calc
    _ ≤ 3*(16*k)*L^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    _ = k*(48*L^2) := by ring
    _ ≤ k^2 := by rw [sq k]; exact Nat.mul_le_mul_left k (show 48*L^2 ≤ k by unfold k;omega)
  have hf : 2*k+1 < (k+2).factorial := by
    rw [Nat.factorial_succ]
    nlinarith [Nat.lt_factorial_self (by omega : 3 ≤ k+1)]
  obtain ⟨e,he,hp⟩ := h L k k hl (by omega) (by omega) hs hf
  exact ⟨e,(mem_Ioc.mp he).1,hp⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a234451.main := by
  intro h₁ h₂ n hn
  let S := (range n).filter fun i => 2*i < n ∧ (2^i+3).Prime
  have h4 : 4 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,by decide⟩
  let i := S.max' ⟨4,h4⟩
  have hi : 4 ≤ i := le_max' S _ h4
  obtain ⟨_,hlo,hp⟩ := mem_filter.mp (max'_mem S ⟨4,h4⟩)
  change 2*i < n at hlo
  have ex := next_exp h₁ i hi
  let j := Nat.find ex
  obtain ⟨hij,hq⟩ := Nat.find_spec ex
  have up : n ≤ 2*j := by
    by_contra! lt
    have hj : j ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),lt,hq⟩
    exact (not_le_of_gt hij) (le_max' S j hj)
  have gap (e : ℕ) (he : e ∈ Ioo i j) (hp : (2^e+3).Prime) : False :=
    Nat.find_min ex (mem_Ioo.mp he).2 ⟨(mem_Ioo.mp he).1,hp⟩
  obtain ⟨e,_,_,hprime,t,ht,hmem⟩ :=
    h₂ i j hi hij hp hq gap n (mem_Ioc.mpr ⟨hlo,up⟩) hn (n+1) (by omega) (big n)
  obtain ⟨x,hx,y,hy,he⟩ := mem_add.mp hmem
  obtain ⟨hxx,hxt⟩ := mem_filter.mp hx
  obtain ⟨hyy,hyt⟩ := mem_filter.mp hy
  have := (mem_Ico.mp ht).2
  exact ⟨x,y,e,(mem_Ico.mp hxx).1,(mem_Ico.mp hyy).1,he,by omega,hprime⟩

end OMA.R_oeis_a234451_R2
