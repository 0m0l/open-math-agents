import OMAReductions.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R1

-- Reduction OeisA215926.conjecture_1.R1.H1.R1.H2.R1.H2.R1 of step OeisA215926.conjecture_1.R1.H1.R1.H2.R1.H2
-- Credit: @connoranderson

/-!
# A finite domain for each prime count

For an odd almost-perfect number n with k distinct primes, bound
n by (8(k+1))^(4^k). The proof approximates the divisor ratio
by a product with an odd numerator. At threshold T, use 1 for primes
above T, p/(p-1) for powers above T with smaller prime, and the exact
ratio for the rest. Choosing T from the 2k entries p and p^e controls
the denominator and the two relative errors simultaneously.

For the square case the Jacobi symbol at 2 shows that every divisor
of the divisor sum is 1 or 7 modulo 8. Thus a power of 3 with positive
exponent below 12 is impossible as an exact factor. Separate the two
branches and their initial finite ranges. The two tails still require
arguments valid for arbitrarily large k.
-/
namespace OMA.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R1_H2_R1

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

/- Put a threshold on the primes and the full powers, counting both with
multiplicity. Raise the threshold when a new item enters. -/
lemma choose_scale (C j : ℕ) (s : List ℕ) (hlen : s.length = j)
    (P : ℕ) (hp : 0 < P) (f : ℕ → ℕ → ℕ)
    (hf : ∀ T z, f T z = if 0 < z ∧ z ≤ T then z else 1) :
    ∃ B, 0 < B ∧ C*B ≤ (C*P)^(2^j) ∧ P*(s.map (f (C*B))).prod ≤ B := by
  induction j generalizing s P with
  | zero =>
    have he : s = [] := List.length_eq_zero_iff.mp hlen
    exact ⟨P,hp,by simp,by simp [he]⟩
  | succ j ih =>
    by_cases he : ∃ z ∈ s, 0 < z ∧ z ≤ C*P
    · obtain ⟨z,hz,h0,hu⟩ := he
      obtain ⟨B,hb,hmax,hw⟩ :=
        ih (s.erase z) (by rw [List.length_erase_of_mem hz,hlen]; rfl) (P*z) (Nat.mul_pos hp h0)
      refine ⟨B,hb,hmax.trans ?_,?_⟩
      · rw [pow_succ',pow_mul]
        apply Nat.pow_le_pow_left
        rw [← mul_assoc,sq]
        exact Nat.mul_le_mul_left _ hu
      rw [((List.perm_cons_erase hz).map (f (C*B))).prod_eq,List.map_cons,List.prod_cons,← mul_assoc]
      have hle : f (C*B) z ≤ z := by rw [hf]; split <;> omega
      exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left P hle)).trans hw
    · have hunit : (s.map (f (C*P))).prod = 1 := by
        apply List.prod_eq_one
        intro x hx
        obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
        rw [hf,if_neg (fun h => he ⟨z,hz,h⟩)]
      exact ⟨P,hp,Nat.le_self_pow (by positivity) _,by simp [hunit]⟩

lemma accumulate {a b x y L i : ℕ} (hL : 0 < L) (hi : i ≤ L)
    (h : a*(2*L) ≤ b*(2*L+1)) (g : x*L ≤ y*(L+i)) :
    a*x*L ≤ b*y*(L+(i+1)) := by
  have hstep : (2*L+1)*(L+i) ≤ (2*L)*(L+(i+1)) := by nlinarith
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 2*L)
  calc
    _ = (a*(2*L))*(x*L) := by ring
    _ ≤ (b*(2*L+1))*(y*(L+i)) := Nat.mul_le_mul h g
    _ = b*y*((2*L+1)*(L+i)) := by ring
    _ ≤ b*y*((2*L)*(L+(i+1))) := Nat.mul_le_mul_left _ hstep
    _ = _ := by ring

lemma combine_bounds {a b c d x y z w L i : ℕ} (hL : 0 < L) (hi : i ≤ L)
    (h : a*b*(2*L) ≤ c*d*(2*L+1)) (g : x*y*L ≤ z*w*(L+i)) :
    a*x*(b*y)*L ≤ c*z*(d*w)*(L+(i+1)) := by
  rw [show a*x*(b*y) = a*b*(x*y) by ring, show c*z*(d*w) = c*d*(z*w) by ring]
  exact accumulate hL hi h g

lemma near_atom {p a x : ℕ} (hp : p.Prime) (h3 : 3 ≤ p)
    (ho : Odd a) (ha : a*(p-1)+1=p*x) (hx : 0 < x) (T : ℕ)
    (f : ℕ → ℕ → ℕ) (hf : ∀ T z, f T z = if 0 < z ∧ z ≤ T then z else 1) :
    ∃ A D : ℕ, Odd A ∧ D ≤ f T p * f T x ∧
      a*D*T ≤ A*x*(T+1) ∧ A*x*T ≤ a*D*(T+1) := by
  have small_pos (t z : ℕ) : 0 < f t z := by rw [hf]; split <;> omega
  by_cases he : x ≤ T
  · refine ⟨a,x,ho,?_,?_,?_⟩
    · rw [show f T x = x by rw [hf,if_pos ⟨hx,he⟩]]
      exact Nat.le_mul_of_pos_left _ (small_pos T p)
    all_goals exact Nat.mul_le_mul_left _ (Nat.le_succ _)
  by_cases h : p ≤ T
  · refine ⟨p,p-1,hp.odd_of_ne_two (by omega),?_,?_,?_⟩
    · rw [show f T p = p by rw [hf,if_pos ⟨hp.pos,h⟩]]
      exact (Nat.sub_le p 1).trans (Nat.le_mul_of_pos_right p (small_pos _ _))
    · rw [← ha]
      exact Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
    · have hbig := Nat.le_mul_of_pos_left x hp.pos
      rw [← ha] at hbig ⊢
      rw [add_mul, one_mul, mul_add, mul_one]
      omega
  · refine ⟨1,1,by exact ⟨0,rfl⟩,Nat.mul_pos (small_pos _ _) (small_pos _ _),?_,?_⟩
    · simp only [one_mul,mul_one]
      have heq : a * (p-1) + 1 = (p-1) * x + x := by
        rw [ha,← Nat.succ_mul, show (p-1).succ = p by omega]
      have hh : x ≤ a := by
        apply Nat.le_of_mul_le_mul_right _ (show 0 < p-1 by omega)
        rw [Nat.mul_comm x]
        omega
      obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hh
      rw [hd,add_mul,Nat.mul_comm x] at heq
      rw [hd,add_mul,mul_add,mul_one]
      have := Nat.mul_le_mul_left d (show T ≤ p-1 by omega)
      omega
    · simp only [one_mul,mul_one]
      refine Nat.mul_le_mul ?_ (Nat.le_succ _)
      apply Nat.le_of_mul_le_mul_right _ (show 0 < p-1 by omega)
      rw [Nat.mul_comm x, Nat.sub_mul,Nat.one_mul]
      omega

/- A rational product with odd numerator. Both relative errors are bounded. -/
lemma approximate (u : Finset ℕ) (a x : ℕ → ℕ) (g : ℕ → ℕ → ℕ)
    (hg : ∀ T z, g T z = if 0 < z ∧ z ≤ T then z else 1)
    (hall : ∀ p ∈ u, p.Prime ∧ 3 ≤ p ∧ a p * (p-1)+1 = p*x p ∧ 0 < x p)
    (ho : Odd (∏ p ∈ u, a p)) :
    ∃ s : List ℕ, s.length = 2*u.card ∧ ∀ L : ℕ, 0 < L → u.card ≤ L →
      ∃ A D : ℕ, Odd A ∧ D ≤ (s.map (g (2*L))).prod ∧
        (∏ p ∈ u, a p)*D*L ≤ A*(∏ p ∈ u, x p)*(L+u.card) ∧
        A*(∏ p ∈ u, x p)*L ≤ (∏ p ∈ u, a p)*D*(L+u.card) := by
  induction u using Finset.induction_on with
  | empty =>
    refine ⟨[],by simp,fun L _ _ => ⟨1,1,by exact ⟨0,rfl⟩,le_refl _,?_,?_⟩⟩ <;> simp
  | @insert p u hpu ih =>
    rw [prod_insert hpu] at ho
    obtain ⟨hp,h3,ha,hx⟩ := hall p (mem_insert_self _ _)
    obtain ⟨s,hs,h⟩ := ih (fun q hq => hall q (mem_insert_of_mem hq)) (ho.of_dvd_nat (dvd_mul_left _ _))
    refine ⟨p :: x p :: s,by simp [hs,hpu];omega,?_⟩
    intro L hL hk
    rw [card_insert_of_notMem hpu] at hk
    obtain ⟨A,D,hA,hD,h₁,h₂⟩ :=
      near_atom hp h3 (ho.of_dvd_nat (dvd_mul_right _ _)) ha hx (2*L) g hg
    obtain ⟨B,E,hB,hE,h₃,h₄⟩ := h L hL (by omega)
    rw [card_insert_of_notMem hpu,prod_insert hpu,prod_insert hpu]
    refine ⟨A*B,D*E,hA.mul hB,?_,combine_bounds hL (by omega) h₁ h₃,
      combine_bounds hL (by omega) h₂ h₄⟩
    simp only [List.map_cons,List.prod_cons,← mul_assoc]
    exact Nat.mul_le_mul hD hE

theorem forced_bound {a n A D k L : ℕ}
    (hh : a+1 = 2*n) (ho : Odd A) (hL : 4*k*D < L)
    (h : a*D*L ≤ A*n*(L+k)) (g : A*n*L ≤ a*D*(L+k)) : n ≤ 2*D := by
  by_contra! hn
  have hn' : 0 < n := by omega
  have hl : 0 < L := by omega
  have he := Nat.mul_lt_mul_of_pos_right hL hn'
  rcases lt_or_gt_of_ne (show A ≠ 2*D by rw [Nat.odd_iff] at ho; omega) with hA|hA
  · have h₀ := Nat.mul_le_mul_right (n*(L+k)) (show A+1 ≤ 2*D from hA)
    have h₁ := Nat.mul_lt_mul_of_pos_right hn hl
    have h₂ := congrArg (· * (D*L)) hh
    nlinarith only [h,h₀,h₁,h₂,he,Nat.zero_le (n*k)]
  · have h₀ := Nat.mul_le_mul_right (n*L) (show 2*D+1 ≤ A from hA)
    have h₂ := congrArg (· * (D*(L+k))) hh
    nlinarith only [g,h₀,h₂,he,Nat.zero_le (D*(L+k)),Nat.zero_le (k*D*n)]

theorem explicit_bound {n : ℕ} (ho : Odd n) (h : 1 + σ 1 n = 2*n) :
    n ≤ (8*(n.primeFactors.card+1)) ^ (4 ^ n.primeFactors.card) := by
  have hn : n ≠ 0 := by rintro rfl; simp at ho
  let a := fun p : ℕ => ∑ i ∈ range (n.factorization p + 1), p ^ i
  let x := fun p : ℕ => p ^ n.factorization p
  let g := fun T z : ℕ => if 0 < z ∧ z ≤ T then z else 1
  have hprod : (∏ p ∈ n.primeFactors, a p) = σ 1 n := by
    rw [sigma_one_apply, Nat.sum_divisors hn]
  have hden : (∏ p ∈ n.primeFactors, x p) = n :=
    (Nat.prod_primeFactors_pow_factorization hn).symm
  have hall (p) (hp : p ∈ n.primeFactors) :
      p.Prime ∧ 3 ≤ p ∧ a p * (p-1)+1 = p*x p ∧ 0 < x p := by
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpo := Nat.odd_iff.mp (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp))
    have := hpr.two_le
    refine ⟨hpr,by omega,?_,pow_pos hpr.pos _⟩
    unfold a x
    rw [Nat.geomSum_eq hpr.two_le, Nat.div_mul_cancel (by
      exact Nat.sub_dvd_pow_sub_pow p 1 (n.factorization p + 1) |>.trans (by simp)),
      Nat.sub_add_cancel (pow_pos hpr.pos _),pow_succ']
  obtain ⟨s,hs,hw⟩ := approximate n.primeFactors a x g (fun _ _ => rfl) hall
    (by rw [hprod,Nat.odd_iff];omega)
  rw [hprod,hden] at hw
  generalize n.primeFactors.card = k at hs hw ⊢
  obtain ⟨B,hb,hmax,hs'⟩ := choose_scale (8*(k+1)) (2*k) s hs 1 (by decide) g (fun _ _ => rfl)
  let L := 4*(k+1)*B
  have hL : 0 < L := Nat.mul_pos (by omega) hb
  have hk : k ≤ L := le_trans (by omega : k ≤ 4*(k+1)) (Nat.le_mul_of_pos_right _ hb)
  obtain ⟨A,D,hy,hd,h₁,h₂⟩ := hw L hL hk
  rw [one_mul,show 8*(k+1)*B = 2*L by unfold L; ring] at hs'
  have he := hd.trans hs'
  have hl : 4*k*D < L := by
    unfold L
    nlinarith only [Nat.mul_le_mul_left (4*k) he,hb]
  rw [mul_one,pow_mul (2:ℕ) 2 k] at hmax
  have hbnd := forced_bound ((Nat.add_comm _ _).trans h) hy hl h₁ h₂
  exact hbnd.trans ((Nat.mul_le_mul (show 2 ≤ 8*(k+1) by omega) he).trans hmax)

theorem clean_of_hit {m n : ℕ} (hh : m+1 = 2*n) (hs : IsSquare n)
    (q : ℕ) (hd : q ∣ m) : q%8 = 1 ∨ q%8 = 7 := by
  have ho : Odd m := by
    rw [Nat.odd_iff]
    omega
  have hq := ho.of_dvd_nat hd
  obtain ⟨b,hb⟩ := hs
  have he : m+1 = 2*(b*b) := hh.trans (by rw [hb])
  have he' : (m : ZMod q) + 1 = 2*((b : ZMod q)*b) := by
    simpa using congrArg (fun x : ℕ => (x : ZMod q)) he
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd, zero_add] at he'
  have hsq : IsSquare ((2 : ℤ) : ZMod q) := by
    refine ⟨2*(b : ZMod q),?_⟩
    push_cast
    calc
      (2 : ZMod q) = 2 * 1 := by ring
      _ = _ := by rw [he']; ring
  by_contra hx
  have hj : jacobiSym 2 q = -1 := by
    rw [jacobiSym.at_two hq,ZMod.χ₈_nat_eq_if_mod_eight,if_neg (by have := Nat.odd_iff.mp hq;omega),if_neg hx]
  exact ZMod.nonsquare_of_jacobiSym_eq_neg_one hj hsq

lemma three_power {n : ℕ} (ho : Odd n) (hs : IsSquare n)
    (h : 1 + σ 1 n = 2*n) (h3 : 3 ∣ n) : 3^12 ∣ n := by
  have hn : n ≠ 0 := by rintro rfl; simp at ho
  have hp : Nat.Prime 3 := by decide
  have hm : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,h3,hn⟩
  have hd : (3^(n.factorization 3 + 1) - 1)/2 ∣ σ 1 n := by
    rw [sigma_one_apply, Nat.sum_divisors hn]
    have hv := Finset.dvd_prod_of_mem (fun p => ∑ i ∈ range (n.factorization p + 1), p ^ i) hm
    rw [Nat.geomSum_eq hp.two_le] at hv
    exact hv
  have ht := hp.factorization_pos_of_dvd hn h3
  have he : 12 ≤ n.factorization 3 := by
    by_contra! he
    generalize n.factorization 3 = e at hd ht he
    have bad : ∃ q : ℕ, q ∣ (3^(e+1)-1)/2 ∧ ¬(q%8 = 1 ∨ q%8 = 7) := by
      interval_cases e
      · exact ⟨4,by decide,by decide⟩
      · exact ⟨13,by decide,by decide⟩
      · exact ⟨5,by decide,by decide⟩
      · exact ⟨11,by decide,by decide⟩
      · exact ⟨13,by decide,by decide⟩
      · exact ⟨1093,by decide,by decide⟩
      · exact ⟨5,by decide,by decide⟩
      · exact ⟨13,by decide,by decide⟩
      · exact ⟨11,by decide,by decide⟩
      · exact ⟨88573,by decide,by decide⟩
      · exact ⟨5,by decide,by decide⟩
    obtain ⟨q,hq,hbad⟩ := bad
    exact hbad (clean_of_hit ((Nat.add_comm _ _).trans h) hs q (hq.trans hd))
  exact dvd_trans (pow_dvd_pow 3 he) (Nat.ordProj_dvd n 3)

def H1 : Prop :=
  ∀ k n : ℕ, 5 ≤ k → k ≤ 9 → n ≤ (8*(k+1))^(4^k) →
    Odd n → IsSquare n → n.primeFactors.card = k → ¬3 ∣ n →
    (∀ p : ℕ, p.Prime → p ∣ n → (σ 1 (n / p ^ n.factorization p) + 1) % p = 0) →
    1 + σ 1 n ≠ 2*n

def H2 : Prop :=
  ∀ k n : ℕ, 10 ≤ k → n ≤ (8*(k+1))^(4^k) →
    Odd n → IsSquare n → n.primeFactors.card = k → ¬3 ∣ n →
    (∀ p : ℕ, p.Prime → p ∣ n → (σ 1 (n / p ^ n.factorization p) + 1) % p = 0) →
    1 + σ 1 n ≠ 2*n

def H3 : Prop :=
  ∀ k n : ℕ, 5 ≤ k → k ≤ 6 → n ≤ (8*(k+1))^(4^k) →
    Odd n → IsSquare n → n.primeFactors.card = k → 3^12 ∣ n →
    (∀ p : ℕ, p.Prime → p ∣ n → (σ 1 (n / p ^ n.factorization p) + 1) % p = 0) →
    1 + σ 1 n ≠ 2*n

def H4 : Prop :=
  ∀ k n : ℕ, 7 ≤ k → n ≤ (8*(k+1))^(4^k) →
    Odd n → IsSquare n → n.primeFactors.card = k → 3^12 ∣ n →
    (∀ p : ℕ, p.Prime → p ∣ n → (σ 1 (n / p ^ n.factorization p) + 1) % p = 0) →
    1 + σ 1 n ≠ 2*n

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R1.H2 := by
  intro h₁ h₂ h₃ h₄ n ho hs hk hlocal he
  have hb := explicit_bound ho he
  by_cases h : 3 ∣ n
  · have hpow := three_power ho hs he h
    by_cases hc : n.primeFactors.card ≤ 6
    · exact h₃ _ n hk hc hb ho hs rfl hpow hlocal he
    · exact h₄ _ n (by omega : 7 ≤ n.primeFactors.card) hb ho hs rfl hpow hlocal he
  · by_cases hc : n.primeFactors.card ≤ 9
    · exact h₁ _ n hk hc hb ho hs rfl h hlocal he
    · exact h₂ _ n (by omega : 10 ≤ n.primeFactors.card) hb ho hs rfl h hlocal he

end OMA.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R1_H2_R1
