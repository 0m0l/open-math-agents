import OMAStatements.S_oeis_a334138

-- Reduction oeis-a334138.R1 of A334138: Number of ways to write n as x^4 + y*(2*y+1) + z*(3*z+1), where x is a nonnegative integer, and y and z are integers.
-- Credit: @BlackCatAndWhiteRabbit
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a334138_R1

open OMA.S_oeis_a334138

-- Classical prime case of discriminant -24. For a proof see the Thue
-- argument in proofs/oeis-a262816.R1.H1.lean by @perturbedmuffin and
-- @JeremyDevs (exists_rep_of_chi_eq_one and its auxiliary lemmas).
def H1 : Prop := ∀ p : ℕ, p.Prime → p % 24 ∈ ({1,5,7,11} : Finset ℕ) →
    ∃ a b : ℤ, (p : ℤ) = a^2 + 6*b^2 ∨ (p : ℤ) = 2*a^2 + 3*b^2

-- Sieve problem. Only primes up to the square root need testing.
def H2 : Prop := ∀ n : ℕ, n ≠ 64 → ∃ x : ℕ, x^4 ≤ n ∧
    let m := 24 * (n - x^4) + 5
    ∀ p : ℕ, p.Prime → p^2 ≤ m → p % 24 ∉ ({1,5,7,11} : Finset ℕ) →
      Even (m.factorization p)

lemma compose {u v : ℕ}
    (hu : ∃ a b : ℤ, (u : ℤ) = a^2 + 6*b^2 ∨ (u : ℤ) = 2*a^2 + 3*b^2)
    (hv : ∃ a b : ℤ, (v : ℤ) = a^2 + 6*b^2 ∨ (v : ℤ) = 2*a^2 + 3*b^2) :
    ∃ a b : ℤ, ((u*v : ℕ) : ℤ) = a^2 + 6*b^2 ∨ ((u*v : ℕ) : ℤ) = 2*a^2 + 3*b^2 := by
  push_cast
  obtain ⟨a,b,ha | ha⟩ := hu <;> obtain ⟨c,d,hc | hc⟩ := hv <;> rw [ha,hc]
  · exact ⟨a*c-6*b*d, a*d+b*c, Or.inl (by ring)⟩
  · exact ⟨a*c-3*b*d, a*d+2*b*c, Or.inr (by ring)⟩
  · exact ⟨a*c-3*b*d, b*c+2*a*d, Or.inr (by ring)⟩
  · exact ⟨2*a*c-3*b*d, a*d+b*c, Or.inl (by ring)⟩

set_option maxHeartbeats 1000000 in
lemma residue_cancel (d r : ℕ)
    (h : (d*r) % 24 ∈ ({1,5,7,11} : Finset ℕ))
    (hd : d % 24 ∈ ({1,5,7,11} : Finset ℕ) ∨ ∃ t : ℕ, d = t^2) :
    r % 24 ∈ ({1,5,7,11} : Finset ℕ) := by
  have tab : ∀ a b : Fin 24, (a.val*b.val)%24 ∈ ({1,5,7,11} : Finset ℕ) →
      a.val ∈ ({1,5,7,11,0,4,9,12,16} : Finset ℕ) →
      b.val ∈ ({1,5,7,11} : Finset ℕ) := by decide
  rw [Nat.mul_mod] at h
  apply tab ⟨d%24, Nat.mod_lt _ (by decide)⟩ ⟨r%24, Nat.mod_lt _ (by decide)⟩ h
  change d%24 ∈ ({1,5,7,11,0,4,9,12,16} : Finset ℕ)
  rcases hd with hd | ⟨t,rfl⟩
  · simp only [Finset.mem_insert,Finset.mem_singleton] at *
    tauto
  · have sq : ∀ a : Fin 24, a.val^2 % 24 ∈ ({1,5,7,11,0,4,9,12,16} : Finset ℕ) := by decide
    rw [Nat.pow_mod]
    exact sq ⟨t%24, Nat.mod_lt _ (by decide)⟩

lemma represent (hp : H1) (m : ℕ) (pos : 0 < m)
    (cl : m % 24 ∈ ({1,5,7,11} : Finset ℕ))
    (test : ∀ p : ℕ, p.Prime → p^2 ≤ m → p % 24 ∉ ({1,5,7,11} : Finset ℕ) →
      Even (m.factorization p)) :
    ∃ a b : ℤ, (m : ℤ) = a^2 + 6*b^2 ∨ (m : ℤ) = 2*a^2 + 3*b^2 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases one : m = 1
    · subst m
      exact ⟨1,0,Or.inl (by norm_num)⟩
    by_cases prime : m.Prime
    · exact hp m prime cl
    let p := m.minFac
    have pp : p.Prime := Nat.minFac_prime one
    have dv : p ∣ m := Nat.minFac_dvd _
    have small : p^2 ≤ m := Nat.minFac_sq_le_self pos prime
    have step : ∃ d : ℕ, 1 < d ∧ d ∣ m ∧
        (d % 24 ∈ ({1,5,7,11} : Finset ℕ) ∨ ∃ t : ℕ, d = t^2) ∧
        (∃ a b : ℤ, (d : ℤ) = a^2 + 6*b^2 ∨ (d : ℤ) = 2*a^2 + 3*b^2) ∧
        ∀ q : ℕ, q % 24 ∉ ({1,5,7,11} : Finset ℕ) → Even (d.factorization q) := by
      by_cases good : p % 24 ∈ ({1,5,7,11} : Finset ℕ)
      · refine ⟨p,pp.one_lt,dv,Or.inl good,hp _ pp good,?_⟩
        intro q hq
        have ne : p ≠ q := by rintro rfl; exact hq good
        simp [pp.factorization,ne]
      · have e := test p pp small good
        have hpos := pp.factorization_pos_of_dvd pos.ne' dv
        have dv2 : p^2 ∣ m := (pp.pow_dvd_iff_le_factorization pos.ne').mpr (by
          obtain ⟨k,hk⟩ := e
          omega)
        refine ⟨p^2,one_lt_pow₀ pp.one_lt (by decide),dv2,Or.inr ⟨p,rfl⟩,
          ⟨p,0,Or.inl (by simp)⟩,?_⟩
        intro q _
        rw [sq,Nat.factorization_mul pp.ne_zero pp.ne_zero,Finsupp.add_apply]
        exact ⟨p.factorization q, rfl⟩
    obtain ⟨d,hd,div,dc,dr,de⟩ := step
    obtain ⟨r,eq⟩ := div
    have rp : 0 < r := Nat.pos_of_ne_zero (by intro hh; simp [hh] at eq; omega)
    have lt : r < m := by rw [eq]; exact lt_mul_of_one_lt_left rp hd
    rw [eq] at cl ⊢
    apply compose dr
    apply ih r lt rp (residue_cancel d r cl dc)
    intro q qp qs bad
    have e := test q qp (qs.trans lt.le) bad
    rw [eq,Nat.factorization_mul (by omega) rp.ne',Finsupp.add_apply] at e
    exact (Nat.even_add.mp e).mp (de q bad)

lemma square3 (u : ℤ) : u^2 % 3 = 0 ∨ u^2 % 3 = 1 := by
  obtain ⟨k,h | h | h⟩ : ∃ k : ℤ, u = 3*k ∨ u = 3*k+1 ∨ u = 3*k-1 :=
    by by_cases ht : u % 3 = 2
       · exact ⟨u/3+1,by omega⟩
       · exact ⟨u/3,by omega⟩
  · left
    rw [h,show (3*k)^2 = 3*(3*k^2) by ring]
    omega
  · right
    rw [h,show (3*k+1)^2 = 3*(3*k^2+2*k)+1 by ring]
    omega
  · right
    rw [h,show (3*k-1)^2 = 3*(3*k^2-2*k)+1 by ring]
    omega

lemma square4 (u : ℤ) : (u%2 = 0 ∧ u^2 % 4 = 0) ∨ (u%2 = 1 ∧ u^2 % 4 = 1) := by
  rcases Int.even_or_odd u with ⟨k,h⟩ | h
  · left
    rw [h,show (k+k)^2 = 4*k^2 by ring]
    omega
  · exact Or.inr ⟨Int.odd_iff.mp h, Int.sq_mod_four_eq_one_of_odd h⟩

-- Complete the squares as suggested in @perturbedmuffin's note 434826.
lemma recover {m : ℕ} {u v : ℤ}
    (form : 24*(m:ℤ)+5 = 2*u^2+3*v^2) :
    ∃ y z : ℤ, y*(2*y+1)+z*(3*z+1) = m := by
  have hu := square4 u
  have hv := square4 v
  have h3 : u%3 ≠ 0 := by
    intro h
    have h' : u = 3*(u/3) := by omega
    have : u^2 = 3*(3*(u/3)^2) := by
      conv => lhs; rw [h']
      ring
    omega
  obtain ⟨y,hy⟩ : ∃ y : ℤ, (4*y+1)^2 = v^2 := by
    rcases (show v = 4*(v/4)+1 ∨ -v = 4*((-v)/4)+1 by omega) with h | h
    · exact ⟨v/4, by rw [← h]⟩
    · exact ⟨(-v)/4, by rw [← h,neg_sq]⟩
  have h6 : u%6 = 1 ∨ u%6 = 5 := by
    have odd : u%2 = 1 := by omega
    rw [← Int.emod_emod_of_dvd u (by decide : (2:ℤ) ∣ 6)] at odd
    rw [← Int.emod_emod_of_dvd u (by decide : (3:ℤ) ∣ 6)] at h3
    have lo : 0 ≤ u%6 := Int.emod_nonneg _ (by decide)
    have hi : u%6 < 6 := Int.emod_lt_of_pos _ (by decide)
    generalize u%6 = w at odd h3 lo hi ⊢
    interval_cases w <;> omega
  obtain ⟨z,hz⟩ : ∃ z : ℤ, (6*z+1)^2 = u^2 := by
    rcases (show u = 6*(u/6)+1 ∨ -u = 6*((-u)/6)+1 by omega) with h | h
    · exact ⟨u/6, by rw [← h]⟩
    · exact ⟨(-u)/6, by rw [← h,neg_sq]⟩
  exact ⟨y,z,by linarith⟩

lemma finiteP (n : ℕ) : Set.Finite {t : ℕ × ℤ × ℤ | P n t.1 t.2.1 t.2.2} := by
  apply (Set.finite_Icc (0, -(n:ℤ)-1, -(n:ℤ)-1) (n+1, (n:ℤ)+1, (n:ℤ)+1)).subset
  rintro ⟨x,y,z⟩ h
  change (x:ℤ)^4 + y*(2*y+1) + z*(3*z+1) = (n:ℤ) at h
  have xp : (x:ℤ) ≤ (x:ℤ)^4 + 1 := by
    nlinarith [sq_nonneg ((x:ℤ)^2-1), sq_nonneg ((x:ℤ)-1)]
  have yp : 0 ≤ y*(2*y+1) := by
    rcases le_or_gt 0 y with hy|hy
    · exact mul_nonneg hy (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos hy.le (by omega)
  have zp : 0 ≤ z*(3*z+1) := by
    rcases le_or_gt 0 z with hz|hz
    · exact mul_nonneg hz (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos hz.le (by omega)
  have xx : x ≤ n+1 := by omega
  have x0 : 0 ≤ (x:ℤ)^4 := by positivity
  simp only [Set.mem_Icc,Prod.mk_le_mk]
  refine ⟨⟨Nat.zero_le _,?_,?_⟩,xx,?_,?_⟩ <;>
    nlinarith [sq_nonneg (y+1),sq_nonneg (z+1),sq_nonneg y,sq_nonneg z]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a334138.main := by
  intro hp ht n hn
  by_contra ne
  obtain ⟨x,le,test⟩ := ht n ne
  obtain ⟨u,v,hu | hu⟩ := represent hp (24*(n-x^4)+5) (by omega)
    (by simp [Nat.add_mod]) test
  · push_cast at hu
    have := square3 u
    omega
  · push_cast at hu
    obtain ⟨y,z,h⟩ := recover hu
    rw [Nat.cast_sub le,Nat.cast_pow] at h
    have pos : 0 < a n := (Set.ncard_pos (finiteP n)).mpr ⟨(x,y,z),by
      change (x:ℤ)^4 + y*(2*y+1) + z*(3*z+1) = (n:ℤ)
      linarith⟩
    exact pos.ne' hn

end OMA.R_oeis_a334138_R1
