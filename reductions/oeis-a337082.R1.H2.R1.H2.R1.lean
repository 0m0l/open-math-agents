import OMAReductions.R_oeis_a337082_R1_H2_R1

/-!
# An explicit orbit instead of a Pell equation

The two determinant-two moves raise the exponent; the two Pell units change
coordinates without changing it. Descent proves that their words starting from
±(3,1) give exactly, not just some of, the signed power-of-two solutions.
Eight further primitive offsets, with every dyadic scaling of their coordinates,
are discharged outright. What remains is to hit a two-square remainder in the
indicated residue classes. This reduction does not assert universal coverage.
-/

namespace OMA.R_oeis_a337082_R1_H2_R1_H2_R1

/-- One of the two inverse norm-one units decreases the second coordinate. -/
lemma pell_shrink (v y : ℤ) (big : 3 ≤ |y|) (hn : v^2 = 17*y^2+8) :
    |33*y+8*v| < |y| ∨ |33*y-8*v| < |y| := by
  have lo : 32*|y| < 8*|v| := by
    apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, sq_abs, sq_abs, hn]
    nlinarith [sq_nonneg y]
  have hi : 8*|v| < 34*|y| := by
    apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
    have h9 : 9 ≤ y^2 := by nlinarith [sq_abs y, mul_nonneg (show 0 ≤ |y|-3 by omega) (show 0 ≤ |y|+3 by omega)]
    rw [mul_pow, mul_pow, sq_abs, sq_abs, hn]
    nlinarith
  simp only [abs_lt]
  rcases abs_choice y with h | h <;> rcases abs_choice v with g | g <;> omega

/-- Every solution at exponent zero is reached from one of the two signed seeds
by multiplication by the Pell unit 33 + 8√17 or its inverse. -/
lemma one_induction (P : ℤ → ℤ → Prop) (hp : P 3 1) (hm : P (-3) (-1))
    (u : ∀ x y, P x y → P (89*x-64*y) (32*x-23*y))
    (v : ∀ x y, P x y → P (-23*x+64*y) (-32*x+89*y)) (x y : ℤ)
    (h : 2*x^2+4*y^2-7*x*y = 1) : P x y := by
  suffices aux : ∀ m : ℕ, ∀ a b : ℤ, b.natAbs = m → 2*a^2+4*b^2-7*a*b = 1 → P a b by
    exact aux _ x y rfl h
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro a b hbm hQ
    have norm : (4*a-7*b)^2 = 17*b^2+8 := by nlinarith only [hQ]
    by_cases small : |b| ≤ 2
    · have hb := abs_le.mp small
      have bb : b^2 ≤ 4 := by nlinarith [mul_nonneg (show 0 ≤ 2-b by omega) (show 0 ≤ b+2 by omega)]
      have h1 : 4*a-7*b ≤ 9 := by nlinarith only [norm, bb, sq_nonneg (4*a-7*b-9)]
      have h2 : -9 ≤ 4*a-7*b := by nlinarith only [norm, bb, sq_nonneg (4*a-7*b+9)]
      have ha : -6 ≤ a := by omega
      have ha' : a ≤ 6 := by omega
      obtain ⟨_, _⟩ := hb
      interval_cases b <;> interval_cases a <;> norm_num at hQ <;> assumption
    · have dec (c : ℤ) (hc : |c| < |b|) : c.natAbs < m := by
        rw [← hbm]; exact_mod_cast (show (c.natAbs : ℤ) < (b.natAbs : ℤ) by simpa using hc)
      rcases pell_shrink (4*a-7*b) b (by omega) norm with hu | hv
      · have he : 33*b + 8*(4*a-7*b) = 32*a-23*b := by ring
        rw [he] at hu
        have reached := ih _ (dec _ hu) (89*a-64*b) (32*a-23*b) rfl (by nlinarith only [hQ])
        convert v _ _ reached using 1 <;> ring
      · have he : 33*b - 8*(4*a-7*b) = -32*a+89*b := by ring
        rw [he] at hv
        have reached := ih _ (dec _ hv) (-23*a+64*b) (-32*a+89*b) rfl (by nlinarith only [hQ])
        convert u _ _ reached using 1 <;> ring

/-- In the even norm case either x or y is even. The corresponding integral
preimage under a determinant-two matrix has norm 2^k instead of 2^(k+1). -/
lemma power_induction (P : ℤ → ℤ → Prop) (hp : P 3 1) (hm : P (-3) (-1))
    (t : ∀ x y, P x y → P (6*x-4*y) (2*x-y))
    (s : ∀ x y, P x y → P (-x+4*y) (-2*x+6*y))
    (u : ∀ x y, P x y → P (89*x-64*y) (32*x-23*y))
    (v : ∀ x y, P x y → P (-23*x+64*y) (-32*x+89*y)) (k : ℕ) :
    ∀ x y : ℤ, 2*x^2+4*y^2-7*x*y = 2^k → P x y := by
  induction k with
  | zero => intro x y h; exact one_induction P hp hm u v x y (by simpa using h)
  | succ k ih =>
    intro x y h
    rw [pow_succ (2 : ℤ) k] at h
    have ev : Even (x*y) := ⟨x^2+2*y^2-3*x*y-2^k, by linarith only [h]⟩
    rcases Int.even_mul.mp ev with ⟨a,rfl⟩ | ⟨b,rfl⟩
    · have reached := ih (-a+2*y) (-2*a+3*y) (by nlinarith only [h])
      convert t _ _ reached using 1 <;> ring
    · have reached := ih (3*x-4*b) (x-b) (by nlinarith only [h])
      convert s _ _ reached using 1 <;> ring

/-- Exact integral parametrization: start at ±(3,1); the first two moves
increase the exponent by one, and the last two leave it unchanged. -/
lemma orbit_iff (x y : ℤ) :
  let F : Fin 4 → (ℤ × ℤ) → (ℤ × ℤ) :=
    ![fun p => (6*p.1-4*p.2, 2*p.1-p.2), fun p => (-p.1+4*p.2, -2*p.1+6*p.2),
      fun p => (89*p.1-64*p.2, 32*p.1-23*p.2), fun p => (-23*p.1+64*p.2, -32*p.1+89*p.2)]
  (∃ (L : List (Fin 4)) (s : ℤ), (s = 1 ∨ s = -1) ∧ L.foldr F (3*s,s) = (x,y)) ↔
    ∃ k : ℕ, 2*x^2+4*y^2-7*x*y = 2^k := by
  intro F
  let power (p : ℤ × ℤ) : Prop := ∃ k : ℕ, 2*p.1^2+4*p.2^2-7*p.1*p.2 = 2^k
  constructor
  · rintro ⟨L,s,hs,hL⟩
    have stable (i : Fin 4) (p : ℤ × ℤ) : power p → power (F i p) := by
      obtain ⟨a,b⟩ := p
      rintro ⟨k,hk⟩
      change 2*a^2+4*b^2-7*a*b = 2^k at hk
      fin_cases i
      · refine ⟨k+1, ?_⟩
        change 2*(6*a-4*b)^2+4*(2*a-b)^2-7*(6*a-4*b)*(2*a-b) = (2:ℤ)^(k+1)
        rw [pow_succ (2:ℤ) k]
        nlinarith only [hk]
      · refine ⟨k+1, ?_⟩
        change 2*(-a+4*b)^2+4*(-2*a+6*b)^2-7*(-a+4*b)*(-2*a+6*b) = (2:ℤ)^(k+1)
        rw [pow_succ (2:ℤ) k]
        nlinarith only [hk]
      · refine ⟨k, ?_⟩
        change 2*(89*a-64*b)^2+4*(32*a-23*b)^2-7*(89*a-64*b)*(32*a-23*b) = (2:ℤ)^(k)
        nlinarith only [hk]
      · refine ⟨k, ?_⟩
        change 2*(-23*a+64*b)^2+4*(-32*a+89*b)^2-7*(-23*a+64*b)*(-32*a+89*b) = (2:ℤ)^(k)
        nlinarith only [hk]
    have scan (word : List (Fin 4)) : power (word.foldr F (3*s,s)) := by
      induction word with
      | nil => rcases hs with rfl | rfl <;> exact ⟨0, by decide⟩
      | cons i w ih => exact stable i _ ih
    change power (x,y)
    rw [← hL]
    exact scan L
  · rintro ⟨k,hk⟩
    let O (a b : ℤ) : Prop := ∃ (word : List (Fin 4)) (s : ℤ),
      (s = 1 ∨ s = -1) ∧ word.foldr F (3*s,s) = (a,b)
    have push (i : Fin 4) {a b : ℤ} (h : O a b) : O (F i (a,b)).1 (F i (a,b)).2 := by
      obtain ⟨w,s,hs,hw⟩ := h
      exact ⟨i::w,s,hs,by simp only [List.foldr_cons, hw, Prod.mk.eta]⟩
    exact power_induction O ⟨[],1,Or.inl rfl,rfl⟩ ⟨[],-1,Or.inr rfl,rfl⟩
      (fun _ _ h => push 0 h) (fun _ _ h => push 1 h) (fun _ _ h => push 2 h)
      (fun _ _ h => push 3 h) k x y hk

/-- Thirteen offsets, all usable after multiplication by any power of four. -/
lemma seed_family {c : ℕ} (h : c ∈ ({1,5,10,13,17,53,65,74,149,221,229,241,277} : Finset ℕ)) :
    ∃ x y k : ℕ, c = x^2+y^2 ∧ 2*(x:ℤ)^2+4*(y:ℤ)^2-7*(x:ℤ)*y = 2^k := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0,1,2,by decide,by decide⟩
  · exact ⟨1,2,2,by decide,by decide⟩
  · exact ⟨3,1,0,by decide,by decide⟩
  · exact ⟨2,3,1,by decide,by decide⟩
  · exact ⟨4,1,3,by decide,by decide⟩
  · exact ⟨7,2,4,by decide,by decide⟩
  · exact ⟨4,7,5,by decide,by decide⟩
  · exact ⟨5,7,0,by decide,by decide⟩
  · exact ⟨7,10,3,by decide,by decide⟩
  · exact ⟨14,5,1,by decide,by decide⟩
  · exact ⟨15,2,8,by decide,by decide⟩
  · exact ⟨4,15,9,by decide,by decide⟩
  · exact ⟨9,14,6,by decide,by decide⟩

lemma seed_powers {c : ℕ} (h : c ∈ ({1,5,10,13,17,53,65,74,149,221,229,241,277} : Finset ℕ)) (t : ℕ) :
    ∃ x y k : ℕ, c*4^t = x^2+y^2 ∧ 2*(x:ℤ)^2+4*(y:ℤ)^2-7*(x:ℤ)*y = 2^k := by
  induction t with
  | zero => simpa using seed_family h
  | succ t ih =>
    obtain ⟨x,y,k,ha,hb⟩ := ih
    exact ⟨2*x,2*y,k+2,by rw [pow_succ,← mul_assoc,ha]; ring,
      OMA.R_oeis_a337082_R1_H2_R1.scale_exponent hb⟩

lemma finish_offset {n x y z w k : ℕ} (hn : n = x^2+y^2+z^2+w^2)
    (hQ : 2*(x:ℤ)^2+4*(y:ℤ)^2-7*(x:ℤ)*y = 2^k) :
    ∃ a b j : ℕ, a^2+b^2 ≤ n ∧ (4*(a:ℤ)-7*b)^2-17*(b:ℤ)^2 = 8*(2:ℤ)^j ∧
      (∀ q ∈ (n-(a^2+b^2)).primeFactors, q%4 = 3 → Even (padicValNat q (n-(a^2+b^2)))) := by
  refine ⟨x,y,k,by omega,by nlinarith only [hQ],Nat.eq_sq_add_sq_iff.mp ⟨z,w,by omega⟩⟩


private lemma not_two_sq {p s : ℕ} (hp : p.Prime) (h3 : p % 4 = 3)
    (h : s ≡ p [MOD p^2]) : ¬ ∃ z w : ℕ, s = z^2+w^2 := by
  intro rep
  have lt : p < p^2 := by have := hp.two_le; nlinarith
  have noP2 : ¬ p^2 ∣ s := fun d => Nat.not_dvd_of_pos_of_lt hp.pos lt ((h.dvd_iff dvd_rfl).mp d)
  have nz : s ≠ 0 := by rintro rfl; exact noP2 (dvd_zero _)
  have d : p ∣ s := (h.dvd_iff (dvd_pow_self p (by decide : 2 ≠ 0))).mpr dvd_rfl
  have even := Nat.eq_sq_add_sq_iff.mp rep p (Nat.mem_primeFactors.mpr ⟨hp,d,nz⟩) h3
  let _ : Fact p.Prime := ⟨hp⟩
  have lo := one_le_padicValNat_of_dvd nz d
  have hi : ¬ 2 ≤ padicValNat p s := fun h => noP2 ((padicValNat_dvd_iff_le nz).mpr h)
  obtain ⟨k,hk⟩ := even
  omega

private lemma progression (C : Finset ℕ) :
    ∃ a M : ℕ, 0 < M ∧ (∀ n, n ≡ a [MOD M] → n ≡ 3 [MOD 4]) ∧
      ∀ n, n ≡ a [MOD M] → ∀ c ∈ C, ∀ z w : ℕ, n ≠ c+(z^2+w^2) := by
  induction C using Finset.induction_on with
  | empty => exact ⟨3,4,by decide,fun _ h => h,by simp⟩
  | @insert c C _ ih =>
    obtain ⟨a,M,Mpos,res,old⟩ := ih
    obtain ⟨p,pgt,hp,h3⟩ := Nat.forall_exists_prime_gt_and_modEq M (q:=4) (a:=3) (by decide) (by decide)
    have co : M.Coprime (p^2) := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt Mpos pgt)).symm.pow_right 2
    let b := Nat.chineseRemainder co a (c+p)
    have d1 : M ∣ M*p^2 := dvd_mul_right _ _
    have d2 : p^2 ∣ M*p^2 := dvd_mul_left _ _
    refine ⟨b.val,M*p^2,mul_pos Mpos (pow_pos hp.pos _),fun n hn => res n ((hn.of_dvd d1).trans b.property.1),?_⟩
    intro n hn e he z w
    rcases Finset.mem_insert.mp he with rfl | he
    · intro eq
      have hm := (hn.of_dvd d2).trans b.property.2
      rw [eq] at hm
      exact not_two_sq hp h3 (Nat.ModEq.add_left_cancel' _ hm) ⟨z,w,rfl⟩
    · exact old n ((hn.of_dvd d1).trans b.property.1) e he z w

private lemma no_three (z w : ℕ) : ¬ z^2+w^2 ≡ 3 [MOD 4] := by
  have small : ∀ i j : Fin 4, ¬ (i.val^2+j.val^2) ≡ 3 [MOD 4] := by decide
  intro h
  apply small (Fin.ofNat 4 z) (Fin.ofNat 4 w)
  exact (((Nat.mod_modEq z 4).pow 2).add ((Nat.mod_modEq w 4).pow 2)).trans h

/-- For every prescribed finite list and every cutoff, infinitely far out in the
residue class `3 mod 4` there are integers missed by *all* scaled offsets. -/
theorem finite_scaled_barrier (C : Finset ℕ) (B : ℕ) : ∃ n > B, n % 4 = 3 ∧
    ∀ c ∈ C, ∀ t z w : ℕ, n ≠ c*4^t+z^2+w^2 := by
  obtain ⟨a,M,hM,res,avoid⟩ := progression C
  let n := a+M*(B+1)
  have hn : n ≡ a [MOD M] := by simp [n,Nat.ModEq,Nat.add_mod]
  have hn4 := res n hn
  refine ⟨n,by dsimp [n]; have h := Nat.le_mul_of_pos_left (B+1) hM; omega,hn4,?_⟩
  intro c hc t z w eq
  cases t with
  | zero => exact avoid n hn c hc z w (by simpa [add_assoc] using eq)
  | succ t =>
    have hd : 4 ∣ c*4^(t+1) := by rw [pow_succ,← mul_assoc]; exact dvd_mul_left 4 _
    have mod : (c*4^(t+1)) ≡ 0 [MOD 4] := Nat.modEq_zero_iff_dvd.mpr hd
    have e : (c*4^(t+1))+(z^2+w^2) ≡ 0+3 [MOD 4] := by simpa [eq,add_assoc] using hn4
    exact no_three z w (mod.add_left_cancel e)


/-- The remaining two-square covering problem in residue classes one and two. -/
def H1 : Prop :=
  let F : Fin 4 → (ℤ × ℤ) → (ℤ × ℤ) :=
    ![fun p => (6*p.1-4*p.2, 2*p.1-p.2), fun p => (-p.1+4*p.2, -2*p.1+6*p.2),
      fun p => (89*p.1-64*p.2, 32*p.1-23*p.2), fun p => (-23*p.1+64*p.2, -32*p.1+89*p.2)]
  ∀ n : ℕ, 1200 < n → (n % 4 = 1 ∨ n % 4 = 2) →
    (∀ c ∈ ({1,5,10,13,17,53,65,74,149,221,229,241,277} : Finset ℕ), ∀ t z w : ℕ, n ≠ c*4^t + z^2+w^2) →
    ∃ (L : List (Fin 4)) (s : ℤ) (x y z w : ℕ),
    (s = 1 ∨ s = -1) ∧ L.foldr F (3*s,s) = ((x:ℤ),(y:ℤ)) ∧ n = x^2+y^2+z^2+w^2

/-- The remaining two-square covering problem in residue class three, in which the
two-square residue test rules out more offsets. -/
def H2 : Prop :=
  let F : Fin 4 → (ℤ × ℤ) → (ℤ × ℤ) :=
    ![fun p => (6*p.1-4*p.2, 2*p.1-p.2), fun p => (-p.1+4*p.2, -2*p.1+6*p.2),
      fun p => (89*p.1-64*p.2, 32*p.1-23*p.2), fun p => (-23*p.1+64*p.2, -32*p.1+89*p.2)]
  ∀ n : ℕ, 1200 < n → n % 4 = 3 →
    (∀ c ∈ ({1,5,10,13,17,53,65,74,149,221,229,241,277} : Finset ℕ), ∀ t z w : ℕ, n ≠ c*4^t + z^2+w^2) →
    ∃ (L : List (Fin 4)) (s : ℤ) (x y z w : ℕ),
    (s = 1 ∨ s = -1) ∧ L.foldr F (3*s,s) = ((x:ℤ),(y:ℤ)) ∧ n = x^2+y^2+z^2+w^2

theorem main : H1 → H2 → OMA.R_oeis_a337082_R1_H2_R1.H2 := by
  intro h12 h3 n hn prim _
  by_cases hm : (∀ c ∈ ({1,5,10,13,17,53,65,74,149,221,229,241,277} : Finset ℕ), ∀ t z w : ℕ, n ≠ c*4^t + z^2+w^2)
  · let F : Fin 4 → (ℤ × ℤ) → (ℤ × ℤ) :=
      ![fun p => (6*p.1-4*p.2, 2*p.1-p.2), fun p => (-p.1+4*p.2, -2*p.1+6*p.2),
        fun p => (89*p.1-64*p.2, 32*p.1-23*p.2), fun p => (-23*p.1+64*p.2, -32*p.1+89*p.2)]
    have found : ∃ (L : List (Fin 4)) (s : ℤ) (x y z w : ℕ),
    (s = 1 ∨ s = -1) ∧ L.foldr F (3*s,s) = ((x:ℤ),(y:ℤ)) ∧ n = x^2+y^2+z^2+w^2 := by
      by_cases hr : n % 4 = 3
      · exact h3 n hn hr hm
      · exact h12 n hn (by omega) hm
    obtain ⟨L,s,x,y,z,w,hs,hL,he⟩ := found
    obtain ⟨k,hk⟩ := (orbit_iff (x:ℤ) (y:ℤ)).mp ⟨L,s,hs,hL⟩
    exact finish_offset he hk
  · push Not at hm
    obtain ⟨c,hc,t,z,w,he⟩ := hm
    obtain ⟨x,y,k,hxy,hk⟩ := seed_powers hc t
    exact finish_offset (he.trans (by rw [hxy])) hk

end OMA.R_oeis_a337082_R1_H2_R1_H2_R1
