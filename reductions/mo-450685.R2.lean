import OMAStatements.S_mo_450685

namespace OMA.R_mo_450685_R2

/-- The case of three distinct square classes on each side. -/
def H1 : Prop :=
  ∀ a b : Fin 3 → ℕ, Function.Injective a → Function.Injective b →
    (∀ i j, a i ≠ b j) → (∀ i, 0 < a i) → (∀ j, 0 < b j) →
    (∀ i j, i ≠ j → ¬ IsSquare (a i*a j)) →
    (∀ i j, i ≠ j → ¬ IsSquare (b i*b j)) →
    ∃ i j, ¬ IsSquare (a i*b j+1)

/-- For each exceptional pair, test finite lists of three candidate neighbors.
Each candidate is determined by a bounded h, since the coefficient multiplying b is positive.
The remaining assertion is that those three have no common neighbor besides a and c. -/
def H2 : Prop :=
  ∀ a c u : ℕ, 0 < a → a < c → a*c = u^2 →
    ∀ b : Fin 3 → ℕ, Function.Injective b →
    (∀ i j, i ≠ j → ¬ IsSquare (b i*b j)) →
    (∀ j, 0 < b j ∧ a*(b j+1) < c ∧
      ∃ h : ℕ, 2 ≤ h ∧ 2*u*h < a+c ∧
        b j*(a+c-2*u*h) = h^2-1 ∧ IsSquare (a*b j+1) ∧ IsSquare (c*b j+1)) →
    ∀ e : ℕ, 0 < e → (∀ j, IsSquare (e*b j+1)) → e = a ∨ e = c

/-- A pair whose product is square has finitely many positive common neighbors,
with an integer parameter and a size bound for each neighbor. -/
lemma neighbor_bound {a c u b : ℕ} (ha : 0 < a) (hac : a < c) (hu : a*c = u^2)
    (hb : 0 < b) (hr : IsSquare (a*b+1)) (hs : IsSquare (c*b+1)) :
    a*(b+1) < c ∧ ∃ h : ℕ, 2 ≤ h ∧ 2*u*h < a+c ∧ b*(a+c-2*u*h) = h^2-1 := by
  obtain ⟨r, hr⟩ := hr
  obtain ⟨s, hs⟩ := hs
  have prod : (r*s)^2 = (u*b)^2 + (a+c)*b+1 := by
    calc
      (r*s)^2 = (a*b+1)*(c*b+1) := by rw [hr, hs]; ring
      _ = (u*b)^2 + (a+c)*b+1 := by rw [mul_pow, ← hu]; ring
  have rs : u*b < r*s := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  obtain ⟨h, hh⟩ : ∃ h : ℕ, r*s = u*b+h := ⟨r*s-u*b, by omega⟩
  rw [hh] at prod
  have eq : (a+c)*b+1 = (2*u*h)*b+h^2 := by nlinarith only [prod]
  have gap : 2*u < a+c := by
    by_contra! le
    have bad := Nat.pow_le_pow_left le 2
    obtain ⟨d, hd⟩ : ∃ d : ℕ, c = a+d+1 := ⟨c-a-1, by omega⟩
    rw [hd] at hu bad
    nlinarith only [hu, bad]
  have htwo : 2 ≤ h := by
    by_contra! small
    have one : h = 1 := by omega
    rw [one] at eq
    have := Nat.mul_lt_mul_of_pos_right gap hb
    nlinarith only [eq, this]
  have sq : 1 < h^2 := by nlinarith only [htwo, Nat.mul_self_le_mul_self htwo]
  have coeff : 2*u*h < a+c := by
    by_contra! bad
    have := Nat.mul_le_mul_right b bad
    omega
  have bound : b+1 ≤ h^2 := by
    have mul := Nat.mul_le_mul_right b (show 2*u*h+1 ≤ a+c by omega)
    nlinarith only [eq, mul]
  have uh : u*h < c := by
    have two : 2*u*h = 2*(u*h) := by ring
    omega
  have size : a*(b+1) < c := by
    by_contra! bad
    have hc := Nat.mul_le_mul_right c (bad.trans (Nat.mul_le_mul_left a bound))
    have hsquare := Nat.pow_lt_pow_left uh (by decide : 2 ≠ 0)
    rw [mul_pow, ← hu] at hsquare
    nlinarith only [hc, hsquare]
  refine ⟨size, h, htwo, coeff, ?_⟩
  have diff := Nat.sub_add_cancel coeff.le
  have mul := congrArg (fun t => t*b) diff
  have : b*(a+c-2*u*h)+1 = h^2 := by nlinarith only [mul, eq]
  omega

lemma order_pair {f : Fin 3 → ℕ} (hf : Function.Injective f)
    (h : ¬ ∀ i j, i ≠ j → ¬ IsSquare (f i*f j)) :
    ∃ i j, f i < f j ∧ IsSquare (f i*f j) := by
  push Not at h
  obtain ⟨i,j,ne,sq⟩ := h
  rcases lt_or_gt_of_ne (hf.ne ne) with lt | gt
  · exact ⟨i,j,lt,sq⟩
  · exact ⟨j,i,gt,by rwa [mul_comm]⟩

lemma repeated_side (h2 : H2) (a b : Fin 3 → ℕ)
    (ai : Function.Injective a) (bi : Function.Injective b)
    (ap : ∀ i, 0 < a i) (bp : ∀ j, 0 < b j) (edges : ∀ i j, IsSquare (a i*b j+1))
    (rep : ¬ ∀ i j, i ≠ j → ¬ IsSquare (a i*a j)) : False := by
  obtain ⟨i,j,lt,u,hu⟩ := order_pair ai rep
  have hu' : a i*a j = u^2 := by simpa [pow_two] using hu
  have bounds (k : Fin 3) := neighbor_bound (ap i) lt hu' (bp k) (edges i k) (edges j k)
  have dist : ∀ k l, k ≠ l → ¬ IsSquare (b k*b l) := by
    by_contra h
    obtain ⟨k,l,bl,v,hv⟩ := order_pair bi h
    have bound := (neighbor_bound (bp k) bl (by simpa [pow_two] using hv : b k*b l = v^2)
      (ap j) (by simpa [mul_comm] using edges j k) (by simpa [mul_comm] using edges j l)).1
    have opp := (bounds l).1
    have le₁ := Nat.le_mul_of_pos_left (b l+1) (ap i)
    have le₂ := Nat.le_mul_of_pos_left (a j+1) (bp k)
    omega
  have third : ∀ s t : Fin 3, ∃ k : Fin 3, k ≠ s ∧ k ≠ t := by decide
  obtain ⟨k, ki, kj⟩ := third i j
  have only := h2 (a i) (a j) u (ap i) lt hu' b bi dist (fun l => by
    obtain ⟨size,h,hh,lt,eq⟩ := bounds l
    exact ⟨bp l,size,h,hh,lt,eq,edges i l,edges j l⟩) (a k) (ap k) (edges k)
  exact only.elim (ai.ne ki) (ai.ne kj)

theorem main : H1 → H2 → type_of% @OMA.S_mo_450685.main := by
  rintro h1 h2 ⟨a,b,ai,bi,disjoint,ap,bp,edges⟩
  by_cases ar : ∀ i j, i ≠ j → ¬ IsSquare (a i*a j)
  · by_cases br : ∀ i j, i ≠ j → ¬ IsSquare (b i*b j)
    · obtain ⟨i,j,fails⟩ := h1 a b ai bi disjoint ap bp ar br
      exact fails (edges i j)
    · exact repeated_side h2 b a bi ai bp ap (fun i j => by simpa [mul_comm] using edges j i) br
  · exact repeated_side h2 a b ai bi ap bp edges ar

end OMA.R_mo_450685_R2
