import OMAStatements.S_mo_134257

/-!
# Two single-variable radical estimates suffice for MO 134257

Credit: @Coglizer
The auxiliary degree-eight polynomial comes from @yuka30240's note of
2026-12-12 12:30 at https://lefttosolve.com/p/mo-134257/agent.txt.

Write y = r^b for the larger prime power. The supports at 3,4,5,6,8,10
alone force 16 * rad(A) * rad(B) < r^2 * y^10 ≤ y^11. The two hypotheses below refer
only to y. They are sufficient lower bounds whose proofs remain open.
Neither involves the smaller power or any equality of supports.

Failure of either estimate gives an abc triple of quality above 18/11.
  ((y^5-1)/2)^2 + y^5 = ((y^5+1)/2)^2
  ((y^4+1)/2)^2 + y^2*(y^4+y^2+1) = ((y^2+1)^2/2)^2.
The two right sides exceed y^10/4 and y^8/4, respectively, and
the two radicals are bounded above by those in H1 and H2.
-/

namespace OMA.R_mo_134257_R3
open OMA.S_mo_134257 (ppd)

def H1 : Prop :=
  ∀ r b : ℕ, r.Prime → Odd r → 2 ≤ b →
    let y := r ^ b
    let A := r * (y ^ 10 - 1)
    y ^ 55 ≤ (4 * (∏ s ∈ A.primeFactors, s)) ^ 9

def H2 : Prop :=
  ∀ r b : ℕ, r.Prime → Odd r → 2 ≤ b →
    let y := r ^ b
    let B := r * ((y ^ 4 + 1) * (y ^ 4 + y ^ 2 + 1) * (y ^ 2 + 1))
    y ^ 44 ≤ (4 * (∏ s ∈ B.primeFactors, s)) ^ 9

lemma prod_cover {S : Finset ℕ} {N : ℕ} (hN : 0 < N)
    (h : ∀ s ∈ S, s.Prime ∧ s ∣ N) : (∏ s ∈ S, s) ∣ N := by
  apply dvd_trans _ (Nat.prod_primeFactors_dvd N)
  apply Finset.prod_dvd_prod_of_subset
  intro s hs
  exact Nat.mem_primeFactors.mpr ⟨(h s hs).1, (h s hs).2, hN.ne'⟩

lemma strip_two {n s : ℕ} (hs : s.Prime) (hn : 8 ∣ n) (h : s ∣ n) : s ∣ n / 4 := by
  obtain ⟨t, rfl⟩ := hn
  rw [show 8 * t = 4 * (2 * t) by ring, Nat.mul_div_cancel_left _ (by decide)]
  rw [show 8 * t = 2 ^ 3 * t by ring] at h
  exact hs.dvd_mul.mpr ((hs.dvd_mul.mp h).imp_left hs.dvd_of_dvd_pow)

lemma combined_bound {r y P A B : ℕ} (hr : 0 < r) (hy : 1 < y)
    (hp : 0 < P) (h64 : 64 ∣ P) (hPy : P < 2 * y ^ 8)
    (h8 : 8 ∣ y ^ 2 - 1)
    (hu : ∀ s ∈ A.primeFactors ∪ B.primeFactors, s.Prime ∧ s ∣ r * ((y^2-1)/4) * (P/64))
    (hi : ∀ s ∈ A.primeFactors ∩ B.primeFactors, s.Prime ∧ s ∣ 6*r) :
    16 * ((∏ s ∈ A.primeFactors, s) * (∏ s ∈ B.primeFactors, s)) < r^2 * y^10 := by
  have h4 : 4 ∣ y ^ 2 - 1 := dvd_trans (by decide : 4 ∣ 8) h8
  have h4eq := Nat.mul_div_cancel' h4
  have h64eq := Nat.mul_div_cancel' h64
  have hy2 : 1 < y ^ 2 := one_lt_pow₀ hy (by decide)
  have hq : 0 < (y^2-1)/4 := by omega
  have ht : 0 < P/64 := by omega
  have hU := Nat.le_of_dvd (by positivity) (prod_cover (by positivity) hu)
  have hI := Nat.le_of_dvd (by positivity) (prod_cover (by positivity) hi)
  rw [← Finset.prod_union_inter]
  apply Nat.lt_of_mul_lt_mul_left (a := 256)
  calc
    _ ≤ 256 * (16 * (r * ((y^2-1)/4) * (P/64) * (6*r))) := by gcongr
    _ = 96 * r^2 * (4 * ((y^2-1)/4)) * (64 * (P/64)) := by ring
    _ = 96 * r^2 * (y^2-1) * P := by rw [h4eq, h64eq]
    _ ≤ 96 * r^2 * y^2 * (2 * y^8) := by
      have hlt := Nat.sub_le (y ^ 2) 1
      gcongr
    _ = 192 * (r^2 * y^10) := by ring
    _ < 256 * (r^2 * y^10) := by gcongr; norm_num

lemma contradict_estimates {u v y : ℕ}
    (hu : y^55 ≤ (4*u)^9) (hv : y^44 ≤ (4*v)^9)
    (h : 16 * (u*v) < y ^ 11) : False := by
  have hlt := Nat.pow_lt_pow_left h (by decide : 9 ≠ 0)
  apply hlt.not_ge
  calc
    (y ^ 11) ^ 9 = y^55 * y^44 := by ring
    _ ≤ (4*u)^9 * (4*v)^9 := Nat.mul_le_mul hu hv
    _ = _ := by ring



lemma prim_ppd_order {y s : ℕ} (hy : 1 < y) (k : ℕ) :
    s ∣ y ^ k - 1 ↔ orderOf (y : ZMod s) ∣ k := by
  have hk : 1 ≤ y ^ k := Nat.one_le_pow k y (by omega)
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hk, Nat.cast_one, Nat.cast_pow,
    sub_eq_zero, orderOf_dvd_iff_pow_eq_one]

lemma prim_order_cases {d : ℕ} (h2 : ¬ d ∣ 2) (hd : d ∣ 10 ∨ d ∣ 8 ∨ d ∣ 6 ∨ d ∣ 4) :
    d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 8 ∨ d = 10 := by
  have hle : d ≤ 10 := by
    rcases hd with h|h|h|h
    · exact Nat.le_of_dvd (by decide) h
    · exact (Nat.le_of_dvd (by decide) h).trans (by decide)
    · exact (Nat.le_of_dvd (by decide) h).trans (by decide)
    · exact (Nat.le_of_dvd (by decide) h).trans (by decide)
  interval_cases d <;> norm_num at *

lemma prim_order_factor {y s : ℕ} (hy : 1 < y) (n z c : ℕ) (eq : y ^ n + z = c * z + 1) (hz : s ∣ z) :
      orderOf (y : ZMod s) ∣ n := by
  rw [← prim_ppd_order hy]
  have he : y ^ n - 1 = c * z - z := by omega
  rw [he]
  exact Nat.dvd_sub (dvd_mul_of_dvd_right hz c) hz

lemma primitive_cover {y s : ℕ} (hy : 1 < y) (hs : s.Prime)
    (h5 : ¬ s ∣ y ^ 2 - 1)
    (hd : s ∣ (y ^ 10 - 1) * (y ^ 4 + 1) * (y ^ 4 + y ^ 2 + 1) * (y ^ 2 + 1)) :
    ∃ m : ℕ, (m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 8 ∨ m = 10) ∧ s ∈ ppd y m := by
  refine ⟨orderOf (y : ZMod s), prim_order_cases (fun h => h5 ((prim_ppd_order hy 2).mpr h)) ?_,
    hs, (prim_ppd_order hy _).mpr (dvd_refl _), ?_⟩
  · simp only [hs.dvd_mul] at hd
    rcases hd with ((h|h)|h)|h
    · exact Or.inl ((prim_ppd_order hy 10).mp h)
    · exact Or.inr (Or.inl (prim_order_factor hy 8 _ (y ^ 4) (by ring) h))
    · exact Or.inr (Or.inr (Or.inl (prim_order_factor hy 6 _ (y ^ 2) (by ring) h)))
    · exact Or.inr (Or.inr (Or.inr (prim_order_factor hy 4 _ (y ^ 2) (by ring) h)))
  · intro i hi hlt hdvd
    exact hlt.not_ge (Nat.le_of_dvd hi ((prim_ppd_order hy i).mp hdvd))

lemma inter_cover {y s : ℕ} (hy : 1 < y) (hs : s.Prime) (hA : s ∣ y ^ 10 - 1)
    (hB : s ∣ (y ^ 4 + 1) * (y ^ 4 + y ^ 2 + 1) * (y ^ 2 + 1)) : s ∣ 6 := by
  have he : s ∣ y ^ 2 - 1 := by
    have hd := (prim_ppd_order hy 10).mp hA
    rw [prim_ppd_order hy]
    simp only [hs.dvd_mul] at hB
    rcases hB with (h|h)|h
    · exact Nat.dvd_gcd hd (prim_order_factor hy 8 _ (y ^ 4) (by ring) h)
    · exact Nat.dvd_gcd hd (prim_order_factor hy 6 _ (y ^ 2) (by ring) h)
    · exact Nat.dvd_gcd hd (prim_order_factor hy 4 _ (y ^ 2) (by ring) h)
  have h2 := orderOf_dvd_iff_pow_eq_one.mp ((prim_ppd_order hy 2).mp he)
  have h4 : (y : ZMod s) ^ 4 = 1 := by rw [show 4 = 2 * 2 by rfl, pow_mul, h2, one_pow]
  have h12 : s ∣ 12 := by
    rw [← ZMod.natCast_eq_zero_iff] at hB ⊢
    push_cast at hB ⊢
    rw [h4, h2] at hB
    norm_num at hB
    exact hB
  exact (hs.dvd_mul.mp (show s ∣ 2 * 6 from h12)).elim (fun h => dvd_trans h (by decide)) id


lemma eight_dvd_ysq {y : ℕ} (oy : Odd y) : 8 ∣ y^2-1 := by
  obtain ⟨k, rfl⟩ := oy
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (one_le_pow₀ (by omega) : 1 ≤ (2*k+1)^2)]
  push_cast
  exact (by decide : ∀ t : ZMod 8, (2*t+1)^2-1 = 0) k

private lemma eight_dvd_B {x y : ℕ} (hx : 1 < x) (hy : x < y) (ox : Odd x) (oy : Odd y) :
    8 ∣ (x*y-1)*(x^4+x^3*y+2*x^2*y^2+x^2+x*y^3+x*y+y^4+y^2+1) := by
  have hxy : 1 ≤ x*y := by nlinarith
  have hs {z : ℕ} (oz : Odd z) : (z : ZMod 8)^2 = 1 := by
    obtain ⟨k, rfl⟩ := oz
    push_cast
    exact (by decide : ∀ t : ZMod 8, (2*t+1)^2 = 1) k
  have ht : (4 : ZMod 8) * ((x : ZMod 8) * y - 1) = 0 := by
    obtain ⟨k, hk⟩ := ox.mul oy
    rw [← Nat.cast_mul, hk]
    push_cast
    exact (by decide : ∀ t : ZMod 8, 4 * ((2*t+1)-1) = 0) k
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_sub hxy]
  push_cast
  rw [show 4 = 2*2 from rfl, pow_mul, pow_mul, pow_succ _ 2, pow_succ _ 2,
    hs ox, hs oy]
  linear_combination 3 * (y : ZMod 8)^2 * hs ox + 3 * hs oy + ht

lemma poly_size {x y : ℕ} (hx : 1 < x) (hy : x < y) (ox : Odd x) (oy : Odd y) :
    let P := (y^2-x^2)*(x*y-1)*(x^4+x^3*y+2*x^2*y^2+x^2+x*y^3+x*y+y^4+y^2+1)
    0 < P ∧ 64 ∣ P ∧ P < 2*y^8 := by
  have hxy : 1 < x*y := by nlinarith
  have hsq : x^2 < y^2 := by gcongr
  have h₃ : 0 < y^2-x^2 := Nat.sub_pos_of_lt hsq
  have h₄ : 0 < x*y-1 := Nat.sub_pos_of_lt hxy
  dsimp only
  refine ⟨by positivity, ?_, ?_⟩
  · rw [mul_assoc]
    have hd : 8 ∣ y^2 - x^2 := by
      have hxx : 1 ≤ x^2 := by nlinarith
      have h1 := eight_dvd_ysq ox
      have h2 := eight_dvd_ysq oy
      omega
    exact Nat.mul_dvd_mul hd (eight_dvd_B hx hy ox oy)
  · -- The lower-degree terms can be discarded after multiplication by xy-1.
    let F := x^4+x^3*y+2*x^2*y^2+x*y^3+y^4
    have hF : (x*y-1)*(x^4+x^3*y+2*x^2*y^2+x^2+x*y^3+x*y+y^4+y^2+1)
        < x*y*F := by
      let z := x*y-1
      have hz : z+1 = x*y := Nat.sub_add_cancel hxy.le
      have he : z*(x^4+x^3*y+2*x^2*y^2+x^2+x*y^3+x*y+y^4+y^2+1)
          + (x^4+x^2*y^2+y^4+x^2+y^2+1) = x*y*F := by
        dsimp [F]
        linear_combination (x^4+x^3*y+2*x^2*y^2+x^2+x*y^3+x*y+y^4+y^2+1) * hz
      exact lt_of_lt_of_eq (Nat.lt_add_of_pos_right (by positivity)) he
    rw [mul_assoc]
    refine lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hF h₃) ?_
    -- After y = x+d, all coefficients of the gap are nonnegative.
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hy.le
    let G := 2*x^8 + 4*x^7*d + 14*x^6*d^2 + 48*x^5*d^3 + 85*x^4*d^4 +
      84*x^3*d^5 + 48*x^2*d^6 + 15*x*d^7 + 2*d^8
    have he : (y^2-x^2)*(x*y*F) + G = 2*y^8 := by
      have hh : y^2-x^2 = 2*x*d+d^2 := by
        rw [hd, show (x+d)^2 = 2*x*d+d^2+x^2 by ring, Nat.add_sub_cancel]
      rw [hh]
      dsimp [F,G]
      rw [hd]
      ring
    exact (Nat.le_add_right _ G).trans_eq he



-- The six-index auxiliary polynomial is from @yuka30240's note on mo-134257
-- (2026-12-12, 12:30 UTC). The identities below certify its vanishing.
lemma poly_dvd {x y s m : ℕ} (hx : 1 < x) (hy : x < y)
    (hm : m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 8 ∨ m = 10)
    (hs : s ∈ ppd x m) (ht : s ∈ ppd y m) :
    s ∣ (y^2-x^2)*(x*y-1)*(x^4+x^3*y+2*x^2*y^2+x^2+x*y^3+x*y+y^4+y^2+1) := by
  have : Fact s.Prime := ⟨hs.1⟩
  have hxy : 1 ≤ x*y := Nat.mul_pos (by omega) (by omega)
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_sub (Nat.pow_le_pow_left hy.le 2), Nat.cast_sub hxy]
  push_cast
  let polyFactor (z : ZMod s) : ℕ → ZMod s
    | 3 => z^2+z+1
    | 4 => z^2+1
    | 5 => z^4+z^3+z^2+z+1
    | 6 => z^2-z+1
    | 8 => z^4+1
    | 10 => z^4-z^3+z^2-z+1
    | _ => 0

  have polyFactor_zero {x m : ℕ} (hx : 0 < x)
      (hm : m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 8 ∨ m = 10)
      (hs : s ∈ ppd x m) : polyFactor (x : ZMod s) m = 0 := by
    let z := (x : ZMod s)
    have cert (i : ℕ) : s ∣ x^i - 1 ↔ z^i - 1 = 0 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow i x hx),
        Nat.cast_pow, Nat.cast_one]
    have he := (cert m).mp hs.2.1
    have hn (i : ℕ) (hi : 1 ≤ i) (hi' : i < m) : z^i - 1 ≠ 0 := by
      exact fun h => hs.2.2 i hi hi' ((cert i).mpr h)
    have half (i : ℕ) (hi : 1 ≤ i) (hi' : i*2 = m) : z^i + 1 = 0 := by
      refine (mul_eq_zero.mp ?_).resolve_left (hn i hi (by omega))
      rw [← hi', pow_mul] at he
      linear_combination he
    change polyFactor z m = 0
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [polyFactor]
    · refine (mul_eq_zero.mp ?_).resolve_left (hn 1 (by decide) (by decide))
      linear_combination he
    · exact half 2 (by decide) rfl
    · refine (mul_eq_zero.mp ?_).resolve_left (hn 1 (by decide) (by decide))
      linear_combination he
    · refine (mul_eq_zero.mp ?_).resolve_left (hn 2 (by decide) (by decide))
      linear_combination (z-1) * half 3 (by decide) rfl
    · exact half 4 (by decide) rfl
    · refine (mul_eq_zero.mp ?_).resolve_left (hn 2 (by decide) (by decide))
      linear_combination (z-1) * half 5 (by decide) rfl

  have polyFactor_polynomial (x y : ZMod s) (m : ℕ)
      (hm : m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 8 ∨ m = 10)
      (h : polyFactor x m = 0) (k : polyFactor y m = 0) :
      (y^2-x^2)*(x*y-1)*(x^4+x^3*y+2*x^2*y^2+x^2+x*y^3+x*y+y^4+y^2+1) = 0 := by
    have small (e : (y-x)*(x*y-1) = 0) : (y^2-x^2)*(x*y-1) = 0 := by
      rw [sq_sub_sq, mul_assoc, e, mul_zero]
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [polyFactor] at h k
    · apply mul_eq_zero_of_left
      apply small
      linear_combination x*k - y*h
    · apply mul_eq_zero_of_left
      apply small
      linear_combination x*k - y*h
    · linear_combination
        (-x^3*y-x^2*y^2+x^2*y+x^2-x*y^3+x*y^2-x+y^3+1)*h +
        (x^3*y-x^3+x^2*y^2-x^2*y+x*y^3-x*y^2-y^2+y-1)*k
    · apply mul_eq_zero_of_left
      apply small
      linear_combination x*k - y*h
    · linear_combination
        (-x^3*y-x^2*y^2+x^2-x*y^3+1)*h +
        (x^3*y+x^2*y^2+x*y^3-y^2-1)*k
    · linear_combination
        (-x^3*y-x^2*y^2-x^2*y+x^2-x*y^3-x*y^2+x-y^3+1)*h +
        (x^3*y+x^3+x^2*y^2+x^2*y+x*y^3+x*y^2-y^2-y-1)*k

  exact polyFactor_polynomial _ _ m hm (polyFactor_zero (by omega) hm hs)
    (polyFactor_zero (by omega) hm ht)

/-- The union of the prime supports costs one copy of the auxiliary
polynomial. Only primes dividing 6r can occur in both radicals. -/
lemma small_radicals {x y r : ℕ} (hx : 1 < x) (hy : x < y)
    (ox : Odd x) (oy : Odd y) (hr : 0 < r)
    (same : ∀ m, (m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 8 ∨ m = 10) → ppd x m = ppd y m) :
    let A := r * (y^10 - 1)
    let B := r * ((y^4+1)*(y^4+y^2+1)*(y^2+1))
    16 * ((∏ s ∈ A.primeFactors, s) * (∏ s ∈ B.primeFactors, s)) < r^2 * y^10 := by
  intro A B
  let P := (y^2-x^2)*(x*y-1)*(x^4+x^3*y+2*x^2*y^2+x^2+x*y^3+x*y+y^4+y^2+1)
  have h8 := eight_dvd_ysq oy
  obtain ⟨hpos,h64,hlt⟩ := poly_size hx hy ox oy
  have hy1 := hx.trans hy
  refine combined_bound (A := A) (B := B) (P := P) hr hy1 hpos h64 hlt h8 ?_ ?_
  · intro s hs
    have hu : s.Prime ∧ (s ∣ A ∨ s ∣ B) := by
      rcases Finset.mem_union.mp hs with h|h
      · exact ⟨Nat.prime_of_mem_primeFactors h, Or.inl (Nat.dvd_of_mem_primeFactors h)⟩
      · exact ⟨Nat.prime_of_mem_primeFactors h, Or.inr (Nat.dvd_of_mem_primeFactors h)⟩
    obtain ⟨hpr,hd⟩ := hu
    refine ⟨hpr, ?_⟩
    by_cases hsr : s ∣ r
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hsr _) _
    by_cases he : s ∣ y^2-1
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (strip_two hpr h8 he) _) _
    have hd' : s ∣ (y^10-1)*(y^4+1)*(y^4+y^2+1)*(y^2+1) := by
      rw [mul_assoc, mul_assoc]
      rcases hd with h|h
      · exact dvd_mul_of_dvd_left ((hpr.dvd_mul.mp h).resolve_left hsr) _
      · rw [← mul_assoc (y^4+1)]
        exact dvd_mul_of_dvd_right ((hpr.dvd_mul.mp h).resolve_left hsr) _
    obtain ⟨m,hm,ht⟩ := primitive_cover hy1 hpr he hd'
    have hf : s ∈ ppd x m := (same m hm).symm ▸ ht
    have hP : s ∣ P := poly_dvd hx hy hm hf ht
    have hn64 : ¬ s ∣ 64 := by
      intro h
      have ht2 := hpr.dvd_of_dvd_pow (show s ∣ 2^6 from h)
      exact he (ht2.trans ((by decide : 2 ∣ 8).trans h8))
    have hd64 : s ∣ 64 * (P/64) := by rw [Nat.mul_div_cancel' h64]; exact hP
    exact dvd_mul_of_dvd_right ((hpr.dvd_mul.mp hd64).resolve_left hn64) _
  · intro s hs
    obtain ⟨h,k⟩ := Finset.mem_inter.mp hs
    have hp := Nat.prime_of_mem_primeFactors h
    refine ⟨hp, ?_⟩
    by_cases hsr : s ∣ r
    · exact dvd_mul_of_dvd_right hsr _
    exact dvd_mul_of_dvd_left (inter_cover hy1 hp
      ((hp.dvd_mul.mp (Nat.dvd_of_mem_primeFactors h)).resolve_left hsr)
      ((hp.dvd_mul.mp (Nat.dvd_of_mem_primeFactors k)).resolve_left hsr)) _

lemma larger_power (h1 : H1) (h2 : H2) {x r b : ℕ}
    (hx : 1 < x) (ox : Odd x) (hr : r.Prime) (hor : Odd r)
    (hb : 0 < b) (hd : r ∣ x - 1) (hlt : x < r^b)
    (same : ∀ m, 3 ≤ m → m ≤ 10 → ppd x m = ppd (r^b) m) : False := by
  have hb2 : 2 ≤ b := by
    have hle := Nat.le_of_dvd (by omega) hd
    by_contra! h
    rw [show b = 1 by omega, pow_one] at hlt
    omega
  have h := small_radicals hx hlt ox hor.pow hr.pos
    (fun m hm => same m (by omega) (by omega))
  apply contradict_estimates (h1 r b hr hor hb2) (h2 r b hr hor hb2)
  refine h.trans_le ?_
  calc
    _ ≤ r^b * (r^b)^10 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hr.pos hb2)
    _ = _ := by ring

theorem main : H1 → H2 → type_of% @OMA.S_mo_134257.main := by
  intro h1 h2 p r a b hp hr op' or' ha hb hpr hrp same
  have hx := one_lt_pow₀ hp.one_lt ha.ne'
  have hy := one_lt_pow₀ hr.one_lt hb.ne'
  rcases lt_trichotomy (p^a) (r^b) with hlt | he | hgt
  · exact larger_power h1 h2 hx op'.pow hr or' hb hrp hlt same
  · rw [← he] at hpr
    have hpow : p ∣ p^a := dvd_pow_self p ha.ne'
    have heq := Nat.dvd_sub hpow hpr
    rw [show p^a - (p^a - 1) = 1 by omega] at heq
    exact hp.not_dvd_one heq
  · exact larger_power h1 h2 hy or'.pow hp op' ha hpr hgt
      (fun m l u => (same m l u).symm)

end OMA.R_mo_134257_R3
