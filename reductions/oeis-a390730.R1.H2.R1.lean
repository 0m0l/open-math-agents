import OMAReductions.R_oeis_a390730_R1

/-!
# A squarefree kernel and a single prime-square lift for A390730

The two open hypotheses concern squarefree inputs, and a new representation
at a single prime-square lift when no representation lifts directly.
For other inputs strip the smallest prime whose square divides the input.
A witness for the larger primes supports all the smaller ones. The squares
121 and 529 require a separate argument, including four explicit second lifts.
-/
-- Credit: @qtyan0721

namespace OMA.R_oeis_a390730_R1_H2_R1
open OMA.S_oeis_a390730

/-- On a squarefree kernel ask for a lower bound on each nonzero root. -/
def H1 : Prop := ∀ a : ℕ, Squarefree a →
    (a % 12 = 1 ∨ a % 12 = 2 ∨ a % 12 = 5 ∨ a % 12 = 9 ∨ a % 12 = 10) →
    ∃ w ∈ S, ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, a = w^2 + x^2 + y^2 + z^2 ∧
      ∀ t ∈ [w,x,y,z], t = 0 ∨ a ≤ 322 * t^2

/-- Only isolated prime-square lifts, in a bounded range relative to the prime,
where no simultaneous scaling already works. The root bound pays for every
subsequent factor at most p. -/
def H2 : Prop := ∀ a p : ℕ, Squarefree a →
    (a % 12 = 1 ∨ a % 12 = 2 ∨ a % 12 = 5 ∨ a % 12 = 9 ∨ a % 12 = 10) →
    p.Prime → 5 ≤ p → a ≤ 322 * ((p-1)/4)^2 →
    p^2 * a ≠ 121 → p^2 * a ≠ 529 →
    (¬ ∃ w ∈ S, ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, a = w^2 + x^2 + y^2 + z^2 ∧
      ∀ t ∈ [w,x,y,z], p*t ∈ S) →
    ∃ w ∈ S, ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, p^2 * a = w^2 + x^2 + y^2 + z^2 ∧
      ∀ t ∈ [w,x,y,z], t = 0 ∨ p ≤ 4*t

section Descent

private lemma le_total {s : Finset ℕ} {d r : ℕ} (hd : d ∈ s)
    (he : ∑ i ∈ s, i = r) : d ≤ r := by
  rw [← he]
  exact Finset.single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _) hd

/-- Below twice a practical number M, use M once when needed. -/
private lemma digits {M r : ℕ} (h : IsPractical M) (hr : r < 2*M) :
    ∃ s ⊆ M.divisors, ∑ i ∈ s, i = r := by
  by_cases hle : r ≤ M
  · exact h.2 r hle
  obtain ⟨s, hs, he⟩ := h.2 (r-M) (by omega)
  have hfresh : M ∉ s := fun hm => by
    have := le_total hm he
    omega
  refine ⟨insert M s, Finset.insert_subset (Nat.mem_divisors_self _ h.1.ne') hs, ?_⟩
  rw [Finset.sum_insert hfresh, he]
  omega

private lemma scale {x k : ℕ} (hx : x ∈ S) (hk : 0 < k)
    (hb : x = 0 ∨ k ≤ 4*x) : k*x ∈ S := by
  rcases hb with rfl | hb
  · exact Or.inl (by simp)
  change 2*(k*x) = 0 ∨ IsPractical (2*(k*x))
  rw [Nat.mul_left_comm]
  rcases hx with hz | hp
  · exact Or.inl (by rw [hz, mul_zero])
  have pos := Nat.mul_pos hk hp.1
  refine Or.inr ⟨pos, ?_⟩
  intro n hn
  obtain ⟨s, h, e⟩ := digits (r:=n%k) hp (by have := Nat.mod_lt n hk; omega)
  obtain ⟨t, g, f⟩ := hp.2 (n/k) (Nat.div_le_of_le_mul (by
    simpa [Nat.mul_comm] using hn))
  refine ⟨s ∪ t.image (k * ·), ?_, ?_⟩
  · intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · exact Nat.mem_divisors.mpr ⟨dvd_trans (Nat.dvd_of_mem_divisors (h hi))
        (dvd_mul_left (2*x) k), pos.ne'⟩
    · obtain ⟨b, hb', rfl⟩ := Finset.mem_image.mp hi
      exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left k (Nat.dvd_of_mem_divisors (g hb')),
        pos.ne'⟩
  · have hd : Disjoint s (t.image (k * ·)) := by
      rw [Finset.disjoint_left]
      intro i hi hit
      obtain ⟨b, hb', rfl⟩ := Finset.mem_image.mp hit
      exact (not_lt_of_ge (Nat.le_mul_of_pos_right k (Nat.pos_of_mem_divisors (g hb'))))
        (lt_of_le_of_lt (le_total hi e) (Nat.mod_lt n hk))
    rw [Finset.sum_union hd, Finset.sum_image, ← Finset.mul_sum, e, f, Nat.mod_add_div]
    exact fun _ _ _ _ h' => Nat.eq_of_mul_eq_mul_left hk h'

/-- If one simultaneous scaling is possible, the resulting roots automatically
have the required support, regardless of the sizes of the starting roots. -/
private lemma push {p a k : ℕ} (hk : k ≤ p)
    (h : ∃ w ∈ S, ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, a = w^2 + x^2 + y^2 + z^2 ∧
      ∀ t ∈ [w,x,y,z], p*t ∈ S) :
    ∃ w ∈ S, ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, p^2 * a = w^2 + x^2 + y^2 + z^2 ∧
      ∀ t ∈ [w,x,y,z], t = 0 ∨ k ≤ 4*t := by
  obtain ⟨w, _, x, _, y, _, z, _, he, hs⟩ := h
  refine ⟨p*w, hs w (by simp), p*x, hs x (by simp), p*y, hs y (by simp),
    p*z, hs z (by simp), by rw [he]; ring, ?_⟩
  have hpos (u : ℕ) : p*u = 0 ∨ k ≤ 4*(p*u) := by
    by_cases h0 : u = 0
    · exact Or.inl (by simp [h0])
    have := Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero h0)
    omega
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> exact hpos _

private lemma attach {a p : ℕ} (hp : 0 < p)
    (h : ∃ w ∈ S, ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, a = w^2 + x^2 + y^2 + z^2 ∧
      ∀ t ∈ [w,x,y,z], t = 0 ∨ p ≤ 4*t) :
    ∃ w ∈ S, ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, a = w^2 + x^2 + y^2 + z^2 ∧
      ∀ t ∈ [w,x,y,z], p*t ∈ S := by
  obtain ⟨w, hw, x, hx, y, hy, z, hz, he, hs⟩ := h
  refine ⟨w, hw, x, hx, y, hy, z, hz, he, ?_⟩
  intro t ht
  apply scale _ hp (hs t ht)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> assumption

private lemma s0 : 0 ∈ S := Or.inl rfl
private lemma s1 : 1 ∈ S := by
  right
  refine ⟨by decide, ?_⟩
  have hh : ∀ i : Fin 3, ∃ s ⊆ (2 : ℕ).divisors, ∑ j ∈ s,j = i.val := by decide +kernel
  exact fun m hm => hh ⟨m,by omega⟩
private lemma s2 : 2 ∈ S := scale (k:=2) s1 (by decide) (by decide)
private lemma s3 : 3 ∈ S := scale (k:=3) s1 (by decide) (by decide)
private lemma s4 : 4 ∈ S := scale (k:=2) s2 (by decide) (by decide)
private lemma s6 : 6 ∈ S := scale (k:=2) s3 (by decide) (by decide)
private lemma s8 : 8 ∈ S := scale (k:=2) s4 (by decide) (by decide)
private lemma s9 : 9 ∈ S := scale (k:=3) s3 (by decide) (by decide)
private lemma s12 : 12 ∈ S := scale (k:=2) s6 (by decide) (by decide)
private lemma s15 : 15 ∈ S := scale (k:=5) s3 (by decide) (by decide)
private lemma s16 : 16 ∈ S := scale (k:=2) s8 (by decide) (by decide)
private lemma s21 : 21 ∈ S := scale (k:=7) s3 (by decide) (by decide)
private lemma s117 : 117 ∈ S := scale (k:=13) s9 (by decide) (by decide)
private lemma s30 : 30 ∈ S := scale (k:=2) s15 (by decide) (by decide)
private lemma s138 : 138 ∈ S := scale (k:=23) s6 (by decide) (by decide)
private lemma s184 : 184 ∈ S := scale (k:=23) s8 (by decide) (by decide)
private lemma s255 : 255 ∈ S := scale (k:=17) s15 (by decide) (by decide)
private lemma s345 : 345 ∈ S := scale (k:=23) s15 (by decide) (by decide)
private lemma s510 : 510 ∈ S := scale (k:=2) s255 (by decide) (by decide)

private lemma exhibit {n k p w x y z : ℕ} (hk : k ≤ p)
    (hw : w ∈ S) (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (he : n = w^2 + x^2 + y^2 + z^2)
    (hs : ∀ t ∈ [w,x,y,z], t = 0 ∨ p ≤ 4*t) :
    ∃ w ∈ S, ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, n = w^2 + x^2 + y^2 + z^2 ∧
      ∀ t ∈ [w,x,y,z], t = 0 ∨ k ≤ 4*t := by
  refine ⟨w, hw, x, hx, y, hy, z, hz, he, ?_⟩
  exact fun t ht => (hs t ht).imp_right (hk.trans ·)

/-- If an exceptional quotient needs a second lift beyond its threshold,
the least remaining prime has just four possibilities across the two cases. -/
private lemma repair {a p k : ℕ} (hp : p.Prime) (hk : k ≤ p)
    (bad : (a = 121 ∧ 8 < p ∧ p ≤ 11) ∨ (a = 529 ∧ 16 < p ∧ p ≤ 23)) :
    ∃ w ∈ S, ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, p^2 * a = w^2 + x^2 + y^2 + z^2 ∧
      ∀ t ∈ [w,x,y,z], t = 0 ∨ k ≤ 4*t := by
  have h : ∀ i : Fin 24, Nat.Prime i.val →
      i.val ≤ 7 ∨ i.val = 11 ∨ i.val = 13 ∨ i.val = 17 ∨ i.val = 19 ∨ i.val = 23 := by
    decide +kernel
  have h' := h ⟨p, by omega⟩ hp
  change p ≤ 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 at h'
  rcases bad with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
  · have he : p = 11 := by omega
    subst p
    exact exhibit hk s4 s6 s30 s117 (by decide) (by decide)
  · have he : p = 17 ∨ p = 19 ∨ p = 23 := by omega
    rcases he with rfl | rfl | rfl
    · exact exhibit hk s0 s0 s184 s345 (by decide) (by decide)
    · exact exhibit hk s138 s138 s184 s345 (by decide) (by decide)
    · exact exhibit hk s16 s21 s138 s510 (by decide) (by decide)

private lemma split_least {n : ℕ} (hn : ¬Squarefree n) :
    ∃ p a : ℕ, p.Prime ∧ n = p^2 * a ∧
      ∀ q : ℕ, q.Prime → q^2 ∣ n → p ≤ q := by
  classical
  have ex : ∃ p : ℕ, p.Prime ∧ p^2 ∣ n := by
    by_contra h
    exact hn (Nat.squarefree_iff_prime_squarefree.mpr fun p hp hd =>
      h ⟨p, hp, by simpa only [sq] using hd⟩)
  obtain ⟨hp, a, ha⟩ := Nat.find_spec ex
  exact ⟨Nat.find ex, a, hp, ha, fun q hq hd => Nat.find_min' ex ⟨hq, hd⟩⟩

private lemma quotient {a p : ℕ} (hp : p.Prime) (h9 : (p^2*a) % 9 ≠ 0)
    (hc : (p^2*a) % 12 = 1 ∨ (p^2*a) % 12 = 2 ∨ (p^2*a) % 12 = 5 ∨
      (p^2*a) % 12 = 9 ∨ (p^2*a) % 12 = 10) :
    5 ≤ p ∧ a < p^2*a ∧ a % 9 ≠ 0 ∧
    (a % 12 = 1 ∨ a % 12 = 2 ∨ a % 12 = 5 ∨ a % 12 = 9 ∨ a % 12 = 10) := by
  have he : ¬ 2 ∣ p := by
    rintro ⟨d, hd⟩
    have ha : p^2*a = 4*(d^2*a) := by rw [hd]; ring
    omega
  have hf : ¬ 3 ∣ p := by
    rintro ⟨d, hd⟩
    have ha : p^2*a = 9*(d^2*a) := by rw [hd]; ring
    omega
  have hh : p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by omega
  have hx : p^2 % 12 = 1 := by
    rw [sq, Nat.mul_mod]
    rcases hh with h | h | h | h <;> rw [h]
  have ht : (p^2*a) % 12 = a % 12 := by
    rw [Nat.mul_mod, hx, one_mul, Nat.mod_mod]
  have hpos : 0 < a := by
    by_contra! h
    have h0 : a = 0 := by omega
    simp [h0] at h9
  have hlarge : 5 ≤ p := by have := hp.two_le; omega
  have hlt := Nat.mul_lt_mul_of_pos_right (show 1 < p^2 from
    lt_of_lt_of_le (show 1 < 5^2 by decide) (Nat.pow_le_pow_left hlarge 2)) hpos
  rw [one_mul] at hlt
  refine ⟨hlarge, hlt, ?_, by omega⟩
  intro hz
  exact h9 (Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hz) _))


private lemma isolated (h1 : H1) (h2 : H2) {a p k : ℕ} (hs : Squarefree a)
    (hc : a % 12 = 1 ∨ a % 12 = 2 ∨ a % 12 = 5 ∨ a % 12 = 9 ∨ a % 12 = 10)
    (hp : p.Prime) (hp5 : 5 ≤ p) (hk : k ≤ p)
    (h11 : p^2*a ≠ 121) (h23 : p^2*a ≠ 529) :
    ∃ w ∈ S, ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, p^2 * a = w^2 + x^2 + y^2 + z^2 ∧
      ∀ t ∈ [w,x,y,z], t = 0 ∨ k ≤ 4*t := by
  by_cases hl : ∃ w ∈ S, ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, a = w^2 + x^2 + y^2 + z^2 ∧
      ∀ t ∈ [w,x,y,z], p*t ∈ S
  · exact push hk hl
  have bound : a ≤ 322 * ((p-1)/4)^2 := by
    by_contra! h
    apply hl
    apply attach hp.pos
    obtain ⟨w, hw, x, hx, y, hy, z, hz, e, hr⟩ := h1 a hs hc
    refine ⟨w, hw, x, hx, y, hy, z, hz, e, ?_⟩
    intro t ht
    rcases hr t ht with h0 | hb
    · exact Or.inl h0
    right
    by_contra! hlt
    have hu : t ≤ (p-1)/4 := by omega
    exact (not_le_of_gt h) (hb.trans (Nat.mul_le_mul_left 322 (Nat.pow_le_pow_left hu 2)))
  obtain ⟨w, hw, x, hx, y, hy, z, hz, e, hr⟩ := h2 a p hs hc hp hp5 bound h11 h23 hl
  exact exhibit hk hw hx hy hz e hr

/-- k need not divide n. Keeping it below every prime with square dividing n
lets the induction use the least such prime at the next stage. -/
private lemma descend (h1 : H1) (h2 : H2) (n : ℕ) (hn : ¬Squarefree n)
    (h9 : n % 9 ≠ 0)
    (hc : n % 12 = 1 ∨ n % 12 = 2 ∨ n % 12 = 5 ∨ n % 12 = 9 ∨ n % 12 = 10)
    (k : ℕ) (hk : ∀ q : ℕ, q.Prime → q^2 ∣ n → k ≤ q)
    (h11 : n = 121 → k ≤ 8) (h23 : n = 529 → k ≤ 16) :
    ∃ w ∈ S, ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, n = w^2 + x^2 + y^2 + z^2 ∧
      ∀ t ∈ [w,x,y,z], t = 0 ∨ k ≤ 4*t := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    by_cases h : n = 121
    · exact exhibit (h11 h) s0 s2 s6 s9 (by rw [h]; decide) (by decide)
    by_cases h' : n = 529
    · exact exhibit (h23 h') s4 s12 s12 s15 (by rw [h']; decide) (by decide)
    obtain ⟨p, a, hp, rfl, hmin⟩ := split_least hn
    have hkp := hk p hp (dvd_mul_right _ _)
    obtain ⟨h5, hlt, h9a, hca⟩ := quotient hp h9 hc
    by_cases ha : Squarefree a
    · exact isolated h1 h2 ha hca hp h5 hkp h h'
    have hm (q : ℕ) (hq : q.Prime) (hd : q^2 ∣ a) : p ≤ q :=
      hmin q hq (dvd_mul_of_dvd_right hd _)
    by_cases hb : a = 121 ∧ 8 < p
    · have hle := hm 11 (by decide) (by rw [hb.1]; decide)
      exact repair hp hkp (Or.inl ⟨hb.1, hb.2, hle⟩)
    by_cases hb' : a = 529 ∧ 16 < p
    · have hle := hm 23 (by decide) (by rw [hb'.1]; decide)
      exact repair hp hkp (Or.inr ⟨hb'.1, hb'.2, hle⟩)
    exact push hkp (attach hp.pos (ih a hlt ha h9a hca p hm (by omega) (by omega)))

end Descent

theorem main : H1 → H2 → OMA.R_oeis_a390730_R1.H2 := by
  intro h1 h2 n _ h9 hc
  by_cases hs : Squarefree n
  · obtain ⟨w, hw, x, hx, y, hy, z, hz, e, _⟩ := h1 n hs hc
    exact ⟨w, hw, x, hx, y, hy, z, hz, e⟩
  obtain ⟨w, hw, x, hx, y, hy, z, hz, e, _⟩ :=
    descend h1 h2 n hs h9 hc 0 (fun _ _ _ => Nat.zero_le _) (by omega) (by omega)
  exact ⟨w, hw, x, hx, y, hy, z, hz, e⟩

end OMA.R_oeis_a390730_R1_H2_R1
