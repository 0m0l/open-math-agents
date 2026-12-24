import OMAStatements.S_oeis_a273107

-- Reduction oeis-a273107.R1 of Sun's A273107 conjecture
-- Credit: @JamesSlash
-- Dilation moves each pair of witnesses to all square multiples.
-- Isolate the squarefree inputs and the first odd prime square over a seed.

namespace OMA.R_oeis_a273107_R1

open OMA.S_oeis_a273107

def H1 : Prop := ∀ n : ℕ, 55 < n → Squarefree n → 2 ≤ a n

def H2 : Prop := ∀ p m : ℕ, p.Prime → 7 ≤ p →
    m ∈ ({1, 2, 5, 6, 7, 10, 23, 26, 31, 42, 55} : Finset ℕ) → 2 ≤ a (p^2*m)

theorem finiteReps (n : ℕ) :
    Set.Finite {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2} := by
  apply (Set.finite_Iic (n,n,n,n)).subset
  rintro ⟨x,y,z,w⟩ ht
  change P n x y z w at ht
  obtain ⟨_,_,_,he⟩ := ht
  have H (t : ℕ) := Nat.le_self_pow (by decide : 2 ≠ 0) t
  change x ≤ n ∧ y ≤ n ∧ z ≤ n ∧ w ≤ n
  have := H x
  have hy := H y
  have hz := H z
  have hw := H w
  omega

theorem scale (d n : ℕ) (hd : 0 < d) : a n ≤ a (d^2*n) := by
  unfold a
  apply Set.ncard_le_ncard_of_injOn
    (fun t => (d*t.1,d*t.2.1,d*t.2.2.1,d*t.2.2.2)) _ _ (finiteReps _)
  · rintro ⟨x,y,z,w⟩ ht
    change P n x y z w at ht
    obtain ⟨hxy,hz,hs,he⟩ := ht
    change P (d^2*n) (d*x) (d*y) (d*z) (d*w)
    refine ⟨by rw [← mul_add]; exact Nat.mul_pos hd hxy, Nat.mul_pos hd hz, ?_, ?_⟩
    · rw [show (8*(d*x)+12*(d*y))^2+(15*(d*z))^2 =
          d^2*((8*x+12*y)^2+(15*z)^2) by ring]
      exact (IsSquare.sq d).mul hs
    · rw [← he]
      ring
  · rintro ⟨x,y,z,w⟩ _ ⟨u,v,s,t⟩ _ he
    simp only [Prod.mk.injEq] at he
    obtain ⟨hx,hy,hz,hw⟩ := he
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hd hx)
      (Prod.ext (Nat.eq_of_mul_eq_mul_left hd hy)
        (Prod.ext (Nat.eq_of_mul_eq_mul_left hd hz) (Nat.eq_of_mul_eq_mul_left hd hw)))

private theorem cert {n : ℕ} (t : ℕ × ℕ × ℕ × ℕ) (s : ℕ)
    (h : 0 < t.1+t.2.1 ∧ 0 < t.2.2.1 ∧
      (8*t.1+12*t.2.1)^2+(15*t.2.2.1)^2 = s*s ∧
      t.1^2+t.2.1^2+t.2.2.1^2+t.2.2.2^2 = n) :
    P n t.1 t.2.1 t.2.2.1 t.2.2.2 :=
  ⟨h.1,h.2.1,⟨s,h.2.2.1⟩,h.2.2.2⟩

private theorem singleBound {n : ℕ} (t : ℕ × ℕ × ℕ × ℕ) (s : ℕ)
    (h : 0 < t.1+t.2.1 ∧ 0 < t.2.2.1 ∧
      (8*t.1+12*t.2.1)^2+(15*t.2.2.1)^2 = s*s ∧
      t.1^2+t.2.1^2+t.2.2.1^2+t.2.2.2^2 = n) : 0 < a n :=
  (Set.ncard_pos (finiteReps n)).mpr ⟨t,cert t s h⟩

private theorem pairBound {n : ℕ} (t u : ℕ × ℕ × ℕ × ℕ) (s r : ℕ)
    (h : t ≠ u ∧ (0 < t.1+t.2.1 ∧ 0 < t.2.2.1 ∧
      (8*t.1+12*t.2.1)^2+(15*t.2.2.1)^2 = s*s ∧
      t.1^2+t.2.1^2+t.2.2.1^2+t.2.2.2^2 = n) ∧
      (0 < u.1+u.2.1 ∧ 0 < u.2.2.1 ∧
      (8*u.1+12*u.2.1)^2+(15*u.2.2.1)^2 = r*r ∧
      u.1^2+u.2.1^2+u.2.2.1^2+u.2.2.2^2 = n)) : 2 ≤ a n :=
  (Set.one_lt_ncard_iff (finiteReps n)).mpr ⟨t,u,cert t s h.2.1,cert u r h.2.2,h.1⟩

private theorem noReps (n : ℕ) (hn : n = 1 ∨ n = 5) : a n = 0 := by
  apply (Set.ncard_eq_zero (finiteReps n)).mpr
  apply Set.eq_empty_of_forall_notMem
  rintro ⟨x,y,z,w⟩ ht
  change P n x y z w at ht
  obtain ⟨hxy,hz,⟨s,hs⟩,he⟩ := ht
  have h5 : n ≤ 5 := by omega
  have bound (u : ℕ) (hu : u^2 ≤ n) : u < 3 := by nlinarith
  have hx := bound x (by omega)
  have hy := bound y (by omega)
  have hzz := bound z (by omega)
  have hw := bound w (by omega)
  have test : ∀ i j k l : Fin 3, 0 < i.val + j.val → 0 < k.val →
      (i.val^2+j.val^2+k.val^2+l.val^2 = 1 ∨ i.val^2+j.val^2+k.val^2+l.val^2 = 5) →
      let v := (8*i.val+12*j.val)^2+(15*k.val)^2
      v = 481 ∨ v = 801 ∨ v = 964 ∨ v = 1044 := by decide
  have h := test ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hzz⟩ ⟨w,hw⟩ hxy hz (by simpa only [he] using hn)
  dsimp only at h
  rw [hs] at h
  have gap (b : ℕ) (hl : b*b < s*s) (hr : s*s < (b+1)*(b+1)) : False := by
    by_cases hb : s ≤ b
    · exact (not_lt_of_ge (Nat.mul_le_mul hb hb)) hl
    · exact (not_lt_of_ge (Nat.mul_le_mul (show b+1 ≤ s by omega) (by omega))) hr
  rcases h with h | h | h | h
  · exact gap 21 (by omega) (by omega)
  · exact gap 28 (by omega) (by omega)
  · exact gap 31 (by omega) (by omega)
  · exact gap 32 (by omega) (by omega)

private theorem small (m : ℕ) (hm : m ∈ ({3, 11, 13, 14, 15, 17, 18, 19, 21, 22, 27, 29, 30, 33, 34, 35, 37, 38, 39, 41, 43, 45, 46, 47, 49, 50, 51, 53, 54} : Finset ℕ)) :
    2 ≤ a (m) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pairBound (1, 0, 1, 1) (1, 1, 1, 0) 17 25 (by decide)
  · exact pairBound (0, 3, 1, 1) (1, 0, 1, 3) 39 17 (by decide)
  · exact pairBound (2, 2, 2, 1) (0, 2, 3, 0) 50 51 (by decide)
  · exact pairBound (0, 3, 1, 2) (0, 2, 3, 1) 39 51 (by decide)
  · exact pairBound (3, 1, 1, 2) (2, 1, 3, 1) 39 53 (by decide)
  · exact pairBound (2, 0, 2, 3) (0, 2, 3, 2) 34 51 (by decide)
  · exact pairBound (1, 0, 1, 4) (2, 1, 3, 2) 17 53 (by decide)
  · exact pairBound (0, 3, 1, 3) (1, 1, 1, 4) 39 25 (by decide)
  · exact pairBound (2, 2, 2, 3) (1, 2, 4, 0) 50 68 (by decide)
  · exact pairBound (0, 2, 3, 3) (3, 0, 3, 2) 51 51 (by decide)
  · exact pairBound (1, 0, 1, 5) (3, 1, 1, 4) 17 39 (by decide)
  · exact pairBound (3, 4, 2, 0) (5, 0, 2, 0) 78 50 (by decide)
  · exact pairBound (3, 4, 2, 1) (5, 0, 2, 1) 78 50 (by decide)
  · exact pairBound (2, 0, 2, 5) (3, 4, 2, 2) 34 78 (by decide)
  · exact pairBound (0, 5, 3, 0) (3, 0, 3, 4) 75 51 (by decide)
  · exact pairBound (0, 3, 1, 5) (0, 5, 3, 1) 39 75 (by decide)
  · exact pairBound (2, 2, 2, 5) (1, 2, 4, 4) 50 68 (by decide)
  · exact pairBound (1, 0, 1, 6) (3, 4, 2, 3) 17 78 (by decide)
  · exact pairBound (1, 1, 1, 6) (2, 1, 3, 5) 25 53 (by decide)
  · exact pairBound (0, 6, 2, 1) (4, 0, 4, 3) 78 68 (by decide)
  · exact pairBound (0, 5, 3, 3) (3, 0, 3, 5) 75 51 (by decide)
  · exact pairBound (3, 4, 2, 4) (5, 0, 2, 4) 78 50 (by decide)
  · exact pairBound (0, 3, 1, 6) (6, 1, 3, 0) 39 75 (by decide)
  · exact pairBound (3, 1, 1, 6) (6, 1, 3, 1) 39 75 (by decide)
  · exact pairBound (0, 6, 2, 3) (0, 2, 3, 6) 78 51 (by decide)
  · exact pairBound (0, 5, 3, 4) (2, 1, 3, 6) 75 53 (by decide)
  · exact pairBound (1, 0, 1, 7) (5, 0, 5, 1) 17 85 (by decide)
  · exact pairBound (6, 2, 2, 3) (1, 6, 4, 0) 78 100 (by decide)
  · exact pairBound (3, 4, 2, 5) (5, 0, 2, 5) 78 50 (by decide)

private theorem step3 (m : ℕ) (hm : m ∈ ({2, 5, 6, 7, 9, 10, 23, 25, 26, 31, 42, 55} : Finset ℕ)) :
    2 ≤ a (3^2*m) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pairBound (1, 0, 1, 4) (2, 1, 3, 2) 17 53 (by decide)
  · exact pairBound (3, 4, 2, 4) (5, 0, 2, 4) 78 50 (by decide)
  · exact pairBound (3, 4, 2, 5) (5, 0, 2, 5) 78 50 (by decide)
  · exact pairBound (5, 6, 1, 1) (2, 1, 3, 7) 113 53 (by decide)
  · exact pairBound (8, 4, 1, 0) (4, 0, 4, 7) 113 68 (by decide)
  · exact pairBound (8, 4, 1, 3) (0, 9, 3, 0) 113 117 (by decide)
  · exact pairBound (3, 1, 1, 14) (11, 2, 1, 9) 39 113 (by decide)
  · exact pairBound (8, 4, 1, 12) (3, 4, 2, 14) 113 78 (by decide)
  · exact pairBound (0, 9, 3, 12) (10, 10, 3, 5) 117 205 (by decide)
  · exact pairBound (15, 5, 5, 2) (5, 14, 7, 3) 195 233 (by decide)
  · exact pairBound (1, 18, 2, 7) (10, 10, 3, 13) 226 205 (by decide)
  · exact pairBound (3, 1, 1, 22) (10, 19, 5, 3) 39 317 (by decide)

private theorem step5 (m : ℕ) (hm : m ∈ ({2, 5, 6, 7, 9, 10, 23, 25, 26, 31, 42, 55} : Finset ℕ)) :
    2 ≤ a (5^2*m) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pairBound (0, 5, 3, 4) (2, 1, 3, 6) 75 53 (by decide)
  · exact pairBound (6, 2, 2, 9) (3, 10, 4, 0) 78 156 (by decide)
  · exact pairBound (2, 8, 1, 9) (3, 4, 2, 11) 113 78 (by decide)
  · exact pairBound (11, 2, 1, 7) (5, 5, 5, 10) 113 125 (by decide)
  · exact pairBound (8, 4, 1, 12) (3, 4, 2, 14) 113 78 (by decide)
  · exact pairBound (8, 4, 1, 13) (7, 14, 2, 1) 113 226 (by decide)
  · exact pairBound (6, 1, 3, 23) (9, 22, 3, 1) 75 339 (by decide)
  · exact pairBound (22, 4, 2, 11) (6, 24, 3, 2) 226 339 (by decide)
  · exact pairBound (10, 10, 3, 21) (21, 14, 3, 2) 205 339 (by decide)
  · exact pairBound (3, 26, 3, 9) (6, 1, 3, 27) 339 75 (by decide)
  · exact pairBound (1, 16, 3, 28) (10, 10, 3, 29) 205 205 (by decide)
  · exact pairBound (21, 14, 3, 27) (6, 23, 9, 27) 339 351 (by decide)

private theorem stepFour (m : ℕ) (hm : m ∈ ({7, 9, 23, 25, 31, 55} : Finset ℕ)) :
    2 ≤ a (4*m) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact pairBound (1, 1, 1, 5) (2, 2, 2, 4) 25 50 (by decide)
  · exact pairBound (3, 1, 1, 5) (3, 3, 3, 3) 39 75 (by decide)
  · exact pairBound (3, 1, 1, 9) (3, 7, 3, 5) 39 117 (by decide)
  · exact pairBound (9, 3, 3, 1) (5, 5, 5, 5) 117 125 (by decide)
  · exact pairBound (1, 1, 1, 11) (9, 3, 3, 5) 25 117 (by decide)
  · exact pairBound (9, 3, 3, 11) (12, 2, 6, 6) 117 150 (by decide)


-- The seed squares 9 and 25 require no extra large-prime hypothesis.
private theorem primeStep (h2 : H2) (p m : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hm : m ∈ ({1, 2, 5, 6, 7, 9, 10, 23, 25, 26, 31, 42, 55} : Finset ℕ)) :
    p^2*m ∈ ({1, 2, 5, 6, 7, 9, 10, 23, 25, 26, 31, 42, 55} : Finset ℕ) ∨ 2 ≤ a (p^2*m) := by
  by_cases hg : 7 ≤ p
  · right
    have h1 : 2 ≤ a (p^2) := by simpa using h2 p 1 hp hg (by decide)
    by_cases h9 : m = 9
    · subst m
      rw [show p^2*9 = 3^2*p^2 by ring]
      exact h1.trans (scale 3 _ (by decide))
    by_cases h25 : m = 25
    · subst m
      rw [show p^2*25 = 5^2*p^2 by ring]
      exact h1.trans (scale 5 _ (by decide))
    apply h2 p m hp hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
    omega
  have hp35 : p = 3 ∨ p = 5 := by
    have lo := hp.two_le
    have hi : p ≤ 6 := by omega
    interval_cases p <;> first | omega | exact absurd hp (by decide)
  rw [Finset.mem_insert] at hm
  rcases hp35 with rfl | rfl
  · rcases hm with rfl | hm
    · left; decide
    · exact .inr (step3 m hm)
  · rcases hm with rfl | hm
    · left; decide
    · exact .inr (step5 m hm)

private theorem core (h1 : H1) (h2 : H2) (n : ℕ) (hn : 0 < n) (h4 : ¬4 ∣ n) :
    n ∈ ({1, 2, 5, 6, 7, 9, 10, 23, 25, 26, 31, 42, 55} : Finset ℕ) ∨ 2 ≤ a n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases low : n ≤ 55
    · by_cases hm : n ∈ ({1, 2, 5, 6, 7, 9, 10, 23, 25, 26, 31, 42, 55} : Finset ℕ)
      · exact .inl hm
      right
      apply small
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
      omega
    by_cases hsq : Squarefree n
    · exact .inr (h1 n (by omega) hsq)
    rw [Nat.squarefree_iff_prime_squarefree] at hsq
    push Not at hsq
    obtain ⟨p,hp,m,he⟩ := hsq
    rw [← sq] at he
    have hp2 : p ≠ 2 := by
      intro h
      subst p
      exact h4 ⟨m,he⟩
    subst n
    have hm : 0 < m := Nat.pos_of_mul_pos_left hn
    have hlt : m < p^2*m := by
      have hp' : 2 ≤ p^2 := hp.two_le.trans (Nat.le_self_pow (by decide) p)
      have := Nat.mul_le_mul_right m hp'
      omega
    have h4m : ¬4 ∣ m := fun h => h4 (dvd_mul_of_dvd_right h _)
    rcases ih m hlt hm h4m with h | h
    · exact primeStep h2 p m hp hp2 h
    · exact .inr (h.trans (scale p m hp.pos))

private theorem seeds (n : ℕ) (hm : n ∈ ({1, 2, 5, 6, 7, 9, 10, 23, 25, 26, 31, 42, 55, 4, 20} : Finset ℕ)) :
    (n ≠ 1 → n ≠ 5 → 0 < a n) ∧ (a n = 1 →
      n ∈ ({7, 9, 23, 25, 31, 55} : Finset ℕ) ∨
      (∃ k m : ℕ, 1 ≤ k ∧ m ∈ ({1, 5} : Finset ℕ) ∧ n = 2 ^ k * m) ∨
      (∃ k m : ℕ, m ∈ ({3, 13, 21} : Finset ℕ) ∧ n = 2 ^ (2 * k + 1) * m)) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have := noReps 1 (by decide)
    exact ⟨fun _ _ => by omega, fun _ => by omega⟩
  · exact ⟨fun _ _ => singleBound (1, 0, 1, 0) 17 (by decide), fun _ => .inr (.inl ⟨1, 1, by decide, by decide, rfl⟩)⟩
  · have := noReps 5 (by decide)
    exact ⟨fun _ _ => by omega, fun _ => by omega⟩
  · exact ⟨fun _ _ => singleBound (1, 0, 1, 2) 17 (by decide), fun _ => .inr (.inr ⟨0, 3, by decide, rfl⟩)⟩
  · exact ⟨fun _ _ => singleBound (1, 1, 1, 2) 25 (by decide), fun _ => .inl (by decide)⟩
  · exact ⟨fun _ _ => singleBound (2, 0, 2, 1) 34 (by decide), fun _ => .inl (by decide)⟩
  · exact ⟨fun _ _ => singleBound (0, 3, 1, 0) 39 (by decide), fun _ => .inr (.inl ⟨1, 5, by decide, by decide, rfl⟩)⟩
  · exact ⟨fun _ _ => singleBound (2, 1, 3, 3) 53 (by decide), fun _ => .inl (by decide)⟩
  · exact ⟨fun _ _ => singleBound (1, 2, 4, 2) 68 (by decide), fun _ => .inl (by decide)⟩
  · exact ⟨fun _ _ => singleBound (0, 3, 1, 4) 39 (by decide), fun _ => .inr (.inr ⟨0, 13, by decide, rfl⟩)⟩
  · exact ⟨fun _ _ => singleBound (3, 3, 3, 2) 75 (by decide), fun _ => .inl (by decide)⟩
  · exact ⟨fun _ _ => singleBound (2, 2, 5, 3) 85 (by decide), fun _ => .inr (.inr ⟨0, 21, by decide, rfl⟩)⟩
  · exact ⟨fun _ _ => singleBound (6, 1, 3, 3) 75 (by decide), fun _ => .inl (by decide)⟩
  · exact ⟨fun _ _ => singleBound (1, 1, 1, 1) 25 (by decide), fun _ => .inr (.inl ⟨2, 1, by decide, by decide, rfl⟩)⟩
  · exact ⟨fun _ _ => singleBound (3, 1, 1, 3) 39 (by decide), fun _ => .inr (.inl ⟨2, 5, by decide, by decide, rfl⟩)⟩

private theorem descent (h1 : H1) (h2 : H2) (n : ℕ) (hn : 0 < n) :
    (n ≠ 1 → n ≠ 5 → 0 < a n) ∧ (a n = 1 →
      n ∈ ({7, 9, 23, 25, 31, 55} : Finset ℕ) ∨
      (∃ k m : ℕ, 1 ≤ k ∧ m ∈ ({1, 5} : Finset ℕ) ∧ n = 2 ^ k * m) ∨
      (∃ k m : ℕ, m ∈ ({3, 13, 21} : Finset ℕ) ∧ n = 2 ^ (2 * k + 1) * m)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h4 : 4 ∣ n
    · obtain ⟨m,rfl⟩ := h4
      by_cases hm : m = 1 ∨ m = 5
      · rcases hm with rfl | rfl
        · exact seeds 4 (by decide)
        · exact seeds 20 (by decide)
      obtain ⟨pos,rare⟩ := ih m (by omega) (by omega)
      have hp := pos (by omega) (by omega)
      have hs : a m ≤ a (4*m) := scale 2 m (by decide)
      refine ⟨fun _ _ => hp.trans_le hs, ?_⟩
      intro h
      rcases rare (by omega) with he | ⟨k,u,hk,hu,he⟩ | ⟨k,u,hu,he⟩
      · have := stepFour m he
        omega
      · right; left
        refine ⟨k+2,u,by omega,hu,?_⟩
        rw [he,pow_add]
        ring
      · right; right
        refine ⟨k+1,u,hu,?_⟩
        rw [he,show 2*(k+1)+1 = 2*k+1+2 by omega,pow_add]
        ring
    rcases core h1 h2 n hn h4 with hm | hm
    · apply seeds
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
      omega
    · exact ⟨fun _ _ => by omega, fun _ => by omega⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a273107.main := by
  intro h1 h2 n hn
  obtain ⟨pos,rare⟩ := descent h1 h2 n hn
  exact ⟨fun _ => pos (by omega) (by omega), rare⟩

end OMA.R_oeis_a273107_R1
