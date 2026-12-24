import OMAReductions.R_oeis_a069056_R1_H2_R1

-- Reduction oeis-a069056.R1.H2.R1.H1.R1 of step oeis-a069056.R1.H2.R1.H1
-- Credit: @Deldor14
-- The order argument adapts the parent reduction by @rongou to a variable predecessor.

namespace OMA.R_oeis_a069056_R1_H2_R1_H1_R1

/-- A cyclotomic divisor cannot be too close below the argument. -/
lemma below {n d : ℕ} (h : d ∣ n^2+n+1) (le : d ≤ n) :
    d ≤ (n-d)^2+(n-d)+1 := by
  have he : n^2+n+1 = d*(n+(n-d)+1)+((n-d)^2+(n-d)+1) := by
    generalize hb : n-d = b
    have hn : n = d + b := by omega
    rw [hn]
    ring
  rw [he] at h
  exact Nat.le_of_dvd (by positivity) ((Nat.dvd_add_right (dvd_mul_right d _)).mp h)

/-- Above the argument use the second root, obtained by reflection. -/
lemma above {n d : ℕ} (h : d ∣ n^2+n+1) (lt : n < d) :
    d ≤ (d-n-1)^2+(d-n-1)+1 := by
  let b := d-n-1
  have he : n^2+n+1 + d*b = b^2+b+1 + d*n := by
    have hd : d = n+b+1 := by dsimp [b]; omega
    rw [hd]
    ring
  have hs := dvd_add h (dvd_mul_right d b)
  rw [he] at hs
  exact Nat.le_of_dvd (by positivity) ((Nat.dvd_add_left (dvd_mul_right d n)).mp hs)

lemma cube {n : ℕ} (hn : 1 ≤ n) : n^3-1 = (n-1)*(n^2+n+1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show (1+k)^3 = (1+k-1)*((1+k)^2+(1+k)+1)+1 by
    rw [Nat.add_sub_cancel_left]; ring]
  omega

/-- An incoming edge from a smaller prime forces order three. -/
lemma incoming {m a : ℕ} (pm : m.Prime) (pa : a.Prime) (lt : a < m)
    (h : m ∣ a^3-1) : m ∣ a^2+a+1 ∧ 3 ∣ m-1 := by
  have nd : ¬ m ∣ a-1 := by
    intro hd
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt pa.one_lt) hd
    omega
  have ha := pa.one_le
  refine ⟨(pm.dvd_mul.mp (by rwa [← cube ha])).resolve_left nd, ?_⟩
  let _ : Fact m.Prime := ⟨pm⟩
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hp : (a : ZMod m)^3 = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff (a^3) 1 m).2
      ((Nat.modEq_iff_dvd' (Nat.one_le_pow 3 a ha)).2 h).symm
  have hn : (a : ZMod m) ≠ 1 := by
    intro e
    apply nd
    exact (Nat.modEq_iff_dvd' ha).mp
      ((ZMod.natCast_eq_natCast_iff 1 a m).mp (by simpa using e.symm))
  have hz : (a : ZMod m) ≠ 0 := by
    intro e
    simp [e] at hp
  have ho : orderOf (a : ZMod m) = 3 := orderOf_eq_prime hp hn
  exact ho ▸ ZMod.orderOf_dvd_card_sub_one hz

/-- Smooth case. Every prime factor of the cofactor after removing 3
lies below the lower gap. Find a finite path above the record. -/
def H1 : Prop :=
  ∀ m a B : ℕ, m.Prime → 127 ≤ m → 3 ∣ m-1 → a.Prime → a < m →
    m ∣ a^2+a+1 → m ≤ (m-a-1)^2+(m-a-1)+1 →
    m^2+m+1 = 3*B →
    (∀ r : ℕ, r.Prime → r ∣ B → 3*r ≤ m ∧ 3*r ≤ (m-3*r)^2+(m-3*r)+1) →
    ∃ q : ℕ, m < q ∧ Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ∣ x^3-1) m q

/-- Balanced case. The cofactor has a prime times an integer, both
strictly between m/3 and m, with forbidden intervals at both ends. -/
def H2 : Prop :=
  ∀ m a r b : ℕ, m.Prime → 127 ≤ m → 3 ∣ m-1 → a.Prime → a < m →
    m ∣ a^2+a+1 → m ≤ (m-a-1)^2+(m-a-1)+1 →
    r.Prime → m^2+m+1 = 3*r*b →
    (∀ t : ℕ, t = r ∨ t = b → m < 3*t ∧ t < m ∧
      t ≤ (m-t)^2+(m-t)+1 ∧ 3*t ≤ (3*t-m-1)^2+(3*t-m-1)+1) →
    ∃ q : ℕ, m < q ∧ Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ∣ x^3-1) m q

lemma balance {m r b : ℕ} (hm : 127 ≤ m) (hm3 : 3 ∣ m-1)
    (eq : m^2+m+1 = 3*r*b) (hr : m < 3*r) (le : r ≤ m) :
    m < 3*b ∧ b < m := by
  have gap : m+2 ≤ 3*r := by omega
  constructor
  · by_contra! h
    nlinarith [Nat.mul_le_mul le h]
  · by_contra! h
    nlinarith [Nat.mul_le_mul gap h]

theorem main : H1 → H2 → OMA.R_oeis_a069056_R1_H2_R1.H1 := by
  classical
  intro small large P primes seeds closed
  let S := P.filter (fun m => ∃ a ∈ P, a < m ∧ m ∣ a^3-1)
  have h19 := seeds (show 19 ∈ ({2,3,7,19} : Finset ℕ) by decide)
  have h127 : 127 ∈ S := Finset.mem_filter.mpr
    ⟨closed 19 h19 127 (by decide) (by decide),19,h19,by decide,by decide⟩
  let ne : S.Nonempty := ⟨127,h127⟩
  let m := S.max' ne
  have hm : 127 ≤ m := Finset.le_max' S 127 h127
  obtain ⟨hmP,a,haP,lt,edge⟩ := Finset.mem_filter.mp (S.max'_mem ne)
  have pm : m.Prime := primes _ hmP
  have pa := primes a haP
  have bound (p : ℕ) (hp : p ∈ P) (low : p ≤ m) (q : ℕ)
      (pq : q.Prime) (hd : q ∣ p^3-1) : q ∈ P ∧ q ≤ m := by
    have mem := closed p hp q pq hd
    refine ⟨mem, ?_⟩
    by_cases h : p < q
    · exact Finset.le_max' S q (Finset.mem_filter.mpr ⟨mem,p,hp,h,hd⟩)
    · omega
  have trapped (q : ℕ) (path : Relation.ReflTransGen
      (fun x y : ℕ => y.Prime ∧ y ∣ x^3-1) m q) : q ∈ P ∧ q ≤ m := by
    induction path with
    | refl => exact ⟨hmP,le_rfl⟩
    | tail _ step ih => exact bound _ ih.1 ih.2 _ step.1 step.2
  obtain ⟨hd,h3⟩ := incoming pm pa lt edge
  have gap := above hd lt
  have third : 3 ∣ m^2+m+1 := by
    obtain ⟨k,hk⟩ := h3
    have he : m = 3*k+1 := by omega
    exact ⟨3*k^2+3*k+1, by rw [he]; ring⟩
  obtain ⟨B,hB⟩ := third
  have div (r : ℕ) (hr : r ∣ B) : 3*r ∣ m^2+m+1 := by
    rw [hB]
    exact Nat.mul_dvd_mul_left 3 hr
  by_cases hs : ∀ r : ℕ, r.Prime → r ∣ B → 3*r ≤ m
  · obtain ⟨q,hq,path⟩ := small m a B pm hm h3 pa lt hd gap hB
      (fun r pr hr => ⟨hs r pr hr, below (div r hr) (hs r pr hr)⟩)
    exact hq.not_ge (trapped q path).2
  · push Not at hs
    obtain ⟨r,pr,hr,high⟩ := hs
    have dr : r ∣ m^2+m+1 := (dvd_mul_left r 3).trans (div r hr)
    have le := (bound m hmP le_rfl r pr (by
      rw [cube pm.one_le]
      exact dvd_mul_of_dvd_right dr _)).2
    obtain ⟨b,hb⟩ := hr
    have eq : m^2+m+1 = 3*r*b := by rw [hB,hb,mul_assoc]
    obtain ⟨hiB,loB⟩ := balance hm h3 eq high le
    have eq' : m^2+m+1 = 3*b*r := by rw [eq]; ring
    have loR := (balance hm h3 eq' hiB loB.le).2
    obtain ⟨q,hq,path⟩ := large m a r b pm hm h3 pa lt hd gap pr eq (by
      intro t ht
      have limits : m < 3*t ∧ t < m ∧ 3*t ∣ m^2+m+1 := by
        rcases ht with rfl | rfl
        · exact ⟨high,loR,b,eq⟩
        · exact ⟨hiB,loB,r,eq'⟩
      obtain ⟨highT,lowT,dt⟩ := limits
      exact ⟨highT,lowT,below ((dvd_mul_left t 3).trans dt) lowT.le,above dt highT⟩)
    exact hq.not_ge (trapped q path).2

end OMA.R_oeis_a069056_R1_H2_R1_H1_R1
