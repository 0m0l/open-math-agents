import OMAReductions.R_oeis_a390730_R1_H3_R1

/-!
# Squarefree descent and a divisor obstruction for the coprime-to-25-and-49 branch

Write n = 4m. On squarefree indices a, H1 asks for a tuple with enough
divisor sum to absorb every prime up to sqrt(a), with a finite relaxation.
H2 only concerns one prime square over a squarefree index. It requires
an explicit divisor gap on every tuple before a new representation is needed.
The gap criterion below is an equivalence, including for repeated factors.
Larger prime squares are restored first, so all subsequent lifts are automatic.
-/
-- Credit: @qtyan0721

namespace OMA.R_oeis_a390730_R1_H3_R1_H1_R1

open OMA.S_oeis_a390730

/-- Squarefree bases. The lower bound on divisor sums is relaxed through 10815. -/
def H1 : Prop := ∀ a : ℕ, Squarefree a →
    (a % 12 = 3 ∨ a % 12 = 6 ∨ a % 12 = 7 ∨ a % 12 = 11) →
    ∃ w x y z : ℕ, a = w^2+x^2+y^2+z^2 ∧
      ∀ t ∈ [w,x,y,z], t = 0 ∨ (IsPractical (4*t) ∧
        (a ≤ 10815 ∨ a ≤ ((∑ i ∈ (4*t).divisors, i) + 1)^2))

/-- Single obstructed lifts. Each old tuple exhibits a gap at a factor of p*t. -/
def H2 : Prop := ∀ a p : ℕ, Squarefree a →
    (a % 12 = 3 ∨ a % 12 = 6 ∨ a % 12 = 7 ∨ a % 12 = 11) →
    p.Prime → 11 ≤ p → (a ≤ 10815 ∨ a ≤ (p-1)^2) →
    (∀ w x y z : ℕ, a = w^2+x^2+y^2+z^2 →
      ∃ t ∈ [w,x,y,z], 0 < t ∧ ∃ b d : ℕ, p*t = b*d ∧ 1 < d ∧
        (∑ i ∈ (4*b).divisors, i) + 1 < d.minFac) →
    ∃ w x y z : ℕ, p^2*a = w^2+x^2+y^2+z^2 ∧
      ∀ t ∈ [w,x,y,z], t = 0 ∨ (IsPractical (4*t) ∧ p ≤ (∑ i ∈ (4*t).divisors, i) + 1)

section Descent

private lemma term_le {s : Finset ℕ} {i n : ℕ} (hi : i ∈ s)
    (h : ∑ j ∈ s, j = n) : i ≤ n := by
  rw [← h]
  exact Finset.single_le_sum (f := fun j : ℕ => j) (fun _ _ => Nat.zero_le _) hi

private lemma cover {M : ℕ} (hM : IsPractical M) {n : ℕ} (hn : n < (∑ i ∈ M.divisors, i) + 1) :
    ∃ s ⊆ M.divisors, ∑ i ∈ s, i = n := by
  have aux (t : Finset ℕ) (ht : t ⊆ M.divisors)
      (init : ∀ a ∈ t, ∀ b ∈ M.divisors, b < a → b ∈ t)
      (m : ℕ) (hm : m ≤ ∑ i ∈ t, i) : ∃ s ⊆ t, ∑ i ∈ s, i = m := by
    induction t using Finset.induction_on_max generalizing m with
    | empty =>
      simp only [Finset.sum_empty] at hm
      exact ⟨∅, (fun _ h => h), by simp [Nat.eq_zero_of_le_zero hm]⟩
    | insert a t ha ih =>
      have ha' : a ∉ t := fun h => (lt_irrefl a) (ha a h)
      have haM := ht (Finset.mem_insert_self a t)
      rw [Finset.sum_insert ha'] at hm
      by_cases hma : m < a
      · obtain ⟨s, hs, e⟩ := hM.2 m
          (hma.le.trans (Nat.le_of_dvd hM.1 (Nat.dvd_of_mem_divisors haM)))
        exact ⟨s, fun b hb => init a (Finset.mem_insert_self a t) b (hs hb)
          (lt_of_le_of_lt (term_le hb e) hma), e⟩
      · have ht' : t ⊆ M.divisors := fun b hb => ht (Finset.mem_insert_of_mem hb)
        have low : ∀ j ∈ t, ∀ b ∈ M.divisors, b < j → b ∈ t := by
          intro j hj b hb hbj
          have hba := hbj.trans (ha j hj)
          exact (Finset.mem_insert.mp
            (init a (Finset.mem_insert_self a t) b hb hba)).resolve_left hba.ne
        obtain ⟨s, hs, e⟩ := ih ht' low (m-a) (by omega)
        refine ⟨insert a s, Finset.insert_subset_insert a hs, ?_⟩
        rw [Finset.sum_insert (show a ∉ s from fun h => ha' (hs h)), e]
        omega
  exact aux M.divisors (fun _ h => h) (fun _ _ _ hb _ => hb) n
    (by omega)

private lemma extend {M k : ℕ} (hM : IsPractical M) (hk : 0 < k)
    (hs : k ≤ (∑ i ∈ M.divisors, i) + 1) : IsPractical (k * M) := by
  have pos := Nat.mul_pos hk hM.1
  refine ⟨pos, ?_⟩
  intro n hn
  obtain ⟨s, h, e⟩ := cover hM (lt_of_lt_of_le (Nat.mod_lt n hk) hs)
  obtain ⟨t, g, f⟩ := hM.2 (n / k) (Nat.div_le_of_le_mul (by
    simpa [Nat.mul_comm] using hn))
  refine ⟨s ∪ t.image (k * ·), ?_, ?_⟩
  · intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · exact Nat.mem_divisors.mpr ⟨dvd_trans (Nat.dvd_of_mem_divisors (h hi))
        (dvd_mul_left M k), pos.ne'⟩
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hi
      exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left k (Nat.dvd_of_mem_divisors (g hb)),
        pos.ne'⟩
  · have hd : Disjoint s (t.image (k * ·)) := by
      rw [Finset.disjoint_left]
      intro i hi hit
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hit
      exact (not_lt_of_ge (Nat.le_mul_of_pos_right k (Nat.pos_of_mem_divisors (g hb))))
        (lt_of_le_of_lt (term_le hi e) (Nat.mod_lt n hk))
    rw [Finset.sum_union hd, Finset.sum_image, ← Finset.mul_sum, e, f, Nat.mod_add_div]
    exact fun _ _ _ _ h' => Nat.eq_of_mul_eq_mul_left hk h'


private lemma practical4 : IsPractical 4 := by
  refine ⟨by decide, ?_⟩
  have hall : ∀ i : Fin 5, ∃ s ⊆ (4 : ℕ).divisors, ∑ j ∈ s,j = i.val := by decide +kernel
  exact fun i hi => hall ⟨i,by omega⟩

theorem next_prime {a y : ℕ} (h : IsPractical (a*y)) (hy : y ≠ 1) :
    y.minFac ≤ (∑ i ∈ a.divisors, i) + 1 := by
  have ha := Nat.pos_of_mul_pos_right h.1
  have hp := Nat.pos_of_mul_pos_left h.1
  have hi := (Nat.minFac_le hp).trans (Nat.le_mul_of_pos_left y ha)
  obtain ⟨s, hs, he⟩ := h.2 (y.minFac-1) (by omega)
  have sub : s ⊆ a.divisors := by
    intro i hi
    have pos := Nat.pos_of_mem_divisors (hs hi)
    have ht := term_le hi he
    have hq := (Nat.minFac_prime hy).pos
    have co := Nat.coprime_of_lt_minFac (n:=y) pos.ne' (by omega)
    exact Nat.mem_divisors.mpr ⟨co.symm.dvd_of_dvd_mul_right
      (Nat.dvd_of_mem_divisors (hs hi)), ha.ne'⟩
  have := Finset.sum_le_sum_of_subset (f:=fun i : ℕ => i) sub
  omega


/-- A test on the factors of u alone. The initial factor 4 stays fixed. -/
theorem factor_test {u : ℕ} (hu : 0 < u) :
    IsPractical (4*u) ↔ ∀ b d : ℕ, u = b*d → 1 < d →
      d.minFac ≤ (∑ i ∈ (4*b).divisors, i) + 1 := by
  constructor
  · intro h b d he hd
    rw [he, ← mul_assoc] at h
    exact next_prime h hd.ne'
  intro h
  have aux (d b : ℕ) (he : u = b*d) (hw : IsPractical (4*b)) : IsPractical (4*u) := by
    induction d using Nat.strong_induction_on generalizing b with
    | h d ih =>
      by_cases hd : d = 1
      · rwa [he, hd, mul_one]
      have hd0 : 0 < d := Nat.pos_of_mul_pos_left (he ▸ hu : 0 < b*d)
      have hp := Nat.minFac_prime hd
      have he' : u = (d.minFac*b)*(d/d.minFac) := by
        rw [show d.minFac*b*(d/d.minFac) = b*(d/d.minFac*d.minFac) by ring,
          Nat.div_mul_cancel (Nat.minFac_dvd d), ← he]
      apply ih _ (Nat.div_lt_self hd0 hp.one_lt) _ he'
      rw [Nat.mul_left_comm]
      exact extend hw hp.pos (h b d he (by omega))
  exact aux u 1 (one_mul u).symm (by simpa using practical4)

private lemma self_bound {m : ℕ} (hm : 0 < m) : m ≤ (∑ i ∈ m.divisors, i) + 1 := by
  exact (term_le (Nat.mem_divisors.mpr ⟨dvd_refl m,hm.ne'⟩) rfl).trans (Nat.le_succ _)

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



private lemma lift_root {p t : ℕ} (hp : 0 < p)
    (h : t = 0 ∨ (IsPractical (4*t) ∧ p ≤ (∑ i ∈ (4*t).divisors, i) + 1)) :
    t = 0 ∨ IsPractical (4*(p*t)) := by
  rw [Nat.mul_left_comm]
  exact h.imp_right fun ht => extend ht.1 hp ht.2

private lemma rescale {a p k : ℕ} (hk : k ≤ p)
    (h : ∃ w x y z : ℕ, a = w^2+x^2+y^2+z^2 ∧
      ∀ t ∈ [w,x,y,z], t = 0 ∨ IsPractical (4*(p*t))) :
    ∃ w x y z : ℕ, p^2*a = w^2+x^2+y^2+z^2 ∧
      ∀ t ∈ [w,x,y,z], t = 0 ∨ (IsPractical (4*t) ∧ k ≤ (∑ i ∈ (4*t).divisors, i) + 1) := by
  obtain ⟨w,x,y,z,he,hr⟩ := h
  refine ⟨p*w,p*x,p*y,p*z,by rw [he];ring,?_⟩
  have aux (t : ℕ) (ht : t ∈ [w,x,y,z]) :
      p*t = 0 ∨ (IsPractical (4*(p*t)) ∧ k ≤ (∑ i ∈ (4*(p*t)).divisors, i) + 1) := by
    rcases hr t ht with ht | ht
    · exact Or.inl (by rw [ht,mul_zero])
    by_cases h0 : t = 0
    · exact Or.inl (by rw [h0,mul_zero])
    have := Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero h0)
    exact Or.inr ⟨ht, le_trans (by omega) (self_bound ht.1)⟩
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> apply aux <;> simp


private lemma first_lift (h1 : H1) (h2 : H2) {a p k : ℕ} (hs : Squarefree a)
    (ha : (a % 12 = 3 ∨ a % 12 = 6 ∨ a % 12 = 7 ∨ a % 12 = 11))
    (hp : p.Prime) (hp11 : 11 ≤ p) (hk : k ≤ p) :
    ∃ w x y z : ℕ, p^2*a = w^2+x^2+y^2+z^2 ∧
      ∀ t ∈ [w,x,y,z], t = 0 ∨ (IsPractical (4*t) ∧ k ≤ (∑ i ∈ (4*t).divisors, i) + 1) := by
  by_cases he : ∃ w x y z : ℕ, a = w^2+x^2+y^2+z^2 ∧
      ∀ t ∈ [w,x,y,z], t = 0 ∨ IsPractical (4*(p*t))
  · exact rescale hk he
  have cut : a ≤ 10815 ∨ a ≤ (p-1)^2 := by
    by_contra! hc
    apply he
    obtain ⟨w,x,y,z,h,hr⟩ := h1 a hs ha
    refine ⟨w,x,y,z,h,?_⟩
    intro t ht
    apply lift_root hp.pos
    rcases hr t ht with ht0 | ⟨ht',hle⟩
    · exact Or.inl ht0
    right
    refine ⟨ht',?_⟩
    by_contra! hu
    exact (not_le_of_gt hc.2) ((hle.resolve_left (not_le_of_gt hc.1)).trans
      (Nat.pow_le_pow_left (by omega) 2))
  have gaps : ∀ w x y z : ℕ, a = w^2+x^2+y^2+z^2 →
      ∃ t ∈ [w,x,y,z], 0 < t ∧ ∃ b d : ℕ, p*t = b*d ∧ 1 < d ∧
        (∑ i ∈ (4*b).divisors, i) + 1 < d.minFac := by
    intro w x y z h
    by_contra bad
    apply he
    refine ⟨w,x,y,z,h,?_⟩
    intro t ht
    by_cases ht0 : t = 0
    · exact Or.inl ht0
    have hpos := Nat.pos_of_ne_zero ht0
    right
    apply (factor_test (Nat.mul_pos hp.pos hpos)).mpr
    intro b d hd hgt
    exact le_of_not_gt fun hbad => bad ⟨t,ht,hpos,b,d,hd,hgt,hbad⟩
  obtain ⟨w,x,y,z,h,hr⟩ := h2 a p hs ha hp hp11 cut gaps
  exact ⟨w,x,y,z,h,fun t ht => (hr t ht).imp_right (fun q => ⟨q.1,hk.trans q.2⟩)⟩

private lemma descend (h1 : H1) (h2 : H2) (n : ℕ) (hn : ¬Squarefree n)
    (hr : (n % 12 = 3 ∨ n % 12 = 6 ∨ n % 12 = 7 ∨ n % 12 = 11))
    (hmin11 : ∀ q : ℕ, q.Prime → q^2 ∣ n → 11 ≤ q)
    (k : ℕ) (hk : ∀ q : ℕ, q.Prime → q^2 ∣ n → k ≤ q) :
    ∃ w x y z : ℕ, n = w^2+x^2+y^2+z^2 ∧
      ∀ t ∈ [w,x,y,z], t = 0 ∨ (IsPractical (4*t) ∧ k ≤ (∑ i ∈ (4*t).divisors, i) + 1) := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    obtain ⟨p,a,hp,rfl,hmin⟩ := split_least hn
    have hk' := hk p hp (dvd_mul_right _ _)
    have hp11 := hmin11 p hp (dvd_mul_right _ _)
    have hmod : p^2 % 12 = 1 := by
      have h2' : ¬ 2 ∣ p := fun hd => absurd
        ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 2) hp).mp hd) (by omega)
      have h3' : ¬ 3 ∣ p := fun hd => absurd
        ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp hd) (by omega)
      have h : p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by omega
      rw [sq, Nat.mul_mod]
      rcases h with e | e | e | e <;> rw [e]
    simp only [Nat.mul_mod (p^2) a 12, hmod, one_mul, Nat.mod_mod] at hr
    by_cases hs : Squarefree a
    · exact first_lift h1 h2 hs hr hp hp11 hk'
    have hlt : a < p^2*a := by
      have ht : 1 < p^2 := lt_of_lt_of_le (show 1 < 2^2 by decide)
        (Nat.pow_le_pow_left hp.two_le 2)
      simpa using Nat.mul_lt_mul_of_pos_right ht (show 0 < a by omega)
    have hm (q : ℕ) (hq : q.Prime) (hd : q^2 ∣ a) :=
      hmin q hq (dvd_mul_of_dvd_right hd (p^2))
    obtain ⟨w,x,y,z,h,ht⟩ := ih a hlt hs hr
      (fun q hq hd => hp11.trans (hm q hq hd)) p hm
    exact rescale hk' ⟨w,x,y,z,h,fun t ht' => lift_root hp.pos (ht t ht')⟩

end Descent

theorem main : H1 → H2 → OMA.R_oeis_a390730_R1_H3_R1.H1 := by
  intro h1 h2 n _ h9 hr h25 h49
  have hn : n = 4*(n/4) := by omega
  have hm : (n/4 % 12 = 3 ∨ n/4 % 12 = 6 ∨ n/4 % 12 = 7 ∨ n/4 % 12 = 11) := by omega
  have low (q : ℕ) (hq : q.Prime) (hd : q^2 ∣ n/4) : 11 ≤ q := by
    have hd' : q^2 ∣ n := dvd_trans hd ⟨4, by omega⟩
    by_contra! h
    have hc : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨
        q = 6 ∨ q = 7 ∨ q = 8 ∨ q = 9 ∨ q = 10 := by omega
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      norm_num at hq <;> norm_num at hd hd' <;> omega
  have rep : ∃ w x y z : ℕ, n/4 = w^2+x^2+y^2+z^2 ∧
      ∀ t ∈ [w,x,y,z], t = 0 ∨ IsPractical (4*t) := by
    by_cases hs : Squarefree (n/4)
    · obtain ⟨w,x,y,z,e,h⟩ := h1 _ hs hm
      exact ⟨w,x,y,z,e,fun t ht => (h t ht).imp_right And.left⟩
    obtain ⟨w,x,y,z,e,h⟩ := descend h1 h2 _ hs hm low 0 (fun _ _ _ => Nat.zero_le _)
    exact ⟨w,x,y,z,e,fun t ht => (h t ht).imp_right And.left⟩
  obtain ⟨w,x,y,z,e,h⟩ := rep
  have good (t : ℕ) (ht : t ∈ [w,x,y,z]) : 2*t ∈ S := by
    change 2*(2*t) = 0 ∨ IsPractical (2*(2*t))
    rw [← mul_assoc]
    exact (h t ht).imp_left fun hz => by rw [hz,mul_zero]
  refine ⟨2*w,good w (by simp),2*x,good x (by simp),2*y,good y (by simp),
    2*z,good z (by simp),?_⟩
  calc
    n = 4*(w^2+x^2+y^2+z^2) := hn.trans (congrArg (4*·) e)
    _ = _ := by ring

end OMA.R_oeis_a390730_R1_H3_R1_H1_R1
