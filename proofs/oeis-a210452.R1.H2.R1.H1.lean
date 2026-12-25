import OMAReductions.R_oeis_a210452_R1_H2_R1

open Finset OMA.S_oeis_a210452

private lemma cover (s : Finset ℕ)
    (h : ∀ d ∈ s, d ≤ (∑ x ∈ s.filter (· < d), x) + 1) :
    ∀ t ≤ ∑ x ∈ s, x, ∃ u : Finset ℕ, u ⊆ s ∧ ∑ x ∈ u, x = t := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have hn : a ∉ s := fun h => lt_irrefl a (ha a h)
    have eq : (insert a s).filter (· < a) = s := by
      rw [filter_insert, if_neg (lt_irrefl a), filter_true_of_mem ha]
    have bound := h a (mem_insert_self _ _)
    rw [eq] at bound
    have prev := ih (by
      intro d hd
      have step := h d (mem_insert_of_mem hd)
      rw [filter_insert, if_neg (not_lt.mpr (ha d hd).le)] at step
      exact step)
    intro t ht
    rw [sum_insert hn] at ht
    by_cases small : t ≤ ∑ x ∈ s, x
    · obtain ⟨u, hu, rfl⟩ := prev t small
      exact ⟨u, hu.trans (subset_insert _ _), rfl⟩
    · obtain ⟨u, hu, he⟩ := prev (t-a) (by omega)
      refine ⟨insert a u, insert_subset_insert a hu, ?_⟩
      rw [sum_insert (fun hx => hn (hu hx)), he]
      omega

private lemma below {k : ℕ} (hk : Practical k) (d : ℕ)
    (hd : d ≤ (∑ x ∈ k.divisors, x) + 1) :
    d ≤ (∑ x ∈ k.divisors.filter (· < d), x) + 1 := by
  obtain ⟨u, hu, he⟩ := hk.2 (d-1) (by omega)
  by_cases h : d = 0
  · omega
  have sub : u ⊆ k.divisors.filter (· < d) := by
    intro x hx
    have l : x ≤ ∑ y ∈ u, y := single_le_sum (f := id) (by intros; omega) hx
    exact mem_filter.mpr ⟨hu hx, by omega⟩
  have l : ∑ x ∈ u, x ≤ ∑ x ∈ k.divisors.filter (· < d), x :=
    sum_le_sum_of_subset sub
  omega

private lemma extendPrime {k p : ℕ} (hk : Practical k) (hp : p.Prime)
    (hb : p ≤ (∑ x ∈ k.divisors, x) + 1) : Practical (k*p) := by
  have pos := Nat.mul_pos hk.1 hp.pos
  refine ⟨pos, cover _ ?_⟩
  intro d hd
  have dv := (Nat.mem_divisors.mp hd).1
  have lift : k.divisors ⊆ (k*p).divisors := by
    intro x hx
    exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (Nat.mem_divisors.mp hx).1 _, pos.ne'⟩
  have bound : ∀ e ∈ k.divisors, e ≤ (∑ x ∈ k.divisors.filter (· < e), x) + 1 := by
    intro e he
    apply below hk
    have l : e ≤ ∑ x ∈ k.divisors, x := single_le_sum (f := id) (by intros; omega) he
    omega
  by_cases h : p ∣ d
  · obtain ⟨e, rfl⟩ := h
    rw [mul_comm p e] at dv ⊢
    have he := (Nat.mul_dvd_mul_iff_right hp.pos).mp dv
    have em := Nat.mem_divisors.mpr ⟨he, hk.1.ne'⟩
    have ep := Nat.pos_of_dvd_of_pos he hk.1
    let A := k.divisors.filter (· < p)
    let B := k.divisors.filter (· < e)
    let C := B.image (· * p)
    have dis : Disjoint A C := by
      refine disjoint_left.mpr ?_
      intro x hx hC
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hC
      have yp := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (mem_filter.mp hy).1).1 hk.1
      exact (not_lt.mpr (Nat.le_mul_of_pos_left p yp)) (mem_filter.mp hx).2
    have sub : A ∪ C ⊆ (k*p).divisors.filter (· < e*p) := by
      intro x hx
      rcases mem_union.mp hx with ha | hc
      · obtain ⟨hm, hl⟩ := mem_filter.mp ha
        exact mem_filter.mpr ⟨lift hm, hl.trans_le (Nat.le_mul_of_pos_left p ep)⟩
      · obtain ⟨y, hy, rfl⟩ := mem_image.mp hc
        obtain ⟨hm, hl⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
          ⟨Nat.mul_dvd_mul_right (Nat.mem_divisors.mp hm).1 p, pos.ne'⟩,
          Nat.mul_lt_mul_of_pos_right hl hp.pos⟩
    have l : ∑ x ∈ A ∪ C, x ≤ ∑ x ∈ (k*p).divisors.filter (· < e*p), x :=
      sum_le_sum_of_subset sub
    have eq : ∑ x ∈ C, x = (∑ y ∈ B, y) * p := by
      unfold C
      rw [sum_image (by intro a _ b _ h; exact Nat.eq_of_mul_eq_mul_right hp.pos h), sum_mul]
    rw [sum_union dis, eq] at l
    have u : p ≤ (∑ x ∈ A, x) + 1 := below hk p hb
    have v : e*p ≤ ((∑ x ∈ B, x) + 1)*p := Nat.mul_le_mul_right p (bound e em)
    rw [add_mul, one_mul] at v
    omega
  · have he := (hp.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_right dv
    exact (bound d (Nat.mem_divisors.mpr ⟨he, hk.1.ne'⟩)).trans
      (Nat.add_le_add_right (sum_le_sum_of_subset (filter_subset_filter _ lift)) _)

theorem OMA.solution : OMA.R_oeis_a210452_R1_H2_R1.H1 := by
  intro k n
  induction n using Nat.recOnMul generalizing k with
  | zero => simp
  | one => intro hk _ _; simpa using hk
  | prime p hp => exact fun hk _ h => extendPrime hk hp (h p hp dvd_rfl)
  | mul a b ia ib =>
    intro hk hn h
    have ha : 0 < a := Nat.pos_of_ne_zero (fun h => by simp [h] at hn)
    have hb : 0 < b := Nat.pos_of_ne_zero (fun h => by simp [h] at hn)
    rw [← mul_assoc]
    apply ib (k*a) (ia k hk ha (fun p hp hd => h p hp (dvd_mul_of_dvd_left hd _))) hb
    intro p hp hd
    apply (h p hp (dvd_mul_of_dvd_right hd _)).trans
    apply Nat.add_le_add_right
    apply sum_le_sum_of_subset
    intro x hx
    exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (Nat.mem_divisors.mp hx).1 _,
      (Nat.mul_pos hk.1 ha).ne'⟩
