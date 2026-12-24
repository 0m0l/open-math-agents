import OMAReductions.R_Erdos287_erdos_287_R2_H3_R1

theorem OMA.solution : OMA.R_Erdos287_erdos_287_R2_H3_R1.H2 := by
  intro m k s hs hb he i
  rintro ⟨p, hp, h7, h11, hm, hi⟩
  let S := Finset.univ.image s
  have bounds (x : ℕ) (hx : x ∈ S) : 0 < x ∧ x < 4 * p := by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    have := hb j
    omega
  have casesP (x : ℕ) (hx : x ∈ S) (hd : p ∣ x) :
      x = p ∨ x = 2*p ∨ x = 3*p := by
    obtain ⟨n, rfl⟩ := hd
    have h := bounds _ hx
    have hn : n < 4 := Nat.lt_of_mul_lt_mul_left (by rw [mul_comm 4] at h; exact h.2)
    have hn0 : n ≠ 0 := by intro e; rw [e,mul_zero] at h; omega
    interval_cases n <;> simp_all only [mul_one, mul_comm p 2, mul_comm p 3, true_or, or_true] <;> omega
  let r (x : ℕ) : ℝ := if p ∣ x then 0 else 6 * (p : ℝ) / x
  have remSum (T : Finset ℕ) (ht : T ⊆ S) :
      ∃ a d : ℕ, ¬ p ∣ d ∧ (∑ x ∈ T, r x) * d = (p : ℝ) * a := by
    induction T using Finset.induction_on with
    | empty => exact ⟨0, 1, hp.not_dvd_one, by simp⟩
    | @insert x T hx ih =>
      obtain ⟨a,d,hd,ha⟩ := ih (Finset.insert_subset_iff.mp ht).2
      rw [Finset.sum_insert hx]
      by_cases h : p ∣ x
      · exact ⟨a,d,hd,by simpa [r,h] using ha⟩
      have hpos := (bounds x (ht (Finset.mem_insert_self _ _))).1
      have hn : (x : ℝ) ≠ 0 := by positivity
      refine ⟨6*d+a*x,d*x,fun e => (hp.dvd_mul.mp e).elim hd h, ?_⟩
      rw [show r x = 6 * (p : ℝ) / x by simp [r,h]]
      push_cast
      rw [add_mul, ← mul_assoc (∑ y ∈ T, r y), ha]
      field_simp
      <;> ring
  obtain ⟨a,d,hd,ha⟩ := remSum S (Finset.Subset.refl _)
  let w : ℕ := (if p ∈ S then 6 else 0) + (if 2*p ∈ S then 3 else 0) +
    (if 3*p ∈ S then 2 else 0)
  have eq : (6 : ℝ) * p = (w : ℝ) + ∑ x ∈ S, r x := by
    have hS : (∑ x ∈ S, 1 / (x : ℝ)) = 1 := by
      unfold S
      rw [Finset.sum_image hs.injective.injOn]
      exact he
    calc
      _ = ∑ x ∈ S, 6 * (p : ℝ) * (1 / (x : ℝ)) := by rw [← Finset.mul_sum,hS,mul_one]
      _ = ∑ x ∈ S, ((if x = p then (6 : ℝ) else 0) +
          (if x = 2*p then 3 else 0) + (if x = 3*p then 2 else 0) + r x) := by
        apply Finset.sum_congr rfl
        intro x hx
        have pn : (p : ℝ) ≠ 0 := by positivity
        by_cases h : p ∣ x
        · rcases casesP x hx h with e|e|e <;> subst x <;>
            simp [r,h,show p ≠ 2*p by omega,show p ≠ 3*p by omega,
              show 2*p ≠ p by omega,show 3*p ≠ p by omega,show 2*p ≠ 3*p by omega,
              show 3*p ≠ 2*p by omega] <;> field_simp <;> ring
        · have h1 : x ≠ p := by rintro rfl; exact h (dvd_refl _)
          have h2 : x ≠ 2*p := by rintro rfl; exact h (dvd_mul_left _ _)
          have h3 : x ≠ 3*p := by rintro rfl; exact h (dvd_mul_left _ _)
          simp [h1,h2,h3,r,h,div_eq_mul_inv]
      _ = _ := by simp [Finset.sum_add_distrib,w]
  have en : 6*p*d = w*d + p*a := by
    have e := congrArg (fun t : ℝ => t * d) eq
    change 6 * (p : ℝ) * d = (w + ∑ x ∈ S, r x) * d at e
    rw [add_mul,ha] at e
    exact_mod_cast e
  have hw : p ∣ w := by
    have e : p ∣ w*d + p*a := en ▸ dvd_mul_of_dvd_left (dvd_mul_left p 6) d
    exact (hp.dvd_mul.mp ((Nat.dvd_add_left (dvd_mul_right p a)).mp e)).resolve_right hd
  have mem : s i ∈ S := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hm' : p ∈ S ∨ 2*p ∈ S ∨ 3*p ∈ S := by
    rcases casesP _ mem hi with e|e|e <;> rw [e] at mem <;> tauto
  have small : 0 < w ∧ w ≤ 11 ∧ w ≠ 7 := by
    unfold w
    split_ifs <;> first | omega | tauto
  have hp7 : p ≠ 8 ∧ p ≠ 9 ∧ p ≠ 10 := by
    constructor
    · rintro rfl; revert hp; decide
    constructor <;> rintro rfl <;> revert hp <;> decide
  obtain ⟨n,hn⟩ := hw
  have nlt : n < 2 := Nat.lt_of_mul_lt_mul_left (show p*n < p*2 by omega)
  interval_cases n <;> simp at hn <;> omega
