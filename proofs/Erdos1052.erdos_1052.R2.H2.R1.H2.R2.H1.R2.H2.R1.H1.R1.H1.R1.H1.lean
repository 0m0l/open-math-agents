import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H1_R1_H1_R1
import Mathlib

private def edge (S : Finset ℕ) (x y : ℕ) : Prop :=
  x ∈ S ∧ y ∈ S ∧ x < y ∧ x ∣ y + 1

private lemma last_branch {S : Finset ℕ} (hu : Relator.RightUnique (edge S))
    {p q r : ℕ} (hp : edge S p r) (hq : edge S q r)
    (h : Relation.ReflTransGen (edge S) p q) : p = q := by
  rcases h.cases_head with he | ⟨z, hz, h'⟩
  · exact he
  have hr : r = z := hu hp hz
  have hzq : z ≤ q := by
    clear hq h
    induction h' with
    | refl => exact le_rfl
    | tail _ ht ih => exact ih.trans ht.2.2.1.le
  exact False.elim (hq.2.2.1.not_ge (hr ▸ hzq))

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H1_R1_H1_R1.H1 := by
  classical
  intro a e u S ha he hs bal r hr
  have neTwo (p) (hp : p ∈ S) : p ≠ 2 := by
    rintro rfl
    exact (hs 2 hp).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _)
  -- Two different successors would contribute two copies of x on the left.
  have hu : Relator.RightUnique (edge S) := by
    intro x y z hy hz
    by_contra hne
    have hx := hy.1
    have px := (hs x hx).1
    have twice : x * x ∣ ∏ t ∈ S, (1 + t) := by
      rw [← Finset.mul_prod_erase S _ hy.2.1]
      refine mul_dvd_mul (by rw [add_comm]; exact hy.2.2.2) ?_
      exact dvd_trans (show x ∣ 1 + z by rw [add_comm]; exact hz.2.2.2)
        (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨Ne.symm hne, hz.2.1⟩))
    have hd := dvd_mul_of_dvd_right twice u
    rw [bal, ← Finset.mul_prod_erase S (fun t => t) hx, mul_left_comm] at hd
    have hd' := Nat.dvd_of_mul_dvd_mul_left px.pos hd
    have h2 : ¬ x ∣ 2 := fun d => neTwo x hx ((Nat.prime_dvd_prime_iff_eq px Nat.prime_two).mp d)
    have ht := (px.dvd_mul.mp hd').resolve_left
      (fun h => (px.dvd_mul.mp h).elim h2 (hs x hx).2)
    obtain ⟨t, ht, hd⟩ := (px.prime.dvd_finsetProd_iff (fun t => t)).mp ht
    exact (Finset.mem_erase.mp ht).1
      ((Nat.prime_dvd_prime_iff_eq px (hs t (Finset.mem_erase.mp ht).2).1).mp hd).symm
  -- Every nonterminal vertex has a smaller predecessor in S.
  have descend (p : ℕ) (hp : p ∈ S) :
      ∃ x ∈ S, (3 ∣ x + 1 ∨ ∃ k : ℕ, x + 1 = 2 ^ k) ∧
        Relation.ReflTransGen (edge S) x p := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      by_cases h3 : 3 ∣ p + 1
      · exact ⟨p, hp, .inl h3, .refl⟩
      by_cases hpow : ∃ k : ℕ, p + 1 = 2 ^ k
      · exact ⟨p, hp, .inr hpow, .refl⟩
      obtain ⟨t, pt, ht, ht2⟩ : ∃ t : ℕ, t.Prime ∧ t ∣ p + 1 ∧ t ≠ 2 := by
        by_contra! h
        exact hpow ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (by omega) (fun {d} => h d)⟩
      have hd : t ∣ u * ∏ y ∈ S, (1 + y) :=
        dvd_mul_of_dvd_right ((show t ∣ 1 + p by rwa [add_comm]).trans
          (Finset.dvd_prod_of_mem _ hp)) _
      rw [bal] at hd
      have hn2 : ¬ t ∣ 2 := fun d => ht2 ((Nat.prime_dvd_prime_iff_eq pt Nat.prime_two).mp d)
      have hn3 : ¬ t ∣ 3 := fun d => h3 (by
        rwa [← (Nat.prime_dvd_prime_iff_eq pt Nat.prime_three).mp d])
      have hprod := (pt.dvd_mul.mp hd).resolve_left fun h =>
        (pt.dvd_mul.mp h).elim hn2 fun h' => (pt.dvd_mul.mp h').elim
          (fun d => hn2 (pt.dvd_of_dvd_pow d)) (fun d => hn3 (pt.dvd_of_dvd_pow d))
      obtain ⟨y, hy, dy⟩ := (pt.prime.dvd_finsetProd_iff (fun y => y)).mp hprod
      have hts : t ∈ S := ((Nat.prime_dvd_prime_iff_eq pt (hs y hy).1).mp dy).symm ▸ hy
      have hlt : t < p := by
        have hle := Nat.le_of_dvd (by omega) ht
        have hodd := (hs p hp).1.odd_of_ne_two (neTwo p hp)
        have hne : t ≠ p + 1 := by
          obtain ⟨k, hk⟩ := hodd
          obtain ⟨l, hl⟩ := pt.odd_of_ne_two ht2
          omega
        have hnp : t ≠ p := fun h => pt.not_dvd_one
          ((Nat.dvd_add_iff_right (show t ∣ p by rw [h])).mpr ht)
        omega
      obtain ⟨x, hx, leaf, path⟩ := ih t hlt hts
      exact ⟨x, hx, leaf, path.tail ⟨hts, hp, hlt, ht⟩⟩
  choose! f hf using descend
  refine ⟨f, ?_, fun p hp => hf p (Finset.mem_filter.mp hp).1⟩
  intro p hp q hq heq
  obtain ⟨hp, hpr⟩ := Finset.mem_filter.mp hp
  obtain ⟨hq, hqr⟩ := Finset.mem_filter.mp hq
  -- Paths from a common start are comparable, and both end just before r.
  have path := (hf p hp).2.2
  rw [heq] at path
  have ep : edge S p r := ⟨hp, hr, hpr⟩
  have eqr : edge S q r := ⟨hq, hr, hqr⟩
  exact (Relation.ReflTransGen.total_of_right_unique hu path (hf q hq).2.2).elim
    (last_branch hu ep eqr) (fun h => (last_branch hu eqr ep h).symm)
