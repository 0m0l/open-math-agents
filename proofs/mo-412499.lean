import OMAStatements.S_mo_412499

open OMA.S_mo_412499 Nat Finset List

namespace OMA.P

def g : ℕ → ℕ
  | 0 => 0
  | a+1 => 1 + (a+1) * g a

lemma g_le (a : ℕ) : g (a+1) + 1 ≤ 2 * (a+1).factorial := by
  induction a with
  | zero => simp [g]
  | succ a ih =>
    have h1 : g (a+1+1) = 1 + (a+1+1) * g (a+1) := rfl
    have h2 : (a+1+1).factorial = (a+1+1) * (a+1).factorial := factorial_succ (a+1)
    rw [h1, h2]
    have h3 := mul_le_mul_left (a+1+1) ih
    nlinarith [h3]

lemma g_le' (a : ℕ) : g a ≤ 2 * a.factorial := by
  cases a with
  | zero => simp [g]
  | succ a => have := g_le a; omega

lemma checks_le {n : ℕ} (rs : List (Finset (Fin n))) :
    ∀ A : Finset (Fin n), rs.length = A.card → checks rs A ≤ n * g A.card := by
  induction rs with
  | nil => intro A _; simp [checks]
  | cons r rs ih =>
    intro A hA
    have hA' : A.card = rs.length + 1 := by simpa using hA.symm
    have hr : r.card ≤ n := by simpa using card_le_univ r
    have hsum : ∑ c ∈ r ∩ A, checks rs (A.erase c) ≤ (r ∩ A).card • (n * g rs.length) := by
      apply Finset.sum_le_card_nsmul
      intro c hc
      have hcA : c ∈ A := (Finset.mem_inter.mp hc).2
      have hcard : (A.erase c).card = rs.length := by
        rw [card_erase_of_mem hcA]; omega
      have h := ih (A.erase c) hcard.symm
      rwa [hcard] at h
    have hcap : (r ∩ A).card ≤ rs.length + 1 := by
      rw [← hA']; exact card_le_card inter_subset_right
    have hg : g (rs.length + 1) = 1 + (rs.length + 1) * g rs.length := rfl
    simp only [checks]
    rw [hA', hg]
    rw [smul_eq_mul] at hsum
    have h4 : (r ∩ A).card * (n * g rs.length) ≤ (rs.length + 1) * (n * g rs.length) :=
      mul_le_mul_right _ hcap
    nlinarith [hr, hsum, h4]

lemma checks_ge {n : ℕ} (k : ℕ) :
    ∀ A : Finset (Fin n), A.card = k + 1 →
      n * (k+1).factorial ≤ checks (replicate (k+1) (univ : Finset (Fin n))) A := by
  induction k with
  | zero =>
    intro A hA
    simp [replicate, checks]
  | succ k ih =>
    intro A hA
    have hsum : A.card • (n * (k+1).factorial) ≤
        ∑ c ∈ A, checks (List.replicate (k+1) (Finset.univ : Finset (Fin n))) (A.erase c) := by
      apply Finset.card_nsmul_le_sum
      intro c hc
      apply ih
      rw [card_erase_of_mem hc]; omega
    rw [smul_eq_mul, hA] at hsum
    have hrep : replicate (k+1+1) (univ : Finset (Fin n)) =
        univ :: replicate (k+1) univ := rfl
    rw [hrep, factorial_succ]
    simp only [checks, Finset.univ_inter, Finset.card_univ, Fintype.card_fin]
    nlinarith [hsum]

lemma checks_single {n : ℕ} (l : List (Fin n)) :
    ∀ A : Finset (Fin n), l.Nodup → (∀ i ∈ l, i ∈ A) →
      checks (l.map fun i => ({i} : Finset (Fin n))) A = l.length := by
  induction l with
  | nil => intro A _ _; simp [checks]
  | cons i l ih =>
    intro A hnd hA
    have hi : i ∈ A := hA i (by simp)
    have hint : ({i} : Finset (Fin n)) ∩ A = {i} := singleton_inter_of_mem hi
    rw [nodup_cons] at hnd
    have h := ih (A.erase i) hnd.2
      (fun j hj => Finset.mem_erase.mpr ⟨fun h => hnd.1 (h ▸ hj), hA j (by simp [hj])⟩)
    simp only [List.map_cons, checks, hint, Finset.sum_singleton, Finset.card_singleton,
      List.length_cons]
    rw [h]
    omega

end OMA.P

set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_mo_412499.main := by
  refine ⟨fun n hn => ⟨fun rows hrows => ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · have h := OMA.P.checks_le rows Finset.univ (by simpa using hrows)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    have h2 := OMA.P.g_le' n
    unfold run
    calc checks rows univ ≤ n * OMA.P.g n := h
      _ ≤ n * (2 * n.factorial) := mul_le_mul_left _ h2
      _ = 2 * n * n.factorial := by ring
  · obtain ⟨k, rfl⟩ := exists_eq_succ_of_ne_zero hn.ne'
    exact OMA.P.checks_ge k univ (by simp)
  · have h := OMA.P.checks_single (finRange n) univ
      (nodup_finRange n) (by simp)
    simpa [run] using h
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
