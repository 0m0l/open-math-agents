import OMAStatements.S_mo_32704

namespace OMA.ToeplitzProof

open Finset
open OMA.S_mo_32704

variable {R : Type*} [CommRing R] {m : ℕ}

private def q0 (a : ℕ → R) (r c : Fin m → ℕ) : R :=
  (Matrix.of fun i j => a (r i + c j)).det

private def q1 (v : Fin m → ℕ) (s : Finset (Fin m)) (i : Fin m) : ℕ :=
  v i + if i ∈ s then 1 else 0

private def q2 (m t : ℕ) : Finset (Finset (Fin m)) :=
  univ.filter fun s => s.card = t

/-- In each term of the determinant expansion the permutation matches
the shifted rows bijectively to a set of shifted columns. -/
private theorem q3 (a : ℕ → R) (r c : Fin m → ℕ) (t : ℕ) :
    ∑ s ∈ q2 m t, q0 a (q1 r s) c =
    ∑ s ∈ q2 m t, q0 a r (q1 c s) := by
  classical
  simp only [q0, Matrix.det_apply', Matrix.of_apply]
  rw [sum_comm, sum_comm (s := q2 m t)]
  apply sum_congr rfl
  intro σ _
  apply sum_equiv σ.symm.finsetCongr
  · intro s
    simp [q2, Equiv.finsetCongr_apply]
  · intro s _
    congr 1
    apply prod_congr rfl
    intro i _
    simp only [q1, Equiv.finsetCongr_apply, mem_map_equiv, Equiv.symm_symm]
    rw [Nat.add_right_comm, Nat.add_assoc]

private def q4 (v : Fin m → ℕ) : ℕ := ∑ i, (v i) ^ 2

/-- Among sets of its cardinality, shifting the indices above the gap
uniquely maximizes the sum of squares. -/
private theorem q5 (v : Fin m → ℕ) (g : ℕ) (s u : Finset (Fin m))
    (hi : ∀ i ∈ s, g ≤ v i) (lo : ∀ i ∉ s, v i < g)
    (hc : u.card = s.card) (hne : u ≠ s) :
    q4 (q1 v u) < q4 (q1 v s) := by
  let cost (t : Finset (Fin m)) (i : Fin m) := if i ∈ t then 2 * g else 0
  have total (t : Finset (Fin m)) : ∑ i, cost t i = t.card * (2*g) := by
    simp [cost]
  have one (i : Fin m) :
      (q1 v u i)^2 + cost s i ≤ (q1 v s i)^2 + cost u i := by
    by_cases hs : i ∈ s <;> by_cases hu : i ∈ u <;> simp [q1, cost, hs, hu]
    · have := hi i hs
      nlinarith
    · have := lo i hs
      nlinarith
  have diff : ∃ i, ¬ (i ∈ u ↔ i ∈ s) := by
    by_contra! h
    exact hne (Finset.ext h)
  obtain ⟨i, h⟩ := diff
  have strict : (q1 v u i)^2 + cost s i < (q1 v s i)^2 + cost u i := by
    by_cases hs : i ∈ s <;> by_cases hu : i ∈ u <;> simp_all [q1, cost]
    all_goals first | nlinarith [hi i hs] | nlinarith [lo i hs]
  have hsum := Finset.sum_lt_sum (s := univ) (fun j _ => one j)
    ⟨i, mem_univ _, strict⟩
  simpa only [Finset.sum_add_distrib, total, hc, Nat.add_lt_add_iff_right, q4] using hsum

private def q6 (a : ℕ → R) (m : ℕ) (d : R) (p q : ℕ) : Prop :=
  ∀ r c : Fin m → ℕ, (∀ i, r i < p) → (∀ j, c j < q) → d ∣ q0 a r c

private theorem q7 {a : ℕ → R} {d : R} {p q : ℕ} (hm : m ≤ p)
    (H : q6 a m d p (q+1)) : q6 a m d (p+1) q := by
  classical
  intro r c hr hc
  suffices aux : ∀ E (v : Fin m → ℕ), q4 v = E → (∀ i, v i < p+1) →
      d ∣ q0 a v c by
    exact aux _ r rfl hr
  intro E
  induction E using Nat.strong_induction_on with
  | h E ih =>
    intro v he hv
    have hcard : (univ.image v).card < (range (p+1)).card := by
      have hle := Finset.card_image_le (s := (univ : Finset (Fin m))) (f := v)
      simpa using (lt_of_le_of_lt hle (by simpa using Nat.lt_succ_of_le hm :
        (univ : Finset (Fin m)).card < (range (p+1)).card))
    obtain ⟨g, hgp, hgap⟩ := exists_mem_notMem_of_card_lt_card hcard
    have hg : g ≤ p := Nat.le_of_lt_succ (mem_range.mp hgp)
    have miss (i) : v i ≠ g := fun e => hgap (mem_image.mpr ⟨i, mem_univ _, e⟩)
    let s := univ.filter fun i => g < v i
    have mems (i) : i ∈ s ↔ g < v i := by simp [s]
    let b (i : Fin m) := if i ∈ s then v i - 1 else v i
    have hi (i) (h : i ∈ s) : g ≤ b i := by
      have := (mems i).mp h
      simp [b, h]
      omega
    have lo (i) (h : i ∉ s) : b i < g := by
      have := (mems i).not.mp h
      have := miss i
      simp [b, h]
      omega
    have hb (i) : b i < p := by
      by_cases hs : i ∈ s
      · have := (mems i).mp hs
        have := hv i
        simp [b, hs]
        omega
      · exact lt_of_lt_of_le (lo i hs) hg
    have restore : q1 b s = v := by
      funext i
      by_cases hs : i ∈ s
      · have := (mems i).mp hs
        simp [q1, b, hs]
        omega
      · simp [q1, b, hs]
    have hs : s ∈ q2 m s.card := by simp [q2]
    let f (u : Finset (Fin m)) := q0 a (q1 b u) c
    have htotal : d ∣ ∑ u ∈ q2 m s.card, f u := by
      dsimp only [f]
      rw [q3]
      apply Finset.dvd_sum
      intro u _
      apply H _ _ hb
      intro i
      have := hc i
      unfold q1
      split <;> omega
    have hrest : d ∣ ∑ u ∈ (q2 m s.card).erase s, f u := by
      apply Finset.dvd_sum
      intro u hu
      obtain ⟨hne, hu'⟩ := mem_erase.mp hu
      have hsize : u.card = s.card := (mem_filter.mp hu').2
      have hlt := q5 b g s u hi lo hsize hne
      rw [restore, he] at hlt
      apply ih _ hlt _ rfl
      intro i
      have := hb i
      unfold q1
      split <;> omega
    rw [← add_sum_erase _ f hs] at htotal
    have hf : d ∣ f s := (dvd_add_left hrest).mp htotal
    simpa only [f, restore] using hf

private theorem q8 {a : ℕ → R} {d : R} {p q : ℕ}
    (H : q6 a m d p q) : q6 a m d q p := by
  intro r c hr hc
  have he : q0 a c r = q0 a r c := by
    unfold q0
    rw [← Matrix.det_transpose]
    congr 1
    ext i j
    simp [Nat.add_comm]
  rw [← he]
  exact H c r hc hr

private theorem q9 [NormalizedGCDMonoid R] (a : ℕ → R) (n w m : ℕ) (d : R) :
    d ∣ minorGcd (corner a n w) m ↔ q6 a m d (n+1-w) w := by
  classical
  unfold minorGcd
  rw [Finset.dvd_gcd_iff]
  constructor
  · intro H r c hr hc
    let rows (i : Fin m) : Fin (n+1-w) := ⟨r i, hr i⟩
    let cols (j : Fin m) : Fin w := (⟨c j, hc j⟩ : Fin w).rev
    have h := H (rows, cols) (mem_univ _)
    have eqn : ((corner a n w).submatrix rows cols) =
        Matrix.of (fun i j => a (r i + c j)) := by
      ext i j
      change a (w - 1 - (w - (c j + 1)) + r i) = a (r i + c j)
      congr 1
      have := hc j
      omega
    change d ∣ ((corner a n w).submatrix rows cols).det at h
    rw [eqn] at h
    exact h
  · intro H ⟨rows, cols⟩ _
    have h := H (fun i => (rows i).val) (fun j => (cols j).rev.val)
      (fun i => (rows i).isLt) (fun j => (cols j).rev.isLt)
    simpa only [q0, corner, Matrix.submatrix, Matrix.of_apply, Fin.val_rev,
      Nat.sub_sub, Nat.add_comm] using h

end OMA.ToeplitzProof

open OMA.S_mo_32704 OMA.ToeplitzProof in
theorem OMA.solution : type_of% @OMA.S_mo_32704.main := by
  intro R _ _ a n k m hk hn hm
  have hrows : n + 1 - (k - 1) = (n + 1 - k) + 1 := by omega
  have hcols : k - 1 + 1 = k := by omega
  have heq (d : R) : d ∣ minorGcd (corner a n (k-1)) m ↔ d ∣ minorGcd (corner a n k) m := by
    rw [q9, q9, hrows]
    constructor
    · intro H
      have h := q8 (q7 hm (q8 H))
      rwa [hcols] at h
    · intro H
      apply q7 (by omega)
      rwa [hcols]
  apply dvd_antisymm_of_normalize_eq (Finset.normalize_gcd ..) (Finset.normalize_gcd ..)
  · exact (heq _).mp dvd_rfl
  · exact (heq _).mpr dvd_rfl
