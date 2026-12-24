import OMAReductions.R_oeis_a387682_R1

open OMA.S_oeis_a387682

private lemma mem_le_sum : ∀ {L : List ℕ} {x : ℕ}, x ∈ L → x ≤ L.sum
  | [], _, h => by cases h
  | a :: t, x, h => by
    simp only [List.mem_cons] at h
    simp only [List.sum_cons]
    rcases h with rfl | ht
    · omega
    · have := mem_le_sum ht
      omega

private lemma gcd_mul_add_one (q d : ℕ) : Nat.gcd (q * d + 1) d = 1 := by
  have h1 : Nat.gcd (q * d + 1) d ∣ q * d + 1 := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (q * d + 1) d ∣ d := Nat.gcd_dvd_right _ _
  have h3 : Nat.gcd (q * d + 1) d ∣ q * d := dvd_mul_of_dvd_right h2 q
  exact Nat.dvd_one.mp ((Nat.dvd_add_right h3).mp h1)

private lemma mul_ge_left_of_pos {a x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) : a ≤ a * x * y := by
  have hxy : 1 ≤ x * y := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  calc a = a * 1 := (mul_one a).symm
    _ ≤ a * (x * y) := Nat.mul_le_mul_left a hxy
    _ = a * x * y := (mul_assoc a x y).symm

private lemma next_props {l : List ℕ} (h0 : 2 ≤ l.getD 0 0) (h1 : 2 ≤ l.getD 1 0) :
    0 < next l ∧ next l ∉ l := by
  unfold next
  set x := l.getD 0 0
  set y := l.getD 1 0
  have hprod : l.sum + 1 ≤ (l.sum + 1) * x * y := mul_ge_left_of_pos (by omega) (by omega)
  split_ifs with hlt
  · have hne : {m : ℕ | 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m x ∧ 1 < Nat.gcd m y}.Nonempty := by
      refine ⟨(l.sum + 1) * x * y, by omega, ?_, ?_, ?_⟩
      · intro hmem
        have hle := mem_le_sum hmem
        omega
      · have hdx : x ∣ (l.sum + 1) * x * y := ⟨(l.sum + 1) * y, by ring⟩
        have hg : x ∣ Nat.gcd ((l.sum + 1) * x * y) x := Nat.dvd_gcd hdx (dvd_refl x)
        have hle : x ≤ Nat.gcd ((l.sum + 1) * x * y) x :=
          Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by omega)) hg
        omega
      · have hdy : y ∣ (l.sum + 1) * x * y := ⟨(l.sum + 1) * x, by ring⟩
        have hg : y ∣ Nat.gcd ((l.sum + 1) * x * y) y := Nat.dvd_gcd hdy (dvd_refl y)
        have hle : y ≤ Nat.gcd ((l.sum + 1) * x * y) y :=
          Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by omega)) hg
        omega
    have hm := Nat.sInf_mem hne
    exact ⟨hm.1, hm.2.1⟩
  · have hne : {m : ℕ | 0 < m ∧ m ∉ l ∧ Nat.gcd m x = 1 ∧ Nat.gcd m y = 1}.Nonempty := by
      refine ⟨(l.sum + 1) * x * y + 1, by omega, ?_, ?_, ?_⟩
      · intro hmem
        have hle := mem_le_sum hmem
        omega
      · have heq : (l.sum + 1) * x * y + 1 = ((l.sum + 1) * y) * x + 1 := by ring
        rw [heq]
        exact gcd_mul_add_one _ _
      · have heq : (l.sum + 1) * x * y + 1 = ((l.sum + 1) * x) * y + 1 := by ring
        rw [heq]
        exact gcd_mul_add_one _ _
    have hm := Nat.sInf_mem hne
    exact ⟨hm.1, hm.2.1⟩

private lemma terms_inv : ∀ k : ℕ,
    1 ∈ terms k ∧
    2 ≤ (terms k).getD 0 0 ∧
    2 ≤ (terms k).getD 1 0 ∧
    (terms k).Nodup ∧
    (terms k).length = k + 3
  | 0 => by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide
  | k + 1 => by
    obtain ⟨h1mem, h0, h1, hnd, hlen⟩ := terms_inv k
    obtain ⟨hnp, hnm⟩ := next_props h0 h1
    have hne1 : next (terms k) ≠ 1 := fun h => hnm (h ▸ h1mem)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact List.mem_cons_of_mem _ h1mem
    · simp only [terms, List.getD_cons_zero]
      omega
    · simp only [terms, List.getD_cons_succ]
      exact h0
    · exact List.nodup_cons.mpr ⟨hnm, hnd⟩
    · simp only [terms, List.length_cons, hlen]

private lemma terms_reverse_length (k : ℕ) : (terms k).reverse.length = k + 3 := by
  rw [List.length_reverse]
  exact (terms_inv k).2.2.2.2

private lemma terms_reverse_getElem_of_add (n d i : ℕ)
    (hi : i < (terms n).reverse.length) :
    (terms (n + d)).reverse[i]'(by rw [terms_reverse_length] at hi ⊢; omega) =
      (terms n).reverse[i] := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have hik : i < (terms (n + d)).reverse.length := by
      rw [terms_reverse_length] at hi ⊢
      omega
    have hcons : (terms (n + (d + 1))).reverse = (terms (n + d)).reverse ++ [next (terms (n + d))] := by
      rw [← Nat.add_assoc]
      simp [terms]
    simp only [hcons, List.getElem_append_left hik]
    exact ih

private lemma terms_reverse_getElem_of_le {n m i : ℕ} (hnm : n ≤ m)
    (hi : i < (terms n).reverse.length) :
    (terms m).reverse[i]'(by rw [terms_reverse_length] at hi ⊢; omega) =
      (terms n).reverse[i] := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  exact terms_reverse_getElem_of_add n d i hi

theorem OMA.solution : OMA.R_oeis_a387682_R1.H2 := by
  intro i hi j hj hij
  simp only [Set.mem_setOf_eq] at hi hj
  have hi0 : i ≠ 0 := by omega
  have hj0 : j ≠ 0 := by omega
  have hil : i - 1 < (terms i).reverse.length := by rw [terms_reverse_length]; omega
  have hjl : j - 1 < (terms j).reverse.length := by rw [terms_reverse_length]; omega
  set M := max i j
  have hiM : i ≤ M := le_max_left i j
  have hjM : j ≤ M := le_max_right i j
  have hiMl : i - 1 < (terms M).reverse.length := by rw [terms_reverse_length]; omega
  have hjMl : j - 1 < (terms M).reverse.length := by rw [terms_reverse_length]; omega
  have hai : a i = (terms M).reverse[i - 1]'hiMl := by
    rw [a, if_neg hi0, List.getD_eq_getElem _ _ hil]
    exact (terms_reverse_getElem_of_le hiM hil).symm
  have haj : a j = (terms M).reverse[j - 1]'hjMl := by
    rw [a, if_neg hj0, List.getD_eq_getElem _ _ hjl]
    exact (terms_reverse_getElem_of_le hjM hjl).symm
  rw [hai, haj] at hij
  have hnd : (terms M).reverse.Nodup := List.nodup_reverse.mpr (terms_inv M).2.2.2.1
  have hidx : i - 1 = j - 1 := (List.Nodup.getElem_inj_iff hnd).mp hij
  omega
