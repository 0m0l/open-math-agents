import OMAStatements.S_oeis_a226678

open OMA.S_oeis_a226678

private theorem twice_even {k x : ℤ} (hx : Even x) : 2 * T k x = x := by
  rw [T, if_pos hx]
  obtain ⟨a, ha⟩ := hx
  omega

private theorem twice_odd {k x : ℤ} (hk : Odd k) (hx : Odd x) : 2 * T k x = 3 * x - k := by
  rw [T, if_neg (Int.not_even_iff_odd.2 hx)]
  obtain ⟨a, ha⟩ := hk
  obtain ⟨b, hb⟩ := hx
  omega

private theorem primitive_of_max {k M : ℤ} (hk : 0 < k) (hko : Odd k)
    {C : Set ℤ} (hc : C ∈ cycles k) (hM : M ∈ C)
    (hodd : ∃ y ∈ C, Odd y) (hbound : ∀ y ∈ C, T k y ≤ M)
    (heven : ∀ y ∈ C, Even y → T k y < M) : C ∈ primCycles k := by
  refine ⟨hc, ?_⟩
  rintro ⟨d, hd, D, ⟨x, -, ⟨m, hm, hp⟩, -, rfl⟩, rfl⟩
  obtain ⟨-, ⟨-, ⟨j, rfl⟩, rfl⟩, hyo⟩ := hodd
  obtain ⟨-, ⟨i, rfl⟩, rfl⟩ := hM
  have hz : T k ((T k)^[m + i - 1] x) = (T k)^[i] x := by
    rw [← Function.iterate_succ_apply' (T k), show (m + i - 1).succ = i + m by omega,
      Function.iterate_add_apply, hp]
  have h₁ := hbound _ ⟨_, ⟨m + i - 1, rfl⟩, rfl⟩
  have h₂ := heven _ ⟨_, ⟨m + i - 1, rfl⟩, rfl⟩
  simp only [← hz] at h₁ h₂
  rcases Int.even_or_odd ((T k)^[m + i - 1] x) with h | h
  · nlinarith [h₂ (h.mul_left d), twice_even (k := k) h, twice_even (k := k) (h.mul_left d)]
  · nlinarith [twice_odd hko h, twice_odd hko (Int.odd_mul.2 ⟨(Int.odd_mul.1 hyo).1, h⟩)]

private theorem cyc {k x : ℤ} {m : ℕ} {C : Set ℤ} (hm : 0 < m) (hp : (T k)^[m] x = x) (hx : x ∈ C)
    (hpos : ∀ y ∈ C, 0 < y) (hcl : ∀ y ∈ C, T k y ∈ C) (hr : ∀ y ∈ C, ∃ i : ℕ, y = (T k)^[i] x) :
    C ∈ cycles k := by
  have hall (i : ℕ) : (T k)^[i] x ∈ C :=
    i.rec hx fun i hi => Function.iterate_succ_apply' (T k) i x ▸ hcl _ hi
  exact ⟨x, hpos _ hx, ⟨m, hm, hp⟩, fun i => hpos _ (hall i),
    Set.ext fun y => ⟨hr y, fun ⟨i, hi⟩ => hi ▸ hall i⟩⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a226678.main) := by
  intro h
  obtain ⟨k, hk, hko, hcard⟩ := h 1 le_rfl
  have h2 := Int.odd_iff.1 hko
  obtain ⟨h1, h5, h7, h10⟩ : T k k = k ∧ T k (5 * k) = 7 * k ∧ T k (7 * k) = 10 * k ∧
      T k (10 * k) = 5 * k := by
    simp only [T, Int.even_iff]; split_ifs <;> omega
  have p1 : ({k} : Set ℤ) ∈ primCycles k :=
    primitive_of_max hk hko (cyc one_pos h1 rfl (by simpa) (by simp [h1]) fun y hy => ⟨0, hy⟩) rfl
      ⟨k, rfl, hko⟩ (by simp [h1]) (by simp [h1, Int.even_iff, h2])
  have p3 : ({5 * k, 7 * k, 10 * k} : Set ℤ) ∈ primCycles k := by
    refine primitive_of_max hk hko (M := 10 * k) (cyc (x := 5 * k) (m := 3) (by decide) (by simp [h5, h7, h10]) (by simp) ?_ ?_ ?_)
      (by simp) ⟨5 * k, by simp, Int.odd_iff.2 (by omega)⟩ ?_ ?_ <;> rintro _ (rfl | rfl | rfl) <;>
      try simp [h5, h7, h10, Int.even_iff] <;> try omega
    exacts [⟨0, rfl⟩, ⟨1, h5.symm⟩, ⟨2, by simp [h5, h7]⟩]
  obtain ⟨C, hC⟩ := Set.ncard_eq_one.1 hcard
  rw [hC, Set.mem_singleton_iff] at p1 p3
  have := congrArg (5 * k ∈ ·) (p1.trans p3.symm)
  simp at this
  omega
