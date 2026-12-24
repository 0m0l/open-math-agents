import OMAReductions.R_oeis_a292083_R1

-- Step oeis-a292083.R1.H2: hypothesis H2 of reduction oeis-a292083.R1
-- Credit: @huurou

private theorem uniqueRep (k p q : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hlt : q < 2 * k)
    (heq : k * q = 2 * p + 1)
    (hcheck : ∀ j : Fin (2 * k), 2 ≤ j.val → j.val.minFac = j.val →
      k * j.val % 2 = 1 → 2 ≤ k * j.val / 2 →
      (k * j.val / 2).minFac = k * j.val / 2 → j.val = q) :
    ∃! t : ℕ × ℕ, t.1.Prime ∧ t.2.Prime ∧ t.2 < 2 * k ∧
      k * t.2 = 2 * t.1 + 1 := by
  refine ⟨(p, q), ⟨hp, hq, hlt, heq⟩, ?_⟩
  rintro ⟨p', q'⟩ ht
  change p'.Prime ∧ q'.Prime ∧ q' < 2 * k ∧ k * q' = 2 * p' + 1 at ht
  obtain ⟨hp', hq', hlt', heq'⟩ := ht
  have hform : k * q' / 2 = p' := by omega
  have hodd : k * q' % 2 = 1 := by omega
  have hprime : (k * q' / 2).Prime := hform.symm ▸ hp'
  have hqeq : q' = q :=
    hcheck ⟨q', hlt'⟩ hq'.two_le hq'.minFac_eq hodd hprime.two_le hprime.minFac_eq
  subst q'
  have hpeq : p' = p := by omega
  exact Prod.ext hpeq rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a292083_R1.H2 := by
  intro k hk
  change k ∈ ({3, 7, 11, 19, 23, 37, 47, 227, 313} : Finset ℕ) at hk
  change Odd k ∧ ∃! t : ℕ × ℕ, t.1.Prime ∧ t.2.Prime ∧ t.2 < 2 * k ∧
    k * t.2 = 2 * t.1 + 1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨⟨1, by decide⟩, uniqueRep 3 7 5 (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide +kernel)⟩
  · refine ⟨⟨3, by decide⟩, uniqueRep 7 17 5 (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide +kernel)⟩
  · refine ⟨⟨5, by decide⟩, uniqueRep 11 71 13 (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide +kernel)⟩
  · refine ⟨⟨9, by decide⟩, uniqueRep 19 47 5 (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide +kernel)⟩
  · refine ⟨⟨11, by decide⟩, uniqueRep 23 149 13 (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide +kernel)⟩
  · refine ⟨⟨18, by decide⟩, uniqueRep 37 1091 59 (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide +kernel)⟩
  · refine ⟨⟨23, by decide⟩, uniqueRep 47 1433 61 (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide +kernel)⟩
  · refine ⟨⟨113, by decide⟩, uniqueRep 227 20543 181 (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide +kernel)⟩
  · refine ⟨⟨156, by decide⟩, uniqueRep 313 1721 11 (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide +kernel)⟩
