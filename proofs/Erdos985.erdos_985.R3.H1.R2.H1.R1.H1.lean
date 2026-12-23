import OMAReductions.R_Erdos985_erdos_985_R3_H1_R2_H1_R1

/-! The product inequality for three distinct primes including 2 is
`4*x*y < 3*(x+1)*(y+1)`. Unless the smaller remaining prime is 3,
it is at least 5 and the larger one must be less than 10.
This proves the exceptional-support lemma in the reduction by @Aranduil. -/

open Finset

private lemma pair_classification {x y : ℕ} (hx : x.Prime) (hy : y.Prime)
    (h2x : 2 < x) (hxy : x < y) (h : 4 * x * y < 3 * (x + 1) * (y + 1)) :
    (x = 3 ∧ 3 < y) ∨ (x = 5 ∧ y = 7) := by
  by_cases h3 : x = 3
  · exact Or.inl ⟨h3, h3 ▸ hxy⟩
  have h4 : x ≠ 4 := by rintro rfl; norm_num at hx
  have x5 : 5 ≤ x := by omega
  have y10 : y < 10 := by
    by_contra! h10
    have H := Nat.mul_le_mul (show 2 ≤ x-3 by omega) (show 7 ≤ y-3 by omega)
    zify [show 3 ≤ x by omega, show 3 ≤ y by omega] at H h
    nlinarith
  have x9 : x ≤ 8 := by omega
  have yl : 6 ≤ y := by omega
  interval_cases x <;> interval_cases y <;> norm_num at *

theorem OMA.solution : OMA.R_Erdos985_erdos_985_R3_H1_R2_H1_R1.H1 := by
  intro F hP h2 hc hprod
  let S := F.erase 2
  have hS (r : ℕ) (hr : r ∈ S) : r.Prime ∧ 2 < r := by
    rcases Finset.mem_erase.mp hr with ⟨hn, hm⟩
    exact ⟨hP r hm, lt_of_le_of_ne (hP r hm).two_le hn.symm⟩
  have he : F = insert 2 S := (Finset.insert_erase h2).symm
  have hn : 2 ∉ S := F.notMem_erase 2
  have hcard : S.card ≤ 2 := by
    dsimp [S]
    rw [Finset.card_erase_of_mem h2]
    omega
  rw [he, Finset.prod_insert hn, Finset.prod_insert hn] at hprod
  by_cases h0 : S.card = 0
  · have hE := Finset.card_eq_zero.mp h0
    simp [hE] at hprod
  by_cases h1 : S.card = 1
  · obtain ⟨x, hsingle⟩ := Finset.card_eq_one.mp h1
    have hx := (hS x (by simp [hsingle])).2
    simp [hsingle] at hprod
    omega
  obtain ⟨x, y, hne, hp⟩ := Finset.card_eq_two.mp (show S.card = 2 by omega)
  have ordered : ∃ x y : ℕ, x < y ∧ S = {x,y} := by
    rcases lt_or_gt_of_ne hne with hl | hl
    · exact ⟨x,y,hl,hp⟩
    · exact ⟨y,x,hl,hp.trans (Finset.pair_comm _ _)⟩
  obtain ⟨a,b,hab,hs⟩ := ordered
  obtain ⟨ha, h2a⟩ := hS a (by simp [hs])
  obtain ⟨hb, _⟩ := hS b (by simp [hs])
  have hh : 4*a*b < 3*(a+1)*(b+1) := by
    simp [hs, hab.ne] at hprod
    nlinarith
  rcases pair_classification ha hb h2a hab hh with ⟨rfl, h3b⟩ | ⟨rfl,rfl⟩
  · exact Or.inl ⟨b,hb,h3b,by rw [he,hs]⟩
  · exact Or.inr (by rw [he,hs])
