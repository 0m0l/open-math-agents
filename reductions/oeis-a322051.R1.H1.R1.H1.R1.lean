import OMAReductions.R_oeis_a322051_R1_H1_R1

-- Reduction oeis-a322051.R1.H1.R1.H1.R1 of step oeis-a322051.R1.H1.R1.H1
-- Credit: @a458312
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/194167 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/334536

/-!
# Separating dyadic births from the history of the outward sector

Write s = 2^n. H1 excludes new cells in two strips at time 2s only.
It imposes no conditions on the rest of the sector. H2 is a one-sided copy
of the cumulative board, from time zero to just before 4s/3. In particular
it says nothing about births outside the translated sector. For n ≥ 5 the
copy theorem of @egil10 in PR 334536 suggests how to prove H2.

The converse direction of the desired set identity needs more than a copy.
First use both hypotheses recursively at time 2s. Each sector birth pulls
back to the earlier scale, doubling the guaranteed distances to the walls.
Then use the unique parent and reflection to propagate the margins. They
can shrink by at most two and three units per turn respectively. This
rules out any unaccounted births right up to the strict cutoff 3j < s.

The imported symmetry and neighbor lemmas are due to @rantech-za.
-/

namespace OMA.R_oeis_a322051_R1_H1_R1_H1_R1
open OMA.S_oeis_a322051
open OMA.R_oeis_a322051_R1_H1_R1 hiding H1 H2 main

/-- At the dyadic instant exclude the strips of half the dyadic width. -/
def H1 : Prop :=
  ∀ n : ℕ, ∀ p ∈ gen (2^(n+1)) \ gen (2^(n+1)-1), 0 < p.2 → p.2 < p.1 →
    (2:ℤ)^n < p.2 ∧ (2:ℤ)^n < p.1-p.2

/-- Only occupancy in the translated open sector is prescribed. -/
def H2 : Prop :=
  ∀ n t : ℕ, 3*t < 4*2^n → ∀ p : ℤ × ℤ, 0 < p.2 → p.2 < p.1 →
    (p ∈ gen t ↔ p + ((2:ℤ)^(n+1), (2:ℤ)^n) ∈ gen (2^n+t))

lemma translate_birth (h : H2) {n j : ℕ} (hj : 3*j < 2^n)
    (p : ℤ × ℤ) (hy : 0 < p.2) (hx : p.2 < p.1) :
    p ∈ gen (2^n+j) \ gen (2^n+j-1) ↔
      p + ((2:ℤ)^(n+1), (2:ℤ)^n) ∈ gen (2^(n+1)+j) \ gen (2^(n+1)+j-1) := by
  have e : 2^(n+1)+j = 2^n+(2^n+j) := by rw [pow_succ]; omega
  have f : 2^(n+1)+j-1 = 2^n+(2^n+j-1) := by omega
  rw [f, e, Finset.mem_sdiff, Finset.mem_sdiff, h n _ (by omega) p hy hx,
    h n (2^n+j-1) (by omega) p hy hx]

lemma dyadic (a : H1) (b : H2) (n : ℕ) :
    ∀ p ∈ gen (2^n) \ gen (2^n-1), 0 < p.2 → p.2 < p.1 →
      (2:ℤ)^n ≤ p.2 ∧ (2:ℤ)^n ≤ p.1-p.2 := by
  induction n with
  | zero =>
    intro p _ hy hx
    rw [pow_zero]
    omega
  | succ n ih =>
    intro p hp hy hx
    obtain ⟨hu, hv⟩ := a n p hp hy hx
    let q := p - ((2:ℤ)^(n+1), (2:ℤ)^n)
    have hq : 0 < q.2 ∧ q.2 < q.1 := by
      simp only [q, Prod.fst_sub, Prod.snd_sub, pow_succ]
      omega
    have hq' := (translate_birth b (n:=n) (j:=0) (by simp) q hq.1 hq.2).mpr
    have m := ih q (hq' (by simpa [q] using hp)) hq.1 hq.2
    simp only [q, Prod.fst_sub, Prod.snd_sub, pow_succ] at m ⊢
    omega

/-- Write a fresh cell as a knight step from a fresh cell a turn earlier. -/
lemma parent {t : ℕ} {p : ℤ × ℤ} (hp : p ∈ gen (t+2) \ gen (t+1)) :
    ∃ q ∈ gen (t+1) \ gen t, q ∈ nbrs p := by
  obtain ⟨q,hq⟩ := Finset.card_eq_one.mp (one_nbr hp)
  have h : q ∈ (nbrs p).filter (fun d => d ∈ gen (t+1)) := by simp [hq]
  obtain ⟨hqp, hq1⟩ := Finset.mem_filter.mp h
  refine ⟨q, Finset.mem_sdiff.mpr ⟨hq1, ?_⟩, hqp⟩
  intro old
  apply (Finset.mem_sdiff.mp hp).2
  rw [mem_gen_succ]
  by_cases hpt : p ∈ gen t
  · exact Or.inl hpt
  have hpq : p ∈ nbrs q := by
    rw [mem_nbrs, ← neg_sub q p]
    have hsymm : ∀ d ∈ knight, -d ∈ knight := by decide
    exact hsymm _ ((mem_nbrs _ _).mp hqp)
  refine Or.inr ⟨⟨q,old,hpq⟩,hpt, Finset.card_eq_one.mpr ⟨q, ?_⟩⟩
  apply Finset.Subset.antisymm
  · rw [← hq]
    intro z hz
    obtain ⟨hn,hold⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hn,gen_mono t hold⟩
  · exact Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hqp,old⟩)

lemma all_dyadic (a : H1) (b : H2) (n : ℕ) (p : ℤ × ℤ)
    (hp : p ∈ gen (2^n) \ gen (2^n-1)) :
    (2:ℤ)^n ≤ |p.2| ∧ (2:ℤ)^n ≤ |p.1-p.2| := by
  obtain ⟨x,y⟩ := p
  have hab (m : ℕ) : (|x|,|y|) ∈ gen m ↔ (x,y) ∈ gen m := by
    rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy <;>
      simp only [abs_of_nonneg, abs_of_nonpos, hx, hy, gen_nx, gen_ny]
  have h : (|x|,|y|) ∈ gen (2^n) \ gen (2^n-1) := by
    simpa only [Finset.mem_sdiff, hab] using hp
  have h' := h
  have pos : 0 < (2:ℕ)^n := by positivity
  have e : (2:ℕ)^n = 2^n-1+1 := by omega
  rw [e] at h'
  rw [Nat.add_sub_cancel] at h'
  have w := off_lines h'
  simp only at w ⊢
  have xp := abs_nonneg x
  have yp := abs_nonneg y
  have xy := abs_sub_abs_le_abs_sub x y
  have yx := abs_sub_abs_le_abs_sub y x
  rw [abs_sub_comm y x] at yx
  rcases lt_or_gt_of_ne w.2.2 with hxy|hyx
  · have hs : (|y|,|x|) ∈ gen (2^n) \ gen (2^n-1) := by
      simpa only [Finset.mem_sdiff, gen_sw _ |x| |y|] using h
    have d := dyadic a b n _ hs (by simp only; omega) hxy
    simp only at d
    omega
  · have d := dyadic a b n _ h (by simp only; omega) hyx
    simp only at d
    omega

lemma margins (a : H1) (b : H2) (n j : ℕ) (p : ℤ × ℤ)
    (hp : p ∈ gen (2^n+j) \ gen (2^n+j-1)) :
    (2:ℤ)^n ≤ |p.2| + 2*j ∧ (2:ℤ)^n ≤ |p.1-p.2| + 3*j := by
  induction j generalizing p with
  | zero => simpa using all_dyadic a b n p hp
  | succ j ih =>
    have pos : 0 < (2:ℕ)^n := by positivity
    have e : 2^n+j.succ = (2^n+j-1)+2 := by omega
    rw [e, show 2^n+j-1+2-1 = 2^n+j-1+1 by omega] at hp
    obtain ⟨q,hq,hn⟩ := parent hp
    rw [Nat.sub_add_cancel (by omega)] at hq
    have hm := ih q hq
    have lim : |q.2-p.2| ≤ 2 ∧ |(q.1-q.2)-(p.1-p.2)| ≤ 3 := by
      rw [mem_nbrs'] at hn
      rw [abs_le,abs_le]
      omega
    have vy := abs_sub_abs_le_abs_sub q.2 p.2
    have vd := abs_sub_abs_le_abs_sub (q.1-q.2) (p.1-p.2)
    omega

/-- The excluded strips are necessary, already from the single column j = 0. -/
lemma necessary (h : OMA.R_oeis_a322051_R1_H1_R1.H1) : H1 := by
  intro n p hp hy hx
  have pos : 0 < (2:ℕ)^n := by positivity
  have mem : p ∈ (gen (2^(n+1)) \ gen (2^(n+1)-1)).filter
      (fun c => 0 < c.2 ∧ c.2 < c.1) := Finset.mem_filter.mpr ⟨hp,hy,hx⟩
  have e := h n 0 (by omega)
  simp only [Nat.add_zero] at e
  rw [e] at mem
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp mem
  obtain ⟨_,hu,hv⟩ := Finset.mem_filter.mp hq
  simp only [Prod.fst_add, Prod.snd_add, pow_succ]
  omega

theorem main : H1 → H2 → OMA.R_oeis_a322051_R1_H1_R1.H1 := by
  intro a b n j hj
  have cut : 3*j < 2^n := by omega
  have bound : 3*(j:ℤ) < (2:ℤ)^n := by exact_mod_cast cut
  ext p
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨hp,hy,hx⟩
    have hs := margins a b (n+1) j p hp
    rw [pow_succ, abs_of_pos hy, abs_of_pos (sub_pos.mpr hx)] at hs
    let q := p - ((2:ℤ)^(n+1), (2:ℤ)^n)
    have hq : 0 < q.2 ∧ q.2 < q.1 := by
      simp only [q, Prod.fst_sub, Prod.snd_sub, pow_succ]
      omega
    have he : q + ((2:ℤ)^(n+1), (2:ℤ)^n) = p := sub_add_cancel _ _
    exact ⟨q, Finset.mem_filter.mpr
      ⟨(translate_birth b cut q hq.1 hq.2).mpr (by rw [he]; exact hp), hq⟩, he⟩
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨hq,hy,hx⟩ := Finset.mem_filter.mp hq
    refine ⟨(translate_birth b cut q hy hx).mp hq, ?_⟩
    simp only [Prod.fst_add, Prod.snd_add, pow_succ]
    omega

end OMA.R_oeis_a322051_R1_H1_R1_H1_R1
