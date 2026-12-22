import OMAReductions.R_oeis_a331729_R1

/-!
# Two unique sums in the Ulam recurrence

Credit: @nixhound

Write h > s > t for the largest three old terms and q for the next term.
Both h+s and h+t have unique representations before q is inserted.
The latter gives the classical stronger one-step bound q ≤ h+t. A sum m
above q keeps its unique representation unless m-q was already a term.
Thus h+s forces the desired second term below 2h unless h+s-q was old.
If q < h+t, the second obstruction h+t-q must also have been old.
The two remaining hypotheses cover a hit at h+t and a simultaneous collision.
-/

namespace OMA.R_oeis_a331729_R1_H2_R1
open OMA.S_oeis_a331729
open OMA.R_oeis_a331729_R1

private def pairs (l : List ℕ) (m : ℕ) :=
  (l.toFinset ×ˢ l.toFinset).filter fun p => p.1 < p.2 ∧ p.1 + p.2 = m

theorem third_sum (h s t : ℕ) (r : List ℕ) (hl : (h :: s :: t :: r).Pairwise (· > ·))
    (ht : 0 < t) : h < h+t ∧ (pairs (h :: s :: t :: r) (h+t)).card = 1 := by
  have hs := List.rel_of_pairwise_cons hl List.mem_cons_self
  have hp := (List.pairwise_cons.mp hl).2
  have hst := List.rel_of_pairwise_cons hp List.mem_cons_self
  have htr := (List.pairwise_cons.mp hp).2
  have bounds : ∀ z ∈ h :: s :: t :: r, z = h ∨ z = s ∨ z ≤ t := by
    intro z hz
    simp only [List.mem_cons] at hz
    rcases hz with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · omega
    · have := List.rel_of_pairwise_cons htr h
      omega
  refine ⟨by omega, Finset.card_eq_one.mpr ⟨(t,h), ?_⟩⟩
  ext ⟨x,y⟩
  simp only [pairs, Finset.mem_filter, Finset.mem_product, List.mem_toFinset, Finset.mem_singleton,
    Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hx,hy⟩,hxy,hsum⟩
    have := bounds x hx
    have := bounds y hy
    omega
  · rintro ⟨rfl,rfl⟩
    exact ⟨⟨by simp, by simp⟩, by omega, by omega⟩

theorem survives (l : List ℕ) (m q : ℕ) (hmax : ∀ x ∈ l, x < q)
    (hm : q < m) (hold : (pairs l m).card = 1) (hmissing : m - q ∉ l) :
    next (q :: l) ≤ m := by
  apply Nat.sInf_le
  refine ⟨hm, ?_⟩
  change (pairs (q :: l) m).card = 1
  suffices pairs (q :: l) m = pairs l m by rw [this, hold]
  ext ⟨x,y⟩
  simp only [pairs, Finset.mem_filter, Finset.mem_product, List.mem_toFinset, List.mem_cons]
  constructor
  · rintro ⟨⟨hx,hy⟩, hxy, he⟩
    rcases hx with rfl | hx
    · rcases hy with rfl | hy
      · omega
      · have := hmax y hy
        omega
    · rcases hy with rfl | hy
      · exact False.elim (hmissing (by rwa [show m - y = x by omega]))
      · exact ⟨⟨hx,hy⟩,hxy,he⟩
  · rintro ⟨⟨hx,hy⟩,hxy,he⟩
    exact ⟨⟨Or.inr hx,Or.inr hy⟩,hxy,he⟩

/-- A two-step violation forces two old summands, unless the first new term
already equals the smaller of the two test sums. -/
theorem obstruction (h s t : ℕ) (r : List ℕ)
    (hl : (h :: s :: t :: r).Pairwise (· > ·)) (ht : 0 < t)
    (q : ℕ) (hq : q = next (h :: s :: t :: r))
    (hbad : 2*h ≤ next (q :: h :: s :: t :: r)) :
    h+s-q ∈ h :: s :: t :: r ∧
      (q = h+t ∨ (q < h+t ∧ h+t-q ∈ h :: s :: t :: r)) := by
  let l := h :: s :: t :: r
  have hh : h > s := List.rel_of_pairwise_cons hl List.mem_cons_self
  have hs : s > t := List.rel_of_pairwise_cons (List.pairwise_cons.mp hl).2 List.mem_cons_self
  have hqgt : h < q := by rw [hq]; exact (next_spec _ _ _ hl (by omega)).1
  have hmax : ∀ x ∈ l, x < q := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hqgt
    · exact lt_trans (List.rel_of_pairwise_cons hl hx) hqgt
  have hthird := third_sum h s t r hl ht
  have hqle : q ≤ h+t := by
    rw [hq]
    exact Nat.sInf_le hthird
  have force (m : ℕ) (hm : q < m) (hm' : m < 2*h)
      (hc : (pairs l m).card = 1) : m-q ∈ l := by
    by_contra hn
    have H := survives l m q hmax hm hc hn
    change 2*h ≤ next (q :: l) at hbad
    omega
  refine ⟨force (h+s) (by omega) (by omega) (cand_mem h s (t :: r) hl (by omega)).2, ?_⟩
  rcases Nat.eq_or_lt_of_le hqle with he | he
  · exact Or.inl he
  · exact Or.inr ⟨he,force (h+t) he (by omega) hthird.2⟩

/-- The first new term hits the third-largest-summand candidate. -/
def H1 : Prop := ∀ k h s t r, 18 ≤ k → terms (k+1) = h :: s :: t :: r →
  let q := next (terms (k+1))
  q = h+t → h+s-q ∈ terms (k+1) → next (terms (k+2)) < 2*h

/-- Both test sums acquire a second representation using the new term. -/
def H2 : Prop := ∀ k h s t r, 18 ≤ k → terms (k+1) = h :: s :: t :: r →
  let q := next (terms (k+1))
  q < h+t → h+s-q ∈ terms (k+1) → h+t-q ∈ terms (k+1) → next (terms (k+2)) < 2*h

theorem main : H1 → H2 → OMA.R_oeis_a331729_R1.H2 := by
  intro hit collision n hn
  obtain ⟨k,rfl⟩ : ∃ k, n = k+3 := ⟨n-3, by omega⟩
  obtain ⟨s,t,r,hts,hp,ht,_⟩ := terms_shape k
  let h := next (terms k)
  let q := next (terms (k+1))
  have hl : terms (k+1) = h :: s :: t :: r := by simp [terms,h,hts]
  have hbig : s < h := by simpa [h,hts] using (next_spec s t r hp ht).1
  have hp' : (h :: s :: t :: r).Pairwise (· > ·) := by
    refine List.Pairwise.cons ?_ hp
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hbig
    · exact lt_trans (List.rel_of_pairwise_cons hp hx) hbig
  change u ((k+2)+3) < 2 * u (k+3)
  rw [u_succ_succ_succ (k+2), u_succ_succ_succ k]
  change next (terms (k+2)) < 2*h
  by_contra! hbad
  have hl2 : terms (k+2) = q :: h :: s :: t :: r := by
    change q :: terms (k+1) = _
    rw [hl]
  have obs := obstruction h s t r hp' ht q (by simp [q,hl]) (hl2 ▸ hbad)
  obtain ⟨hm,he | ⟨he,hm'⟩⟩ := obs
  · have := hit k h s t r (by omega) hl he (by change h+s-q ∈ terms (k+1); rw [hl]; exact hm)
    omega
  · have := collision k h s t r (by omega) hl he (by change h+s-q ∈ terms (k+1); rw [hl]; exact hm) (by change h+t-q ∈ terms (k+1); rw [hl]; exact hm')
    omega

end OMA.R_oeis_a331729_R1_H2_R1
