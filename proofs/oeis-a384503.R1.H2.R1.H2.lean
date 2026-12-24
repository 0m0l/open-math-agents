import OMAReductions.R_oeis_a384503_R1_H2_R1
import Mathlib

/-!
# The three-step lag in A384503

Credit @Valdemar1703. For any prime r, if r*m is chosen before m then
all smaller positive numbers have already appeared, and m appears within
three more steps. Use strong induction on m. The two positions where
the induction bound would be just too weak are the controller and its
coprime neighbor, and neither can hold a delayed multiple.
-/

open OMA.S_oeis_a384503 OMA.R_oeis_a384503_R1 OMA.R_oeis_a384503_R1_H2_R1

namespace CofactorLag

private def Filled (m d : ℕ) := ∀ n : ℕ, 0 < n → n < m → n ∈ terms d

private lemma Filled.later {m d e : ℕ} (h : Filled m d) (he : d ≤ e) :
    Filled m e := fun _ h0 hl => history_mem_mono he (h _ h0 hl)

private lemma pick {m d x y : ℕ} {l : List ℕ}
    (ht : terms d = y::x::l) (hy : 1 < y) (hx : 1 < x)
    (hm : 0 < m) (hf : Filled m d)
    (hc : x.gcd y = 1 ∧ 1 < x.gcd m ∨ 1 < x.gcd y ∧ y.gcd m = 1) :
    m ∈ terms (d+1) := by
  by_cases hv : m ∈ terms d
  · exact history_mem_mono (Nat.le_succ _) hv
  have hn := next_unused d
  unfold Filled at hf
  rw [terms,ht]
  rw [ht] at hv hf hn
  have hu := candidate_le (i := x) (j := y) (t := l) ⟨hm,hv,hc⟩
  have hs := (next_valid (t := l) hy hx).1
  rcases hu.eq_or_lt with he|hl
  · exact List.mem_cons.mpr (Or.inl he.symm)
  · exact (hn (hf _ hs hl)).elim

/-- If the missing cofactor has become the least unused positive
integer, one of the next three steps must take it. -/
private lemma close_gap {m r d : ℕ} (hm : 1 < m)
    (he : next (terms d) = r*m) (hf : Filled m d) : m ∈ terms (d+4) := by
  let y := next (terms (d+1))
  let z := next (terms (d+2))
  have h2 : terms (d+2) = y::r*m::terms d := by
    change y :: terms (d+1) = _
    rw [terms,he]
  have h3 : terms (d+3) = z::y::r*m::terms d := congrArg (z :: ·) h2
  obtain ⟨j,x,t,h,hj,hx,h1⟩ := histories_proper (d+2)
  rw [h2] at h
  obtain ⟨rfl,rfl,rfl⟩ := by simpa only [List.cons.injEq] using h
  have hm0 : 0 < m := by omega
  have hxy := Nat.gcd_pos_of_pos_left y (show 0 < r*m by omega)
  have hym := Nat.gcd_pos_of_pos_right y hm0
  by_cases ha : (r*m).gcd y = 1
  · have hdiv : (r*m).gcd m = m := Nat.gcd_eq_right (dvd_mul_left _ _)
    exact history_mem_mono (Nat.le_succ _) (pick h2 hj hx hm0
      (hf.later (by omega)) (Or.inl ⟨ha,by omega⟩))
  by_cases hb : y.gcd m = 1
  · exact history_mem_mono (Nat.le_succ _) (pick h2 hj hx hm0
      (hf.later (by omega)) (Or.inr ⟨by omega,hb⟩))
  have hz : 1 < z ∧ y.gcd z = 1 := by
    have hu := next_valid (t := terms d) hj hx
    rw [← h2] at hu
    change 0 < z ∧ z ∉ terms (d+2) ∧
      (((r*m).gcd y = 1 ∧ 1 < (r*m).gcd z) ∨ (1 < (r*m).gcd y ∧ y.gcd z = 1)) at hu
    refine ⟨?_,(hu.2.2.resolve_left (fun h => ha h.1)).2⟩
    have hn : z ≠ 1 := fun e => hu.2.1 (e.symm ▸ h1)
    omega
  exact pick h3 hz.1 hj hm0 (hf.later (by omega)) (Or.inl ⟨hz.2,by omega⟩)

/-- Selecting r*m while m is still available forces sharing through r.
The controller itself is coprime to m. -/
private lemma control {x y m r : ℕ} {l : List ℕ}
    (hx : 1 < x) (hy : 1 < y) (hr : r.Prime) (hm : 0 < m)
    (hu : m ∉ y::x::l) (he : next (y::x::l) = r*m) :
    x.gcd y = 1 ∧ r ∣ x ∧ x.gcd m = 1 := by
  have hlt : m < next (y::x::l) := by
    rw [he]
    simpa using Nat.mul_lt_mul_of_pos_right hr.one_lt hm
  have invalid (h : x.gcd y = 1 ∧ 1 < x.gcd m ∨ 1 < x.gcd y ∧ y.gcd m = 1) : False :=
    hlt.not_ge (candidate_le ⟨hm,hu,h⟩)
  have hc := (next_valid (t := l) hy hx).2.2
  rw [he] at hc
  rcases hc with ⟨hxy,hshare⟩|⟨hxy,hcop⟩
  · have hxm : x.gcd m = 1 := by
      by_contra hn
      have := Nat.gcd_pos_of_pos_right x hm
      exact invalid (Or.inl ⟨hxy,by omega⟩)
    refine ⟨hxy,?_,hxm⟩
    by_contra hn
    have hc : x.Coprime r := (hr.coprime_iff_not_dvd.mpr hn).symm
    exact hshare.ne' (hc.mul_right (show x.Coprime m from hxm)).gcd_eq_one
  · exact (invalid (Or.inr ⟨hxy,Nat.Coprime.coprime_dvd_right (dvd_mul_left _ _) hcop⟩)).elim

private lemma before_two {d k r n x y : ℕ} {l : List ℕ}
    (hh : terms d = y::x::l) (hg : x.gcd y = 1) (hr : r.Prime)
    (hx : 1 < x) (hd : r ∣ x)
    (hn : 1 < n) (hu : n ∉ terms d)
    (hk : k < d) (he : next (terms k) = r*n)
    (hl : n < next (terms d)) : k+2 < d := by
  have hny : y ≠ r*n := by
    intro e
    have := overlap hr (by omega) hd (show r ∣ y by rw [e]; exact dvd_mul_right _ _)
    omega
  have hnx : x ≠ r*n := by
    intro e
    have hc : x.gcd n = n := by rw [e]; exact Nat.gcd_eq_right (dvd_mul_left _ _)
    rw [hh] at hu hl
    have := candidate_le (j := y) (i := x) (t := l)
      ⟨show 0 < n by omega,hu,Or.inl ⟨hg,by omega⟩⟩
    omega
  by_contra! h
  rcases (show d = k+1 ∨ d = k+2 by omega) with rfl|rfl
  · rw [terms,he,List.cons.injEq] at hh
    exact hny hh.1.symm
  · rw [terms,terms,he,List.cons.injEq,List.cons.injEq] at hh
    exact hnx hh.2.1.symm


/-- If r*m occurs before m, all positive integers below m have
already occurred, and m itself appears within the next three steps. -/
theorem lag {r : ℕ} (hr : r.Prime) (m d : ℕ) (hm : 0 < m)
    (hu : m ∉ terms d) (he : next (terms d) = r*m) :
    (∀ n : ℕ, 0 < n → n < m → n ∈ terms d) ∧ m ∈ terms (d+4) := by
  induction m using Nat.strong_induction_on generalizing d with
  | h m ih =>
    obtain ⟨y,x,l,hh,hy,hx,h1⟩ := histories_proper d
    have hm' : 1 < m := by
      have hne : m ≠ 1 := fun e => hu (e.symm ▸ h1)
      omega
    obtain ⟨hg,hd,_⟩ := control hx hy hr hm (hh ▸ hu) (hh ▸ he)
    have full : Filled m d := by
      intro n hn hnm
      by_contra hn'
      have hn1 : 1 < n := by
        have hne : n ≠ 1 := fun e => hn' (e.symm ▸ h1)
        omega
      have hlt : r*n < next (terms d) := by
        rw [he]
        exact Nat.mul_lt_mul_of_pos_left hnm hr.pos
      have hnlt : n < next (terms d) :=
        lt_trans (by simpa using Nat.mul_lt_mul_of_pos_right hr.one_lt hn) hlt
      have hmem : r*n ∈ terms d := by
        rw [hh] at hlt ⊢
        exact smaller_used hr (by omega) hg hd (Nat.mul_pos hr.pos hn) hlt (dvd_mul_right _ _)
      rcases initial_or_appended hmem with hmem|⟨k,hk,hkn⟩
      · have : 4 ≤ r*n := Nat.mul_le_mul hr.two_le hn1
        simp [terms] at hmem
        omega
      have hkd := before_two hh hg hr hx hd hn1 hn' hk hkn hnlt
      have hgap := (ih n hnm k hn
        (fun h => hn' (history_mem_mono hk.le h)) hkn).2
      have hv : n ∈ terms (d+1) := history_mem_mono (by omega : k+4 ≤ d+1) hgap
      rw [terms,List.mem_cons] at hv
      exact hnlt.ne (hv.resolve_right hn')
    exact ⟨full,close_gap hm' he full⟩

end CofactorLag

theorem OMA.solution : OMA.R_oeis_a384503_R1_H2_R1.H2 := by
  intro d l p r s t _ hp hr _ _ _ _ _ _ fresh he _ small _ _
  have full := (CofactorLag.lag hr p d hp.pos (fun h => fresh p h dvd_rfl) he).1
  obtain ⟨j,x,u,h,hj,hx,_⟩ := histories_proper (d+2)
  have hc : 0 < next (terms (d+2)) := by
    rw [h]
    exact (next_valid (t := u) hj hx).1
  exact (next_unused _ (history_mem_mono (by omega : d ≤ d+2) (full _ hc small))).elim
