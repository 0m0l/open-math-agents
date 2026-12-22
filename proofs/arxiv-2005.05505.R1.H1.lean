import OMAReductions.R_arxiv_2005_05505_R1
import Mathlib

namespace OMA.P_arxiv_2005_05505_R1_H1

open OMA.S_arxiv_2005_05505

private def tm (n : ℕ) : Bool :=
  if n = 0 then false
  else if n % 2 = 1 then !(tm (n / 2))
  else tm (n / 2)
termination_by n
decreasing_by all_goals omega

private lemma tm_even (k : ℕ) : tm (2 * k) = tm k := by
  by_cases hk : k = 0
  · subst hk; rfl
  · rw [tm]
    have h1 : 2 * k ≠ 0 := by omega
    have h3 : 2 * k / 2 = k := by omega
    simp [h1, h3]

private lemma tm_odd (k : ℕ) : tm (2 * k + 1) = !(tm k) := by
  rw [tm]
  have h2 : (2 * k + 1) % 2 = 1 := by omega
  have h3 : (2 * k + 1) / 2 = k := by omega
  simp [h2, h3]

private lemma tm_even_ne (k : ℕ) : tm (2 * k) ≠ tm (2 * k + 1) := by
  rw [tm_even, tm_odd]
  cases tm k <;> decide

private lemma tm_four (k : ℕ) : tm (4 * k + 1) = tm (4 * k + 2) := by
  have h1 : 4 * k + 1 = 2 * (2 * k) + 1 := by omega
  have h2 : 4 * k + 2 = 2 * (2 * k + 1) := by omega
  rw [h1, h2, tm_odd, tm_even, tm_even, tm_odd]

private lemma tm_no_overlap :
    ∀ L, 1 ≤ L → ∀ i, ¬ (∀ m ≤ L, tm (i + m) = tm (i + L + m)) := by
  intro L
  induction L using Nat.strong_induction_on with
  | h L ih =>
    intro hL i h
    by_cases hL1 : L = 1
    · subst hL1
      have h0 : tm i = tm (i + 1) := by simpa using h 0 (by omega)
      have h1 : tm (i + 1) = tm (i + 2) := by simpa [Nat.add_assoc] using h 1 (by omega)
      rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have he : k + k = 2 * k := by omega
        rw [he] at h0
        exact tm_even_ne k h0
      · have he1 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
        have he2 : 2 * k + 1 + 2 = 2 * (k + 1) + 1 := by omega
        rw [he1, he2] at h1
        exact tm_even_ne (k + 1) h1
    · by_cases hLeven : L % 2 = 0
      · obtain ⟨L', rfl⟩ : ∃ L', L = 2 * L' := ⟨L / 2, by omega⟩
        have hL'lt : L' < 2 * L' := by omega
        have hL'pos : 1 ≤ L' := by omega
        rcases Nat.even_or_odd i with ⟨i', hi'⟩ | ⟨i', hi'⟩
        · have hi : i = 2 * i' := by omega
          subst hi
          apply ih L' hL'lt hL'pos i'
          intro m' hm'
          have hm := h (2 * m') (by omega)
          have e1 : 2 * i' + 2 * m' = 2 * (i' + m') := by omega
          have e2 : 2 * i' + 2 * L' + 2 * m' = 2 * (i' + L' + m') := by omega
          rw [e1, e2, tm_even, tm_even] at hm
          exact hm
        · subst hi'
          apply ih L' hL'lt hL'pos i'
          intro m' hm'
          by_cases hm0 : m' = 0
          · subst hm0
            have h0 := h 0 (by omega)
            have e1 : 2 * i' + 1 + 0 = 2 * i' + 1 := by omega
            have e2 : 2 * i' + 1 + 2 * L' + 0 = 2 * (i' + L') + 1 := by omega
            rw [e1, e2, tm_odd, tm_odd] at h0
            simpa using h0
          · have hm := h (2 * m' - 1) (by omega)
            have e1 : 2 * i' + 1 + (2 * m' - 1) = 2 * (i' + m') := by omega
            have e2 : 2 * i' + 1 + 2 * L' + (2 * m' - 1) = 2 * (i' + L' + m') := by omega
            rw [e1, e2, tm_even, tm_even] at hm
            exact hm
      · have hL3 : 3 ≤ L := by omega
        have halt_low : ∀ t < L, tm (i + t) ≠ tm (i + t + 1) := by
          intro t ht
          have h1 := h t (by omega)
          have h2 := h (t + 1) (by omega)
          have h2' : tm (i + t + 1) = tm (i + L + t + 1) := by
            simpa [Nat.add_assoc] using h2
          by_cases he : (i + t) % 2 = 0
          · have e1 : i + t = 2 * ((i + t) / 2) := by omega
            rw [e1]
            exact tm_even_ne ((i + t) / 2)
          · have e1 : i + L + t = 2 * ((i + L + t) / 2) := by omega
            rw [h1, h2', e1]
            exact tm_even_ne ((i + L + t) / 2)
        have halt : ∀ t < 2 * L, tm (i + t) ≠ tm (i + t + 1) := by
          intro t ht
          by_cases htl : t < L
          · exact halt_low t htl
          · have hs : t - L < L := by omega
            have h1 := h (t - L) (by omega)
            have h2 := h (t - L + 1) (by omega)
            have e1 : i + L + (t - L) = i + t := by omega
            have e2 : i + L + (t - L + 1) = i + t + 1 := by omega
            have e3 : i + (t - L + 1) = i + (t - L) + 1 := by omega
            rw [e1] at h1
            rw [e2, e3] at h2
            rw [← h1, ← h2]
            exact halt_low (t - L) hs
        let k := (i + 2) / 4
        let t := 4 * k + 1 - i
        have ht : t < 2 * L := by omega
        have e1 : i + t = 4 * k + 1 := by omega
        have hne := halt t ht
        rw [e1] at hne
        exact hne (tm_four k)

private def val (n : ℕ) : ℕ :=
  (tm (n + 1)).toNat + 1 - (tm n).toNat

private lemma val_diff_int (n : ℕ) :
    (val n : ℤ) - 1 = ((tm (n + 1)).toNat : ℤ) - ((tm n).toNat : ℤ) := by
  unfold val
  cases tm n <;> cases tm (n + 1) <;> decide

private def w (n : ℕ) : Fin 4 :=
  ⟨val n, by unfold val; cases tm n <;> cases tm (n + 1) <;> decide⟩

private lemma telescope {L i : ℕ} (h : ∀ j < L, val (i + j) = val (i + L + j)) :
    ∀ m ≤ L, ((tm (i + m)).toNat : ℤ) - ((tm i).toNat : ℤ) =
      ((tm (i + L + m)).toNat : ℤ) - ((tm (i + L)).toNat : ℤ) := by
  intro m
  induction m with
  | zero =>
    intro _
    simp
  | succ m ihm =>
    intro hm
    have ih := ihm (by omega)
    have hv := h m (by omega)
    have hvi : (val (i + m) : ℤ) - 1 = (val (i + L + m) : ℤ) - 1 := by omega
    rw [val_diff_int, val_diff_int] at hvi
    have e1 : i + (m + 1) = i + m + 1 := by omega
    have e2 : i + L + (m + 1) = i + L + m + 1 := by omega
    rw [e1, e2]
    omega

private lemma w_squarefree (L : ℕ) (hL : 1 ≤ L) (i : ℕ) :
    ¬ (∀ j < L, w (i + j) = w (i + L + j)) := by
  intro hw
  have hv : ∀ j < L, val (i + j) = val (i + L + j) := by
    intro j hj
    exact congrArg Fin.val (hw j hj)
  have ht := telescope hv
  have htop := ht L le_rfl
  have hbase : ((tm (i + L)).toNat : ℤ) = ((tm i).toNat : ℤ) := by
    cases h1 : tm i <;> cases h2 : tm (i + L) <;> cases h3 : tm (i + L + L) <;>
      simp_all
  apply tm_no_overlap L hL i
  intro m hm
  have htm := ht m hm
  rw [hbase] at htm
  have heq : ((tm (i + m)).toNat : ℤ) = ((tm (i + L + m)).toNat : ℤ) := by omega
  cases h1 : tm (i + m) <;> cases h2 : tm (i + L + m) <;> simp_all

end OMA.P_arxiv_2005_05505_R1_H1

theorem OMA.solution : OMA.R_arxiv_2005_05505_R1.H1 := by
  open OMA.S_arxiv_2005_05505 OMA.P_arxiv_2005_05505_R1_H1 in
  rintro p ⟨a, b, c, hb, rfl⟩
  refine ⟨w, ?_⟩
  rintro ⟨h, hne, i, hocc⟩
  set A := a.flatMap h
  set u := b.flatMap h
  set C := c.flatMap h
  have hflat : (a ++ b ++ b ++ c).flatMap h = A ++ u ++ u ++ C := by
    simp [A, u, C, List.flatMap_append]
  have hu_pos : 1 ≤ u.length := by
    rcases List.exists_mem_of_ne_nil b hb with ⟨x, hx⟩
    have hx_mem : x ∈ a ++ b ++ b ++ c := by simp [hx]
    have hxn : h x ≠ [] := hne x hx_mem
    have hu_ne : u ≠ [] := by
      intro hu0
      have hsub : ∀ y ∈ h x, y ∈ u := fun y hy => List.mem_flatMap.mpr ⟨x, hx, hy⟩
      rcases List.exists_mem_of_ne_nil (h x) hxn with ⟨y, hy⟩
      have := hsub y hy
      simp [hu0] at this
    exact List.length_pos_iff.mpr hu_ne
  apply w_squarefree u.length hu_pos (i + A.length)
  intro j hj
  have hidx1 : A.length + j < ((a ++ b ++ b ++ c).flatMap h).length := by
    rw [hflat]; simp; omega
  have hidx2 : A.length + u.length + j < ((a ++ b ++ b ++ c).flatMap h).length := by
    rw [hflat]; simp; omega
  have get1 := congrArg (fun l => l[A.length + j]?) hocc
  have get2 := congrArg (fun l => l[A.length + u.length + j]?) hocc
  rw [List.getElem?_eq_getElem (by simpa using hidx1),
      List.getElem?_eq_getElem hidx1] at get1
  rw [List.getElem?_eq_getElem (by simpa using hidx2),
      List.getElem?_eq_getElem hidx2] at get2
  simp only [List.getElem_ofFn, Option.some.injEq] at get1 get2
  have rhs1 : ((a ++ b ++ b ++ c).flatMap h)[A.length + j]'hidx1 = u[j]'hj := by
    simp only [hflat]
    rw [List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega),
        List.getElem_append_right (by omega)]
    congr 1
    omega
  have rhs2 : ((a ++ b ++ b ++ c).flatMap h)[A.length + u.length + j]'hidx2 = u[j]'hj := by
    simp only [hflat]
    rw [List.getElem_append_left (by simp; omega),
        List.getElem_append_right (by simp)]
    congr 1
    simp
  rw [rhs1] at get1
  rw [rhs2] at get2
  have e1 : i + A.length + j = i + (A.length + j) := by omega
  have e2 : i + A.length + u.length + j = i + (A.length + u.length + j) := by omega
  rw [e1, e2, get1, get2]
