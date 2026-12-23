import OMAReductions.R_oeis_a372128_R1

/-!
Recurrent joins for Sigrist's sequence. A failure of the least-gap
condition, in the presence of recurrent tests on some proper submask,
forces a fixed submask d with an isolated missing bottom in every late
test. The upper vertices are distinct, including all intermediate joins.
The two hypotheses below are sufficient conditions.
-/
namespace OMA.R_oeis_a372128_R1_H2_R2
open OMA.S_oeis_a372128 OMA.R_oeis_a372128_R1

/-- It suffices to start somewhere strictly below each mask. For example,
recurrence of the one-bit tests with at most two exceptional bits suffices. -/
def H1 : Prop := ∀ m : ℕ, 0 < m → (∀ r : ℕ, m ≠ 2^r) →
    (∀ r s : ℕ, r < s → m ≠ 2^r + 2^s) →
    ∃ d : ℕ, 0 < d ∧ d < m ∧ (d ||| m) = m ∧
      ∀ N : ℕ, ∃ k ≥ N, (d ||| a (k+1)) ∉ terms k

/-- Exclude persistent isolation. If the late d-tests avoid every
remaining bit, one of them arbitrarily far out leaves a second vertex
of the same interval unused. Only one further vertex is required. -/
def H2 : Prop := ∀ m d : ℕ, 0 < d → d < m → (d ||| m) = m →
    (∀ r : ℕ, m ≠ 2^r) → (∀ r s : ℕ, r < s → m ≠ 2^r + 2^s) →
    (∀ N : ℕ, ∃ k ≥ N, (d ||| a (k+1)) ∉ terms k) →
    (∃ B : ℕ, ∀ k ≥ B, (d ||| a (k+1)) ∉ terms k →
      (a (k+1) &&& m ||| d) = d) →
    ∀ N : ℕ, ∃ k ≥ N, (d ||| a (k+1)) ∉ terms k ∧
      ∃ e : ℕ, d < e ∧ (d ||| e) = e ∧ (e ||| m) = m ∧ (e ||| a (k+1)) ∉ terms k

theorem uniform_cut {P : ℕ → ℕ → Prop} (m : ℕ)
    (h : ∀ e ≤ m, ∃ B, ∀ k ≥ B, P e k) :
    ∃ B, ∀ k ≥ B, ∀ e ≤ m, P e k := by
  induction m with
  | zero =>
    obtain ⟨B,t⟩ := h 0 le_rfl
    refine ⟨B, fun k hk e he => ?_⟩
    simpa [Nat.eq_zero_of_le_zero he] using t k hk
  | succ m ih =>
    obtain ⟨B,t⟩ := h (m+1) le_rfl
    obtain ⟨C,s⟩ := ih (fun e he => h e (by omega))
    refine ⟨max B C, fun k hk e he => ?_⟩
    rcases Nat.eq_or_lt_of_le he with rfl | lt
    · exact t k (by omega)
    · exact s k (by omega) e (by omega)

theorem isolated {m d : ℕ} (sub : (d ||| m) = m)
    (maximal : ∀ e, d < e → (e ||| m) = m →
      ¬ ∀ N : ℕ, ∃ k ≥ N, (e ||| a (k+1)) ∉ terms k) :
    ∃ B : ℕ, ∀ k ≥ B, (d ||| a (k+1)) ∉ terms k →
      (a (k+1) &&& m ||| d) = d ∧
      ∀ e, d < e → (e ||| m) = m → (e ||| a (k+1)) ∈ terms k := by
  have h : ∀ e ≤ m, ∃ B, ∀ k ≥ B, d < e → (e ||| m) = m →
      (e ||| a (k+1)) ∈ terms k := by
    intro e _
    by_cases h : d < e ∧ (e ||| m) = m
    · have x := maximal e h.1 h.2
      push Not at x
      obtain ⟨B,hB⟩ := x
      exact ⟨B, fun k hk _ _ => hB k hk⟩
    · exact ⟨0, fun _ _ lt eq => False.elim (h ⟨lt,eq⟩)⟩
  obtain ⟨B,hB⟩ := uniform_cut m h
  refine ⟨B, fun k hk fresh => ?_⟩
  have old : ∀ e, d < e → (e ||| m) = m → (e ||| a (k+1)) ∈ terms k :=
    fun e lt eq => hB k hk e (Nat.left_le_or.trans (le_of_eq eq)) lt eq
  refine ⟨?_, old⟩
  let x := a (k+1)
  have em : (x &&& m ||| d ||| m) = m := by
    rw [Nat.or_assoc, sub, Nat.or_and_distrib_right, Nat.or_self, Nat.and_comm]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_or, Nat.testBit_and]
    grind
  have ex : (x &&& m ||| d ||| x) = (d ||| x) := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_or, Nat.testBit_and]
    grind
  by_contra ne
  exact fresh (ex ▸ old _ (lt_of_le_of_ne Nat.right_le_or (Ne.symm ne)) em)

/-- All vertices above the bottom have distinct labels at a confined test. -/
theorem separate {x d m e f : ℕ} (conf : (x &&& m ||| d) = d)
    (de : (d ||| e) = e) (df : (d ||| f) = f)
    (em : (e ||| m) = m) (fm : (f ||| m) = m)
    (eq : (e ||| x) = (f ||| x)) : e = f := by
  have project : ∀ z : ℕ, (d ||| z) = z → (z ||| m) = m →
      ((z ||| x) &&& m) = z := by
    intro z l r
    apply Nat.eq_of_testBit_eq
    intro j
    have a := congrArg (fun w : ℕ => w.testBit j) conf
    have b := congrArg (fun w : ℕ => w.testBit j) l
    have c := congrArg (fun w : ℕ => w.testBit j) r
    simp only [Nat.testBit_or, Nat.testBit_and] at a b c ⊢
    grind
  have he := project e de em
  rw [eq, project f df fm] at he
  exact he.symm

/-- For any finite set of higher masks, all its labels, together with
the current parent, lie in the history and are pairwise distinct. This
gives a simultaneous cardinal bound, even when the parent overlaps d. -/
theorem simultaneous_count {k m d : ℕ}
    (fresh : (d ||| a (k+1)) ∉ terms k)
    (conf : (a (k+1) &&& m ||| d) = d)
    (old : ∀ e, d < e → (e ||| m) = m → (e ||| a (k+1)) ∈ terms k)
    (S : Finset ℕ) (above : ∀ e ∈ S, d < e ∧ (d ||| e) = e ∧ (e ||| m) = m) :
    S.card + 1 ≤ (terms k).toFinset.card := by
  let x := a (k+1)
  let f : ℕ → ℕ := fun e => e ||| x
  have inj : Set.InjOn f (↑S : Set ℕ) := by
    intro e he g hg eq
    have a := above e he
    have b := above g hg
    exact separate conf a.2.1 b.2.1 a.2.2 b.2.2 eq
  have parent : x ∈ terms k := by
    have h := parent_mem k
    rw [parent_eq_value] at h
    exact h
  have out : x ∉ S.image f := by
    intro hx
    obtain ⟨e,he,eq⟩ := Finset.mem_image.mp hx
    have de := (above e he).2.1
    change (e ||| x) = x at eq
    have same : (d ||| x) = x := calc
      _ = (d ||| (e ||| x)) := by rw [eq]
      _ = x := by rw [← Nat.or_assoc, de, eq]
    exact fresh (same.symm ▸ parent)
  have subset : insert x (S.image f) ⊆ (terms k).toFinset := by
    intro z hz
    apply List.mem_toFinset.mpr
    rcases Finset.mem_insert.mp hz with eq | him
    · exact eq.symm ▸ parent
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp him
    exact old e (above e he).1 (above e he).2.2
  have h := Finset.card_le_card subset
  rw [Finset.card_insert_of_notMem out, Finset.card_image_of_injOn inj] at h
  exact h

theorem recurrent (start : H1) (escape : H2) (m : ℕ) (pos : 0 < m)
    (one : ∀ r : ℕ, m ≠ 2^r) (two : ∀ r s : ℕ, r < s → m ≠ 2^r + 2^s) :
    ∀ N : ℕ, ∃ k ≥ N, (m ||| a (k+1)) ∉ terms k := by
  classical
  let P : ℕ → Prop := fun e => 0 < e ∧ (e ||| m) = m ∧
    ∀ N : ℕ, ∃ k ≥ N, (e ||| a (k+1)) ∉ terms k
  obtain ⟨w,wp,wl,ws,wr⟩ := start m pos one two
  let d := Nat.findGreatest P m
  have hd : P d := Nat.findGreatest_spec wl.le (show P w from ⟨wp,ws,wr⟩)
  obtain ⟨dp,ds,dr⟩ := hd
  have dle : d ≤ m := Nat.left_le_or.trans (le_of_eq ds)
  rcases Nat.eq_or_lt_of_le dle with eq | lt
  · exact eq ▸ dr
  have maximal : ∀ e, d < e → (e ||| m) = m →
      ¬ ∀ N : ℕ, ∃ k ≥ N, (e ||| a (k+1)) ∉ terms k := by
    intro e he sub er
    have ele : e ≤ m := Nat.left_le_or.trans (le_of_eq sub)
    exact Nat.findGreatest_is_greatest (P := P) he ele ⟨dp.trans he, sub, er⟩
  obtain ⟨B,hB⟩ := isolated ds maximal
  obtain ⟨k,hk,fresh,e,he,_,sub,fe⟩ :=
    escape m d dp lt ds one two dr ⟨B, fun k hk hf => (hB k hk hf).1⟩ B
  exact False.elim (fe ((hB k hk fresh).2 e he sub))


theorem eventually_above (b : ℕ) : ∃ N : ℕ, ∀ i ≥ N, b < a (i+1) := by
  induction b with
  | zero => exact ⟨0, fun i _ => seq_pos (i+1) (by omega)⟩
  | succ b ih =>
    obtain ⟨N,hN⟩ := ih
    by_cases h : ∃ j : ℕ, a (j+1) = b+1
    · obtain ⟨j,hj⟩ := h
      refine ⟨max N (j+1), fun i hi => ?_⟩
      have hb := hN i (by omega)
      by_contra! he
      have eq : i+1 = j+1 := seq_injective (Nat.succ_pos i) (Nat.succ_pos j)
        (show a (i+1) = a (j+1) by omega)
      omega
    · refine ⟨N, fun i hi => ?_⟩
      have hb := hN i hi
      have ne : a (i+1) ≠ b+1 := fun e => h ⟨i,e⟩
      omega

theorem main : H1 → H2 → OMA.R_oeis_a372128_R1.H2 := by
  intro start escape m K pos one two _ _
  obtain ⟨N,hN⟩ := eventually_above m
  obtain ⟨i,hi,fresh⟩ := recurrent start escape m pos one two (max K N)
  exact ⟨i, by omega, ne_of_gt ((hN i (by omega)).trans_le Nat.right_le_or), fresh⟩

end OMA.R_oeis_a372128_R1_H2_R2
