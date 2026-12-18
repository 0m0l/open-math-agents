import OMAStatements.S_oeis_a055171

/-! A gap between the leading frequency and all followers for h further
stages lets a newly created label run through every frequency from 1 to h+1.
This separates the elementary record-growth law from a quantitative question
about the two leading counts in Kimberling’s sequence. Source: https://oeis.org/A055171 -/

namespace OMA.R_oeis_a055171_R1
open OMA.S_oeis_a055171

private lemma unique_labels (xs : List ℕ) : xs.eraseDups.Nodup := by
  have aux (l acc : List ℕ) (ha : acc.Nodup) :
      (List.eraseDupsBy.loop (· == ·) l acc).Nodup := by
    induction l generalizing acc with
    | nil => simpa [List.eraseDupsBy.loop] using ha
    | cons x l ih =>
      simp only [List.eraseDupsBy.loop]
      split
      · exact ih _ ha
      · rename_i hn
        apply ih
        apply List.nodup_cons.mpr
        refine ⟨?_,ha⟩
        intro hx
        have h : acc.any (x == ·) = true := List.any_eq_true.mpr ⟨x,hx,by simp⟩
        simp_all
  exact aux xs [] (by simp)

private theorem segment_count (xs : List ℕ) (v : ℕ) :
    (nextSegment xs).count v =
      (if v ∈ xs then 1 else 0) + (xs.eraseDups.map xs.count).count v := by
  have aux (ls : List ℕ) :
      (ls.flatMap (fun x => [x,xs.count x])).count v =
        ls.count v + (ls.map xs.count).count v := by
    induction ls with
    | nil => simp
    | cons x ls ih =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons,
        List.count_cons, ih]
      omega
  rw [nextSegment, aux, (unique_labels xs).count]
  simp only [List.mem_eraseDups]

private theorem stage_count (n v : ℕ) :
    (stage (n+1)).count v = (stage n).count v +
      (if v ∈ stage n then 1 else 0) + ((stage n).eraseDups.map (stage n).count).count v := by
  rw [stage,List.count_append,segment_count,Nat.add_assoc]

private theorem counts_mono {n t : ℕ} (h : n ≤ t) (v : ℕ) :
    (stage n).count v ≤ (stage t).count v := by
  induction t,h using Nat.le_induction with
  | base => rfl
  | succ k _ ih => rw [stage_count]; omega

private theorem persists {s t v : ℕ} (hst : s ≤ t) (h : v ∈ stage s) : v ∈ stage t :=
  List.count_pos_iff.mp ((List.count_pos_iff.mpr h).trans_le (counts_mono hst v))

private theorem grows {n x : ℕ} (h : x ∈ stage n) :
    (stage n).count x < (stage (n+1)).count x := by rw [stage_count,if_pos h]; omega

private theorem emitted {n x : ℕ} (h : x ∈ stage n) : (stage n).count x ∈ stage (n+1) := by
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨x,List.mem_eraseDups.mpr h,by simp⟩

private theorem mapped_count {f : ℕ → ℕ} (ls : List ℕ) (x v : ℕ)
    (h : ∀ z ∈ ls, f z = v ↔ z = x) : (ls.map f).count v = ls.count x := by
  induction ls with
  | nil => rfl
  | cons z ls ih =>
    have hz : f z = v ↔ z=x := h z (by simp)
    have ht := ih (fun a ha => h a (by simp [ha]))
    simp only [List.map_cons,List.count_cons,ht,beq_iff_eq]
    split <;> split <;> simp_all

/-- A single producer creates one copy of a previously unseen label. -/
private theorem born_once {n x v : ℕ} (hx : x ∈ stage n) (hv : v ∉ stage n)
    (only : ∀ z ∈ stage n, (stage n).count z = v ↔ z = x) :
    (stage (n+1)).count v = 1 := by
  have hmap := mapped_count (stage n).eraseDups x v
    (fun z hz => only z (List.mem_eraseDups.mp hz))
  rw [stage_count,hmap,List.count_eq_zero.mpr hv,if_neg hv,(unique_labels (stage n)).count,
    if_pos (List.mem_eraseDups.mpr hx)]

/-- An existing label grows by exactly one in a stage that never counts up to it. -/
private theorem unit_step {n v : ℕ} (hv : v ∈ stage n)
    (skip : ∀ z ∈ stage n, (stage n).count z ≠ v) :
    (stage (n+1)).count v = (stage n).count v + 1 := by
  have nomap : v ∉ (stage n).eraseDups.map (stage n).count := by
    rintro h
    obtain ⟨z,hz,eq⟩ := List.mem_map.mp h
    exact skip z (List.mem_eraseDups.mp hz) eq
  rw [stage_count,if_pos hv,List.count_eq_zero.mpr nomap,Nat.add_zero]

/-- A label that is fresh and isolated from all other counts for a window
emits every number from one through the length of that window. -/
theorem coverage_window {n h x : ℕ} (hx : x ∈ stage n)
    (fresh : (stage n).count x ∉ stage n)
    (separated : ∀ z ∈ stage (n+h), z ≠ x → (stage (n+h)).count z < (stage n).count x) :
    ∀ m, 0 < m → m ≤ h+1 → m ∈ stage (n+m+1) := by
  let v := (stage n).count x
  have early {j z : ℕ} (hj : j ≤ h) (hz : z ∈ stage (n+j)) (hne : z ≠ x) :
      (stage (n+j)).count z < v :=
    (counts_mono (by omega : n+j ≤ n+h) z).trans_lt
      (separated z (persists (by omega) hz) hne)
  have only : ∀ z ∈ stage n, (stage n).count z = v ↔ z=x := by
    intro z hz
    refine ⟨fun eq => ?_,fun eq => eq ▸ rfl⟩
    by_contra hn
    have lt := early (j:=0) (by omega) (by simpa using hz) hn
    exact (by simpa using lt : (stage n).count z < v).ne eq
  have one : (stage (n+1)).count v = 1 := born_once hx fresh only
  have born : v ∈ stage (n+1) := emitted hx
  have count (i : ℕ) (hi : i ≤ h) : (stage (n+1+i)).count v = i+1 := by
    induction i with
    | zero => simpa using one
    | succ i ih =>
      have base := ih (by omega)
      have seen : v ∈ stage (n+1+i) := persists (by omega) born
      have absent : ∀ z ∈ stage (n+1+i), (stage (n+1+i)).count z ≠ v := by
        intro z hz
        by_cases eq : z=x
        · subst z
          exact (lt_of_lt_of_le (grows hx) (counts_mono (by omega : n+1 ≤ n+1+i) x)).ne'
        · have lt := early (j:=i+1) (by omega) (by simpa [Nat.add_assoc,Nat.add_comm i 1] using hz) eq
          simpa [Nat.add_assoc,Nat.add_comm i 1] using lt.ne
      exact (unit_step seen absent).trans (by omega)
  intro m hm bound
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
  have hi : i≤h := by omega
  have result := emitted (persists (by omega : n+1 ≤ n+1+i) born)
  rw [count i hi] at result
  convert result using 2; omega


/-- A current maximum multiplicity is a fresh label at every positive stage. -/
def H1 : Prop := ∀ n : ℕ, 0<n → ∀ x ∈ stage n,
  (∀ z ∈ stage n, (stage n).count z ≤ (stage n).count x) → (stage n).count x ∉ stage n

/-- Arbitrarily long intervals in which the other multiplicities remain below
the initial multiplicity of the chosen label. -/
def H2 : Prop := ∀ h : ℕ, ∃ n : ℕ, 0<n ∧ ∃ x ∈ stage n,
  ∀ z ∈ stage (n+h), z ≠ x → (stage (n+h)).count z < (stage n).count x

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a055171.main := by
  intro fresh windows m hm
  obtain ⟨n,hn,x,hx,sep⟩ := windows m
  have max : ∀ z ∈ stage n, (stage n).count z ≤ (stage n).count x := by
    intro z hz
    by_cases eq : z=x
    · rw [eq]
    · exact (counts_mono (by omega : n ≤ n+m) z).trans
        (sep z (persists (by omega) hz) eq).le
  exact ⟨_,coverage_window hx (fresh n hn x hx max) sep m hm (by omega)⟩

end OMA.R_oeis_a055171_R1
