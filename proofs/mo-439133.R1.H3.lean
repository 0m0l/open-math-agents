import OMAReductions.R_mo_439133_R1

-- Credit: @vavo
open OMA.S_mo_439133

private theorem commute (x y : ℕ) (l : List ℕ) :
    insertSorted x (insertSorted y l) = insertSorted y (insertSorted x l) := by
  induction l with
  | nil =>
    simp only [insertSorted]
    split_ifs <;> simp_all <;> omega
  | cons a l ih =>
    simp only [insertSorted]
    split_ifs <;> simp_all [insertSorted] <;> split_ifs <;> simp_all <;> omega

private theorem move (x : ℕ) (hx : x ≠ 0) (a b : List ℕ) :
    normPart (a ++ x :: b) = insertSorted x (normPart (a ++ b)) := by
  induction a with
  | nil => simp [normPart,hx]
  | cons y a ih =>
    simp only [List.cons_append,normPart,ih]
    split
    · rfl
    · exact commute _ _ _

private theorem boundedParts (m d : ℕ) (p : List ℕ) :
    p ∈ partsLe m d ↔ ∃ a : List ℕ, a.sum = d ∧ normPart a = p ∧ ∀ x ∈ a, x ≤ m := by
  induction m, d using partsLe.induct generalizing p with
  | case1 m =>
    rw [partsLe,List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨[],rfl,rfl,by simp⟩
    · rintro ⟨a,h,rfl,hb⟩
      clear hb m
      induction a with
      | nil => rfl
      | cons x a ih =>
        rw [List.sum_cons] at h
        simp [normPart,show x = 0 by omega,ih (by omega)]
  | case2 d =>
    rw [partsLe]
    constructor
    · simp
    · rintro ⟨a,hs,hp,ha⟩
      have z : a.sum = 0 := by
        clear hs hp
        induction a with
        | nil => rfl
        | cons x a ih =>
          simp only [List.forall_mem_cons] at ha
          rw [List.sum_cons,ih ha.2]; omega
      omega
  | case3 m d ih jh =>
    rw [partsLe,List.mem_append,ih]
    constructor
    · rintro (⟨a,hs,hp,hb⟩ | h)
      · exact ⟨a,hs,hp,fun x hx => (hb x hx).trans (Nat.le_succ _)⟩
      split at h
      · rename_i le
        obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
        obtain ⟨a,hs,rfl,ha⟩ := (jh le b).mp hb
        exact ⟨(m+1) :: a, by rw [List.sum_cons]; omega, by simp [normPart], by simp only [List.forall_mem_cons]; exact ⟨le_rfl,ha⟩⟩
      · simp at h
    · rintro ⟨a,hs,rfl,ha⟩
      by_cases h : m+1 ∈ a
      · obtain ⟨b,c,rfl⟩ := List.mem_iff_append.mp h
        simp only [List.sum_append,List.sum_cons] at hs
        have le : m + 1 ≤ d + 1 := by omega
        right
        rw [if_pos le,move _ (by omega)]
        apply List.mem_map.mpr
        refine ⟨normPart (b ++ c), (jh le _).mpr ⟨b ++ c, ?_,rfl,?_⟩,rfl⟩
        · rw [List.sum_append]; omega
        · intro x hx
          apply ha
          simp_all only [List.mem_append,List.mem_cons]
          tauto
      · exact Or.inl ⟨a,hs,rfl,fun x hx => Nat.lt_succ_iff.mp
          (lt_of_le_of_ne (ha x hx) (fun e => h (by subst x; exact hx)))⟩

theorem OMA.solution : OMA.R_mo_439133_R1.H3 := by
  intro d p
  rw [partsOf,List.mem_toFinset,boundedParts]
  constructor
  · rintro ⟨a,hs,hp,_⟩
    exact ⟨a,hs,hp⟩
  · rintro ⟨a,rfl,rfl⟩
    refine ⟨a,rfl,rfl,?_⟩
    intro x hx
    obtain ⟨b,c,rfl⟩ := List.mem_iff_append.mp hx
    rw [List.sum_append,List.sum_cons]
    omega
