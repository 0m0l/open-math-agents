import OMAReductions.R_mo_439133_R1

-- Credit: @vavo
open OMA.S_mo_439133

private theorem commute (x y : ℕ) (l : List ℕ) :
    insertSorted x (insertSorted y l) = insertSorted y (insertSorted x l) := by
  induction l <;> simp [insertSorted] <;> split_ifs <;> simp_all [insertSorted] <;> (try split_ifs) <;> (try simp_all) <;> omega

private theorem move (x : ℕ) (hx : x ≠ 0) (a b : List ℕ) :
    normPart (a ++ x :: b) = insertSorted x (normPart (a ++ b)) := by
  induction a <;> simp_all [normPart, apply_ite, commute]

private theorem boundedParts (m d : ℕ) (p : List ℕ) :
    p ∈ partsLe m d ↔ ∃ a : List ℕ, a.sum = d ∧ normPart a = p ∧ ∀ x ∈ a, x ≤ m := by
  induction m, d using partsLe.induct generalizing p with
  | case1 m =>
    rw [partsLe,List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨[],rfl,rfl,nofun⟩
    · rintro ⟨a,h,rfl,-⟩
      induction a <;> simp_all [normPart]
  | case2 d =>
    rw [partsLe]
    constructor
    · simp
    · rintro ⟨a,h,-,ha⟩
      have := List.sum_eq_zero fun x hx => Nat.le_zero.1 (ha x hx)
      omega
  | case3 m d ih jh =>
    rw [partsLe,List.mem_append,ih]
    constructor
    · rintro (⟨a,hs,hp,hb⟩ | h)
      · exact ⟨a,hs,hp,fun x hx => (hb x hx).trans (Nat.le_succ _)⟩
      split_ifs at h with le
      · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
        obtain ⟨a,hs,rfl,ha⟩ := (jh le b).mp hb
        exact ⟨(m+1) :: a, by simp; omega, by simp [normPart], List.forall_mem_cons.2 ⟨le_rfl,ha⟩⟩
      · cases h
    · rintro ⟨a,hs,rfl,ha⟩
      by_cases h : m+1 ∈ a
      · obtain ⟨b,c,rfl⟩ := List.mem_iff_append.mp h
        simp only [List.sum_append,List.sum_cons] at hs
        right
        rw [if_pos (by omega),move _ (by omega)]
        exact List.mem_map_of_mem ((jh (by omega) _).mpr ⟨b ++ c, by simp; omega, rfl, fun x hx => ha x (by simp at hx ⊢; tauto)⟩)
      · exact Or.inl ⟨a,hs,rfl,fun x hx => Nat.le_of_lt_succ ((ha x hx).lt_of_ne fun e => h (e ▸ hx :))⟩

theorem OMA.solution : OMA.R_mo_439133_R1.H3 := by
  intro d p
  rw [partsOf,List.mem_toFinset,boundedParts]
  exact ⟨fun ⟨a,h,e,_⟩ => ⟨a,h,e⟩, fun ⟨a,h,e⟩ => ⟨a,h,e,fun x hx => h ▸ List.le_sum_of_mem hx⟩⟩
