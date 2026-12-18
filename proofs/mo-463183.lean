import OMAStatements.S_mo_463183
import Mathlib
open OMA.S_mo_463183
private theorem forced {r f g y z : A} {n : ℕ} (hn : r (query 0 n f) = y 0 + 1) (hm : ∀ m < n, r (query 0 m f) = 0) (he : ∀ m ≤ n, query 0 m f = query 0 m g) (hz : App r g z) : z 0 = y 0 := by
  obtain ⟨k,hk,hl⟩ := hz 0
  rcases lt_trichotomy k n with h|h|h
  · rw [← he k h.le, hm k h] at hk
    omega
  · subst k
    rw [← he n le_rfl, hn] at hk
    omega
  · have t := hl n h
    rw [← he n le_rfl, hn] at t
    omega
private theorem impossible (x : A) (h : x ∈ imp (neg ∅) ∅) : False := by
  have t : (fun _ => 0) ∈ neg ∅ := by intro a ha; cases ha
  obtain ⟨_,hh,_⟩ := h _ t
  exact hh
theorem OMA.solution : type_of% @OMA.S_mo_463183.main := by
  classical
  rintro ⟨r,hr⟩
  let f : A := fun _ => 0
  have hf : f ∈ imp (neg Set.univ) (disj ∅ ∅) := by
    intro a ha
    obtain ⟨_,hh,_⟩ := ha f (Set.mem_univ _)
    cases hh
  obtain ⟨y,hy,hay⟩ := hr Set.univ ∅ ∅ f hf
  obtain ⟨n,hn,hm⟩ := hay 0
  let b := if y 0 = 0 then 1 else 0
  let w := tag b f
  let D (k : ℕ) := ((Encodable.decode k : Option (List ℕ)).getD []).length
  let L := (List.ofFn (fun j : Fin n => D j.val)).sum + 1
  let g : A := fun k => match (Encodable.decode k : Option (List ℕ)) with
    | some (i :: l) => if L ≤ l.length then w i + 1 else 0
    | _ => 0
  have hg (a : A) : App g a w := by
    intro i
    refine ⟨L, ?_, ?_⟩
    · simp only [g,query,Encodable.encodek,List.length_ofFn,le_refl,if_true]
    · intro m h
      simp only [g,query,Encodable.encodek,List.length_ofFn,Nat.not_le_of_lt h,if_false]
  have same (j : Fin n) : g j = 0 := by
    have h : D j < L := Nat.lt_succ_of_le (List.le_sum_of_mem (List.mem_ofFn.mpr ⟨j,rfl⟩))
    unfold g
    cases e : (Encodable.decode j.val : Option (List ℕ)) with
    | none => rfl
    | some l => cases l with
      | nil => rfl
      | cons i l =>
        have e' : D j = l.length + 1 := by simp only [D,e,Option.getD_some,List.length_cons]
        rw [e'] at h
        exact if_neg (by omega)
  have he (m : ℕ) (h : m ≤ n) : query 0 m f = query 0 m g := by
    unfold query
    congr 2
    apply congrArg List.ofFn
    funext j
    exact (same ⟨j.val, lt_of_lt_of_le j.isLt h⟩).symm
  let Y : Set A := if b = 0 then Set.univ else ∅
  let Z : Set A := if b = 0 then ∅ else Set.univ
  have hw : w ∈ disj Y Z := by
    by_cases h : y 0 = 0
    · exact Or.inr ⟨f, by simp [Z,b,h], by simp [w,b,h]⟩
    · exact Or.inl ⟨f, by simp [Y,b,h], by simp [w,b,h]⟩
  obtain ⟨z,hz,haz⟩ := hr ∅ Y Z g (fun a _ => ⟨w, hw, hg a⟩)
  have eqn := forced hn hm he haz
  rcases hz with ⟨u,hu,rfl⟩ | ⟨u,hu,rfl⟩
  · change 0 = y 0 at eqn
    apply impossible u
    simpa [Y,b,eqn.symm] using hu
  · change 1 = y 0 at eqn
    apply impossible u
    simpa [Z,b,eqn.symm] using hu
