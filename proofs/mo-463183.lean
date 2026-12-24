import OMAStatements.S_mo_463183
import Mathlib
open OMA.S_mo_463183
private theorem impossible (x : A) (h : x ∈ imp (neg ∅) ∅) : False :=
  (h (fun _ => 0) fun _ ha => ha.elim).elim fun _ hh => hh.1
theorem OMA.solution : type_of% @OMA.S_mo_463183.main := by
  rintro ⟨r,hr⟩
  let f : A := fun _ => 0
  obtain ⟨y,-,hay⟩ := hr Set.univ ∅ ∅ f (by intro a ha; obtain ⟨_,hh,_⟩ := ha f trivial; cases hh)
  obtain ⟨n,hn,hm⟩ := hay 0
  let b := if y 0 = 0 then 1 else 0
  let w := tag b f
  let D (k : ℕ) := ((Encodable.decode k : Option (List ℕ)).getD []).length
  let L := (List.ofFn (fun j : Fin n => D j.val)).sum + 1
  let g : A := fun k => match (Encodable.decode k : Option (List ℕ)) with
    | some (i :: l) => if L ≤ l.length then w i + 1 else 0
    | _ => 0
  have hg (a : A) : App g a w := fun i =>
    ⟨L, by simp [g,query,L], fun m h => by simp [g,query,Nat.not_le_of_lt h]⟩
  have same (j : Fin n) : g j = 0 := by
    have h : D j < L := Nat.lt_succ_of_le (List.le_sum_of_mem (List.mem_ofFn.mpr ⟨j,rfl⟩))
    unfold g
    split <;> grind
  have he (m : ℕ) (h : m ≤ n) : query 0 m f = query 0 m g := by
    unfold query
    congr 3
    funext j
    exact (same (j.castLE h)).symm
  let Y : Set A := if b = 0 then Set.univ else ∅
  let Z : Set A := if b = 0 then ∅ else Set.univ
  have hw : w ∈ disj Y Z := by
    by_cases h : y 0 = 0 <;> simp [disj, Y, Z, w, b, h]
  obtain ⟨z,hz,haz⟩ := hr ∅ Y Z g (fun a _ => ⟨w, hw, hg a⟩)
  have eqn : z 0 = y 0 := by obtain ⟨k,hk,hl⟩ := haz 0; grind
  rcases hz with ⟨u,hu,rfl⟩ | ⟨u,hu,rfl⟩
  · change 0 = y 0 at eqn
    apply impossible u
    grind
  · change 1 = y 0 at eqn
    apply impossible u
    grind
