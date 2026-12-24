import OMAReductions.R_arxiv_1809_04421_R1

-- The fuel-count recurrence is that of @artnoage in the parent reduction.
-- A profile stores numbers of cuts into j nonempty postorder trees.
-- The maximum wraps the left forest, then forces a boundary before the right forest.
namespace OMA.R_arxiv_1809_04421_R1_H3_R1

def H1 : Prop :=
  ∀ c : ℕ → List ℕ → ℕ, (∀ fuel, c fuel [] = 1) →
    (∀ fuel v m, c (fuel+1) (v ++ [m]) = if v.all (fun x ↦ decide (x < m)) then
      ∑ i ∈ Finset.range (v.length+1), c fuel (v.take i) * c fuel (v.drop i) else 0) →
    ∃ F : List ℕ → ℕ → ℕ,
    (∀ w : List ℕ, w ≠ [] → ∀ fuel ≥ w.length, F w 1 = c fuel w) ∧
    (F [] = fun i => if i = 0 then 1 else 0) ∧
    ∀ (L R : List ℕ) (m : ℕ), (∀ x ∈ L ++ R, x < m) →
      F (L ++ [m] ++ R) = fun j => match j with
        | 0 => 0
        | n+1 => ∑ i ∈ Finset.range (n+1),
            (F L i + 2 * F L (i+1) + F L (i+2)) * F R (n-i)

def H2 : Prop :=
  ∀ F : List ℕ → ℕ → ℕ, ((F [] = fun i => if i = 0 then 1 else 0) ∧
    ∀ (L R : List ℕ) (m : ℕ), (∀ x ∈ L ++ R, x < m) →
      F (L ++ [m] ++ R) = fun j => match j with
        | 0 => 0
        | n+1 => ∑ i ∈ Finset.range (n+1),
            (F L i + 2 * F L (i+1) + F L (i+2)) * F R (n-i)) →
    ∀ P : ℕ → (ℕ → ℕ) → Prop, P 0 (fun i => if i = 0 then 1 else 0) →
      (∀ a b f g, P a f → P b g →
        P (a+b+1) (fun j => match j with
          | 0 => 0
          | n+1 => ∑ i ∈ Finset.range (n+1), (f i + 2*f (i+1) + f (i+2)) * g (n-i))) →
      ∀ w : List ℕ, w.Nodup → P w.length (F w)

def H3 : Prop :=
  {p : ℕ | p.Prime ∧ p % 4 = 3 ∧
    ∃ P : ℕ → (ℕ → ℕ) → Prop, P 0 (fun i => if i = 0 then 1 else 0) ∧
      (∀ a b f g, P a f → P b g →
        P (a+b+1) (fun j => match j with
          | 0 => 0
          | n+1 => ∑ i ∈ Finset.range (n+1), (f i + 2*f (i+1) + f (i+2)) * g (n-i))) ∧
      ∀ n ≤ p+1, ∀ f, P n f → f 1 ≠ p}.Infinite

theorem main : H1 → H2 → H3 → OMA.R_arxiv_1809_04421_R1.H3 := by
  intro profiles generate exclude
  -- Explicit structural recursion on fuel, definitionally the parent's count.
  let recBody : (k : ℕ) → Nat.below (motive := fun _ => List ℕ → ℕ) k → List ℕ → ℕ :=
    fun n hist w =>
      (match (motive := (k : ℕ) → List ℕ → Nat.below (motive := fun _ => List ℕ → ℕ) k → ℕ)
          n, w.reverse with
        | _, [] => fun _ => 1
        | 0, _ :: _ => fun _ => 0
        | Nat.succ _, m :: tail => fun prev =>
          let v := tail.reverse
          if v.all (fun x ↦ decide (x < m)) then
            ∑ i ∈ Finset.range (v.length + 1), prev.1 (v.take i) * prev.1 (v.drop i)
          else 0) hist
  let c := fun k => Nat.brecOn (motive := fun _ => List ℕ → ℕ) k recBody
  have empty : ∀ fuel, c fuel [] = 1 := by intro fuel; cases fuel <;> rfl
  have snoc : ∀ fuel v m, c (fuel+1) (v ++ [m]) = if v.all (fun x ↦ decide (x < m)) then
      ∑ i ∈ Finset.range (v.length+1), c fuel (v.take i) * c fuel (v.drop i) else 0 := by
    intro fuel v m
    refine (congrFun (Nat.brecOn.eq (motive := fun _ => List ℕ → ℕ) (fuel+1) recBody)
      (v++[m])).trans ?_
    unfold recBody
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,List.reverse_reverse]
    <;> rfl'
  obtain ⟨F,agrees,rule⟩ := profiles c empty snoc
  apply Set.Infinite.mono _ exclude
  intro p hp
  obtain ⟨hprime,hmod,P,base,close,avoid⟩ := hp
  refine ⟨hprime,hmod,?_⟩
  intro fuel hf v m hv _ nd hm _
  have bound : (v++[m]).length ≤ fuel+1 := by simpa
  have h := avoid _ (bound.trans (by omega)) _ (generate F rule P base close _ nd)
  have he : v.all (fun x => decide (x < m)) = true := by simpa using hm
  rw [agrees _ (by simp) _ bound, snoc, if_pos he] at h
  exact (by convert h using 1 <;> rfl')
end OMA.R_arxiv_1809_04421_R1_H3_R1
