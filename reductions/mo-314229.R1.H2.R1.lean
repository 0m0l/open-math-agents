import OMAReductions.R_mo_314229_R1

-- Credit: @sunidhiashtekar
namespace OMA.R_mo_314229_R1_H2_R1

open OMA.S_mo_314229

/-- Weighted paths characterize one-dimensional placement with precedence
constraints. Each vertex can have its own upper endpoint bound. -/
def H1 : Prop := ∀ (V : Type) (E : V → V → Prop) (w cap : V → ℕ),
  (∃ p : V → ℕ, (∀ i, p i + w i ≤ cap i) ∧
    ∀ i j, E i j → p i + w i ≤ p j) ↔
  ∀ i j b, Relation.ReflTransGen
    (fun u v : V × ℕ => E u.1 v.1 ∧ v.2 = u.2 + w u.1)
    (i,0) (j,b) → b + w j ≤ cap j

/-- Assign each pair on one board a horizontal or vertical precedence.
Only path lengths have to be checked. No tile coordinates are required. -/
def H2 : Prop := ∃ (N g : ℕ) (f : ℕ → Fin (g+2)) (t : Fin (g+2) → ℕ) (r : ℕ → Bool),
  let side := fun i => 2*(t i+1)
  let V := {k : ℕ // k ∈ Finset.Icc 1 N}
  ∃ E F : V → V → Prop,
    (∀ i, (∑ k ∈ (Finset.Icc 1 N).filter (fun k => f k = i), k*(k+1)) = side i * side i) ∧
    (∀ i j : V, i ≠ j → f i = f j → E i j ∨ E j i ∨ F i j ∨ F j i) ∧
    (∀ i j b, Relation.ReflTransGen
      (fun u v : V × ℕ => E u.1 v.1 ∧ v.2 = u.2 + wd u.1 (r u.1))
      (i,0) (j,b) → b + wd j (r j) ≤ side (f j)) ∧
    (∀ i j b, Relation.ReflTransGen
      (fun u v : V × ℕ => F u.1 v.1 ∧ v.2 = u.2 + ht u.1 (r u.1))
      (i,0) (j,b) → b + ht j (r j) ≤ side (f j))

theorem main : H1 → H2 → OMA.R_mo_314229_R1.H2 := by
  classical
  intro place cert
  obtain ⟨N,g,f,t,r,E,F,area,sep,horiz,vert⟩ := cert
  let V := {k : ℕ // k ∈ Finset.Icc 1 N}
  let cap (i : V) := 2*(t (f i)+1)
  obtain ⟨p,pBound,pEdge⟩ := (place V E (fun i => wd i (r i)) cap).2 horiz
  obtain ⟨q,qBound,qEdge⟩ := (place V F (fun i => ht i (r i)) cap).2 vert
  let x (k : ℕ) := if h : k ∈ Finset.Icc 1 N then p ⟨k,h⟩ else 0
  let y (k : ℕ) := if h : k ∈ Finset.Icc 1 N then q ⟨k,h⟩ else 0
  refine ⟨N,g,f,t,x,y,r,area,?_,?_⟩
  · intro k hk
    simpa only [x,y,dif_pos hk,cap] using And.intro (pBound ⟨k,hk⟩) (qBound ⟨k,hk⟩)
  · intro k hk l hl ne same
    have different : (⟨k,hk⟩ : V) ≠ ⟨l,hl⟩ := fun e => ne (congrArg Subtype.val e)
    simp only [x,y,dif_pos hk,dif_pos hl]
    rcases sep ⟨k,hk⟩ ⟨l,hl⟩ different same with h | h | h | h
    · exact Or.inl (pEdge _ _ h)
    · exact Or.inr (Or.inl (pEdge _ _ h))
    · exact Or.inr (Or.inr (Or.inl (qEdge _ _ h)))
    · exact Or.inr (Or.inr (Or.inr (qEdge _ _ h)))

/-- The search criterion loses no packings. Actual coordinates orient a
separating edge for every tile pair and bound every weighted walk. -/
theorem certificate_of_packing (place : H1) (packed : OMA.R_mo_314229_R1.H2) : H2 := by
  classical
  obtain ⟨N,g,f,t,x,y,r,area,within,sep⟩ := packed
  let V := {k : ℕ // k ∈ Finset.Icc 1 N}
  let cap (i : V) := 2*(t (f i)+1)
  let E (i j : V) := x i + wd i (r i) ≤ x j
  let F (i j : V) := y i + ht i (r i) ≤ y j
  refine ⟨N,g,f,t,r,E,F,area,?_,?_,?_⟩
  · intro i j ne same
    exact sep i i.property j j.property (fun h => ne (Subtype.ext h)) same
  · apply (place V E (fun i => wd i (r i)) cap).1
    exact ⟨fun i => x i,fun i => (within i i.property).1,fun _ _ h => h⟩
  · apply (place V F (fun i => ht i (r i)) cap).1
    exact ⟨fun i => y i,fun i => (within i i.property).2,fun _ _ h => h⟩

end OMA.R_mo_314229_R1_H2_R1
