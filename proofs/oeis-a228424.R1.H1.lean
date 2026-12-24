import OMAReductions.R_oeis_a228424_R1

open Finset

private theorem indexOf {u v m : ℤ} (e : m = u^2+8*v^2) (odd : u%2 = 1) :
    ∃ x : ℕ, (u = 2*(x : ℤ)+1 ∨ -u = 2*(x : ℤ)+1) ∧ m = (2*(x : ℤ)+1)^2+8*v^2 := by
  refine ⟨u.natAbs/2, ?_⟩
  have sign : u = 2*((u.natAbs/2 : ℕ) : ℤ)+1 ∨ -u = 2*((u.natAbs/2 : ℕ) : ℤ)+1 := by omega
  refine ⟨sign,?_⟩
  rcases sign with h|h
  · rw [e, ← h]
  · rw [e, ← h, neg_sq]

private theorem family (u v : ℤ) (k : ℕ) :
    let m : ℤ := 9^k * ((12*u+1)^2 + 8*(3*v)^2)
    (∃ a b : ℤ, m = a^2+8*b^2 ∧ a%2=1 ∧ (a+b)%3 ≠ 0) ∧
    ∃ s : Finset ℕ, k+1 ≤ s.card ∧
      ∀ x ∈ s, ∃ y : ℤ, m = (2*(x : ℤ)+1)^2+8*y^2 := by
  induction k with
  | zero =>
    dsimp only
    rw [pow_zero, one_mul]
    obtain ⟨x,_,e⟩ := indexOf (u := 12*u+1) (v := 3*v) rfl (by omega)
    refine ⟨⟨12*u+1,3*v,rfl,by omega,by omega⟩,{x},by simp,?_⟩
    intro z hz
    rw [mem_singleton] at hz
    exact ⟨3*v,hz.symm ▸ e⟩
  | succ k ih =>
    dsimp only at ih ⊢
    obtain ⟨⟨a,b,e,ha,hb⟩,s,hcard,hs⟩ := ih
    rw [pow_succ', mul_assoc]
    have eq : 9*(9^k*((12*u+1)^2+8*(3*v)^2)) = (a-8*b)^2+8*(a+b)^2 := by
      rw [e]
      ring
    obtain ⟨t,ht,et⟩ := indexOf eq (by omega)
    let f : ℕ → ℕ := fun x => 3*x+1
    have nf : t ∉ s.image f := by
      intro h
      obtain ⟨x,_,rfl⟩ := mem_image.mp h
      dsimp only [f] at ht
      omega
    refine ⟨⟨a-8*b,a+b,eq,by omega,by omega⟩,insert t (s.image f),?_,?_⟩
    · have inj : Function.Injective f := by intro x y he; unfold f at he; omega
      rw [card_insert_of_notMem nf, card_image_of_injective _ inj]
      omega
    intro z hz
    rcases mem_insert.mp hz with rfl|h
    · exact ⟨a+b,et⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    obtain ⟨y,ey⟩ := hs x hx
    refine ⟨3*y,?_⟩
    rw [ey]
    unfold f
    push_cast
    ring

theorem OMA.solution : OMA.R_oeis_a228424_R1.H1 := by
  intro k p u v e
  obtain ⟨s,hc,hs⟩ := (family u v k).2
  refine ⟨s,hc,?_⟩
  intro x hx
  obtain ⟨y,h⟩ := hs x hx
  have sq : (y.natAbs : ℤ)^2 = y^2 := by rw [Int.natCast_natAbs,sq_abs]
  have eq : 2*(p : ℤ) = x*((x : ℤ)+1)+2*(y.natAbs : ℤ)^2 := by
    rw [sq]
    linarith [e.trans h]
  have hn : 2*p = x*(x+1)+2*y.natAbs^2 := by exact_mod_cast eq
  exact ⟨y.natAbs,by omega⟩
