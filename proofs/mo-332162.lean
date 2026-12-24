import OMAStatements.S_mo_332162

/-!
Source: https://mathoverflow.net/questions/332162
Credit: @Kay0k1

Two-chart upper triangular extension case. For additive off-diagonal transition f, holomorphic adjustment by unipotent gauges from two allowed spaces exists exactly when f belongs to their sum with the holomorphic transitions. This is a restricted gauge criterion, not a Hodge sufficiency theorem.
-/

open OMA.S_mo_332162

theorem OMA.solution : type_of% @OMA.S_mo_332162.main := by
  intro E _ A B H f
  rw [AddSubgroup.mem_sup]
  constructor
  · rintro ⟨a,ha,b,hb,h⟩
    exact ⟨-a+b, AddSubgroup.mem_sup.mpr ⟨-a,A.neg_mem ha,b,hb,rfl⟩, f+a-b,h,by abel⟩
  · rintro ⟨x,hx,y,hy,rfl⟩
    obtain ⟨a,ha,b,hb,rfl⟩ := AddSubgroup.mem_sup.mp hx
    exact ⟨-a,A.neg_mem ha,b,hb,by convert hy using 1; abel⟩
