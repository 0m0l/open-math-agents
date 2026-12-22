import OMAStatements.S_mo_162415

open OMA.S_mo_162415

namespace OMA.P_mo_162415

def intMon : OMA.S_mo_162415.CommMonoid where
  M := Int
  one := 1
  mul := fun a b => a * b
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul

def witness : RingSpectrumData where
  OmegaInf := intMon
  Pi0 := intMon
  pi0Map := fun x => x
  pi0Map_one := rfl
  pi0Map_mul := fun _ _ => rfl
  NegPi := fun _ => Bool

end OMA.P_mo_162415

open OMA.P_mo_162415 in
theorem OMA.solution : type_of% @OMA.S_mo_162415.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [R.pi0Map_one]
      exact ⟨R.Pi0.one, R.Pi0.one_mul _⟩
    · intro x y
      obtain ⟨a, ha⟩ := x.2
      obtain ⟨b, hb⟩ := y.2
      refine ⟨R.Pi0.mul a b, ?_⟩
      rw [R.pi0Map_mul]
      have key : ∀ p q : R.Pi0.M,
          R.Pi0.mul (R.Pi0.mul p q) (R.Pi0.mul a b)
            = R.Pi0.mul (R.Pi0.mul p a) (R.Pi0.mul q b) := by
        intro p q
        rw [R.Pi0.mul_assoc, R.Pi0.mul_assoc]
        congr 1
        rw [← R.Pi0.mul_assoc, R.Pi0.mul_comm q a, R.Pi0.mul_assoc]
      rw [key, ha, hb, R.Pi0.one_mul]
    · exact ⟨fun x => ⟨R.pi0Map x.1, x.2⟩, fun _ => rfl⟩
    · exact ⟨fun x => x, fun y => y, fun _ => rfl, fun _ => rfl⟩
  · intro Adj R k hk
    have h : IsTrivialHom (Adj.CAlgHom (Adj.F (Adj.sphere k)) R) := by
      rw [Adj.F_neg_initial k hk]
      exact Adj.S0_initial R
    obtain ⟨⟨f, _⟩, hu⟩ := h
    refine ⟨⟨Adj.adjFwd _ _ f, trivial⟩, ?_⟩
    intro x y
    rw [← Adj.adj_right _ _ x, ← Adj.adj_right _ _ y, hu (Adj.adjBwd _ _ x) (Adj.adjBwd _ _ y)]
  · refine ⟨witness, ⟨true, false, Bool.noConfusion⟩, ?_, ?_⟩
    · refine ⟨⟨(1 : Int), ⟨(1 : Int), (show (1 : Int) * 1 = 1 by decide)⟩⟩, ⟨(-1 : Int), ⟨(-1 : Int), (show (-1 : Int) * -1 = 1 by decide)⟩⟩, ?_⟩
      intro h
      have h1 : (1 : Int) = -1 := congrArg Subtype.val h
      exact absurd h1 (by decide)
    · refine ⟨(0 : Int), ?_⟩
      rintro ⟨y, hy⟩
      have h0 : (1 : Int) = 0 := hy.symm.trans (Int.zero_mul y)
      exact absurd h0 (by decide)
