import OMAStatements.S_mo_370876

open OMA.S_mo_370876

theorem OMA.solution : type_of% @OMA.S_mo_370876.main := by
  intro p hp k _ _
  have pos := hp.out.pos
  constructor
  · intro c d h
    have hm : (fun x => x + ((1 : k), c)) ∈ translations p c :=
      ⟨(1,c), by simp [graph], fun _ => rfl⟩
    rw [h] at hm
    obtain ⟨v,hv,hf⟩ := hm
    have he : ((1 : k), c) = v := by simpa using hf 0
    subst v
    simpa [graph] using hv
  intro c
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨{ carrier := graph p c
              zero_mem' := by simp [graph, zero_pow pos.ne']
              add_mem' := ?_
              neg_mem' := ?_ }, rfl⟩
    · intro x y hx hy
      change x.2 + y.2 = c * (x.1 + y.1) ^ p
      rw [add_pow_char, mul_add, show x.2 = c * x.1 ^ p from hx,
        show y.2 = c * y.1 ^ p from hy]
    · intro x hx
      change -x.2 = c * (-x.1) ^ p
      have e := add_pow_char x.1 (-x.1) p
      rw [add_neg_cancel, zero_pow pos.ne'] at e
      rw [show x.2 = c * x.1 ^ p from hx, ← mul_neg, neg_eq_of_add_eq_zero_right e.symm]
  · constructor
    · intro x y h
      apply Subtype.ext
      refine Prod.ext h ?_
      exact x.property.trans ((congrArg (fun a => c * a ^ p) h).trans y.property.symm)
    · intro a
      exact ⟨⟨(a,c * a ^ p),rfl⟩,rfl⟩
  · intro R _ ι t ht hi a b
    obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le hp.out.two_le
    have hz : t ^ p = 0 := by rw [hn, pow_add, ht, zero_mul]
    rw [mul_pow, hz, zero_mul, mul_zero]
    exact ⟨fun h => hi (by simpa using h), fun h => by simp [h]⟩
