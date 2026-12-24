import OMAStatements.S_mo_338121

-- Source: Manfred Weis, MathOverflow 338121. Credit: @QYshen-0521.

namespace OMA.S_mo_338121

private theorem binary {n m} (G : Graph n m) (weight : Fin m → ℚ) (x : Fin m → ℕ) :
    BinaryModel G x ↔ ∃ s : Finset (Fin m), Cover G s ∧
      (∀ e, x e = if e ∈ s then 1 else 0) ∧
      ∑ e, (x e : ℚ) * weight e = ∑ e ∈ s, weight e := by
  classical
  constructor
  · rintro ⟨bounds,deg⟩
    let s := Finset.univ.filter fun e => x e = 1
    have hx (e) : x e = if e ∈ s then 1 else 0 := by
      by_cases h : x e = 1
      · simp [s,h]
      · have := bounds e
        have hz : x e = 0 := by omega
        simp [s,hz]
    refine ⟨s,?_,hx,?_⟩
    · intro v
      have eq := deg v
      simpa only [s,Finset.sum_filter] using
        (show (∑ e, if x e = 1 then endpoints G v e else 0) = 2 from
          (Finset.sum_congr rfl fun e _ => by
            by_cases he : x e = 1
            · simp [he]
            · have := bounds e
              have hz : x e = 0 := by omega
              simp [hz]).trans eq)
    · rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro e _
      by_cases he : x e = 1
      · simp [he]
      · have := bounds e
        have hz : x e = 0 := by omega
        simp [hz]
  · rintro ⟨s,cover,hx,_⟩
    refine ⟨fun e => by rw [hx e]; split <;> omega, fun v => ?_⟩
    calc
      _ = ∑ e, if e ∈ s then endpoints G v e else 0 := by
        apply Finset.sum_congr rfl
        intro e _
        rw [hx e]
        split <;> simp_all
      _ = 2 := by rw [← Finset.sum_filter]; simpa using cover v

private theorem crossing {n m} (G : Graph n m) (s : Finset (Fin m)) (cover : Cover G s)
    (w : Finset (Fin n)) : Even (s ∩ cut G w).card := by
  classical
  let inside := s.filter fun e => G.left e ∈ w ∧ G.right e ∈ w
  have degree : (∑ v ∈ w, ∑ e ∈ s, endpoints G v e) = 2*w.card := by
    calc
      _ = ∑ _v ∈ w, 2 := Finset.sum_congr rfl (fun v _ => cover v)
      _ = _ := by simp [Nat.mul_comm]
  have count : (∑ v ∈ w, ∑ e ∈ s, endpoints G v e) =
      2*inside.card + (s ∩ cut G w).card := by
    rw [Finset.sum_comm, Finset.card_eq_sum_ones inside, Finset.card_eq_sum_ones (s ∩ cut G w)]
    have eqcut : s ∩ cut G w = s.filter (fun e =>
        (G.left e ∈ w ∧ G.right e ∉ w) ∨ (G.left e ∉ w ∧ G.right e ∈ w)) := by
      ext e; simp [cut]
    rw [eqcut, show inside = s.filter (fun e => G.left e ∈ w ∧ G.right e ∈ w) from rfl,
      Finset.sum_filter, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    by_cases hl : G.left e ∈ w <;> by_cases hr : G.right e ∈ w <;>
      simp [endpoints, Finset.sum_add_distrib, hl, hr]
  exact ⟨w.card-inside.card, by omega⟩

private theorem odd_cut {n m} (G : Graph n m) (s : Finset (Fin m)) (cover : Cover G s)
    (w : Finset (Fin n)) (f : Finset (Fin m)) (sub : f ⊆ cut G w) (odd : Odd f.card) :
    ((s ∩ cut G w) \ f ∪ (f \ s)).Nonempty := by
  classical
  by_contra h
  have eq : s ∩ cut G w = f := by
    ext e
    constructor
    · intro he
      by_contra no
      exact h ⟨e, Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨he,no⟩))⟩
    · intro he
      apply Finset.mem_inter.mpr
      refine ⟨?_,sub he⟩
      by_contra no
      exact h ⟨e, Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨he,no⟩))⟩
  have ev := crossing G s cover w
  rw [eq] at ev
  obtain ⟨a,ha⟩ := ev
  obtain ⟨b,hb⟩ := odd
  omega

private theorem prismLP : IsLeast {c : ℚ | ∃ x : Fin 9 → ℚ, prismRows x ∧
    (∀ e, 0 ≤ x e ∧ x e ≤ 1) ∧ prismCost x = c} 3 := by
  constructor
  · refine ⟨fun e => if e.val < 6 then 1/2 else 1,?_,?_,?_⟩
    · norm_num [prismRows, Fin.val_ofNat]
    · intro e; by_cases h : e.val < 6 <;> norm_num [h]
    · norm_num [prismCost, Fin.val_ofNat]
  · rintro c ⟨x,⟨h0,h1,h2,h3,h4,h5⟩,bounds,rfl⟩
    unfold prismCost
    linarith [(bounds 6).2,(bounds 7).2,(bounds 8).2]

private theorem prismIP : IsLeast {c : ℚ | ∃ x : Fin 9 → ℚ, prismRows x ∧
    (∀ e, x e = 0 ∨ x e = 1) ∧ prismCost x = c} 4 := by
  constructor
  · refine ⟨fun e => if e.val=0 ∨ e.val=3 ∨ e.val=8 then 0 else 1,?_,?_,?_⟩
    · norm_num [prismRows, Fin.val_ofNat]
    · intro e
      by_cases h : e.val=0 ∨ e.val=3 ∨ e.val=8
      · exact Or.inl (if_pos h)
      · exact Or.inr (if_neg h)
    · norm_num [prismCost, Fin.val_ofNat]
  · rintro c ⟨x,⟨h0,h1,h2,h3,h4,h5⟩,binaryX,rfl⟩
    unfold prismCost
    rcases binaryX 6 with ha|ha <;> rcases binaryX 7 with hb|hb <;>
      rcases binaryX 8 with hc|hc <;> rcases binaryX 0 with hd|hd <;> linarith

end OMA.S_mo_338121

open OMA.S_mo_338121 in
theorem OMA.solution : type_of% @OMA.S_mo_338121.main := by
  exact ⟨fun _ _ => binary,fun _ _ G s h w => ⟨crossing G s h w, odd_cut G s h w⟩,prismLP,prismIP⟩
