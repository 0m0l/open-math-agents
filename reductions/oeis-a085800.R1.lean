import OMAStatements.S_oeis_a085800

-- Credit: @nixhound
-- The Frobenius coefficient vanishes unless the even cycle parts are empty or a single 2.
namespace OMA.R_oeis_a085800_R1
open OMA.S_oeis_a085800 Finset MvPolynomial

lemma staircase_vanishing {N K : ℕ} (hK : 0 < K) (hKN : K ≤ N)
    (row col : Nat.Partition N)
    (hrow : ∀ i : Fin N, rowLength row i.val = extendedStaircase K i.val)
    (forbidden : (∃ r ∈ col.parts, 4 ≤ r ∧ Even r) ∨ ∃ t, col.parts = 2 ::ₘ 2 ::ₘ t) :
    characterValue row col = 0 := by
  classical
  have collision {n : ℕ} (p : MvPolynomial (Fin n) ℤ) (e : Fin n →₀ ℕ) (i j : Fin n)
      (anti : rename (Equiv.swap i j) p = -p) (eq : e i = e j) :
      p.coeff e = 0 := by
    have he : e.mapDomain (Equiv.swap i j) = e := by
      ext x
      rw [Finsupp.mapDomain_equiv_apply]
      by_cases hi : x = i
      · subst x; simpa using eq.symm
      by_cases hj : x = j
      · subst x; simpa using eq
      simp [Equiv.swap_apply_of_ne_of_ne hi hj]
    have h := coeff_rename_mapDomain (Equiv.swap i j) (Equiv.swap i j).injective p e
    rw [anti, he, coeff_neg] at h
    omega

  let vand (n : ℕ) : MvPolynomial (Fin n) ℤ :=
    ∏ ij ∈ (univ : Finset (Fin n × Fin n)).filter (fun ij => ij.1 < ij.2),
      (X ij.1 - X ij.2)

  have vand_det (n : ℕ) : vand n = (Matrix.vandermonde (fun i : Fin n =>
      -(X i : MvPolynomial (Fin n) ℤ))).det := by
    dsimp only [vand]
    rw [Matrix.det_vandermonde, Finset.prod_filter, ← Finset.univ_product_univ, Finset.prod_product]
    apply Finset.prod_congr rfl
    intro i _
    rw [← Finset.prod_filter]
    congr 1
    · ext j; simp
    · funext j; ring

  have swapVand (n : ℕ) (i j : Fin n) (hij : i ≠ j) :
      rename (Equiv.swap i j) (vand n) = -vand n := by
    let V := Matrix.vandermonde (fun i : Fin n => -(X i : MvPolynomial (Fin n) ℤ))
    rw [vand_det, AlgHom.map_det]
    have h : V.map (rename (Equiv.swap i j)) = V.submatrix (Equiv.swap i j) id := by
      ext a b
      simp [V, Matrix.vandermonde_apply]
    change (V.map (rename (Equiv.swap i j))).det = -V.det
    rw [h, Matrix.det_permute, Equiv.Perm.sign_swap hij]
    simp

  let psum (n r : ℕ) : MvPolynomial (Fin n) ℤ := ∑ i, X i ^ r

  have psum_invariant (n r : ℕ) (σ : Equiv.Perm (Fin n)) :
      rename σ (psum n r) = psum n r := by
    simp only [psum, map_sum, map_pow, rename_X]
    exact Equiv.sum_comp σ (fun i : Fin n => (X i : MvPolynomial (Fin n) ℤ)^r)

  have collisionKills {n r : ℕ} (p : MvPolynomial (Fin n) ℤ) (e : Fin n →₀ ℕ)
      (anti : ∀ i j : Fin n, i ≠ j → rename (Equiv.swap i j) p = -p)
      (blocked : ∀ i, r ≤ e i → ∃ j ≠ i, e j = e i - r) :
      (p * psum n r).coeff e = 0 := by
    classical
    dsimp only [psum]
    rw [ Finset.mul_sum, coeff_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [X_pow_eq_monomial, coeff_mul_monomial']
    simp only [Finsupp.single_le_iff]
    split_ifs with h
    · obtain ⟨j,hji,hj⟩ := blocked i h
      rw [mul_one]
      apply collision _ _ i j (anti _ _ hji.symm)
      simp [Finsupp.tsub_apply,Finsupp.single_eq_of_ne hji,hj]
    · rfl

  -- The padded Frobenius exponent, with A extra boxes on the first row.
  let valueWith (n k A i : ℕ) := (if i=0 then k+A else k-i)+(n-1-i)

  -- Lowering one exponent by an even cycle length either leaves the natural range
  -- or lands on another occupied exponent, except for the top domino.
  have blockedGeneral (n k r A : ℕ) (hk : 0<k) (hkn : k≤n) (hr : 0<r) (hA : A=0 ∨ A=2) (he : Even r)
      (i : Fin n) (hstep : A < r ∨ i.val ≠ 0) (hle : r ≤ valueWith n k A i.val) :
      ∃ j : Fin n, j ≠ i ∧ valueWith n k A j.val = valueWith n k A i.val - r := by
    obtain ⟨t,ht⟩ := he
    let v := valueWith n k A i.val - r
    have iv := i.isLt
    have hv : v+r = valueWith n k A i.val := by dsimp [v]; omega
    by_cases small : v < n-k
    · let j : Fin n := ⟨n-1-v,by omega⟩
      have hj : valueWith n k A j.val = v := by
        simp only [valueWith,j]
        split <;> omega
      exact ⟨j,fun h => by rw [h] at hj; omega,hj⟩
    · have key : ∃ l : ℕ, 0<l ∧ l<k ∧ valueWith n k A l = v := by
        refine ⟨(n+k-1-v)/2, ?_⟩
        simp only [valueWith] at hv hle ⊢
        split at hv <;> split <;> omega
      obtain ⟨l,hl,hlk,eqn⟩ := key
      refine ⟨⟨l,by omega⟩, ?_,eqn⟩
      intro h
      have hh := congrArg Fin.val h
      change l = i.val at hh
      rw [hh] at eqn
      omega

  have allPowersInvariant (n : ℕ) (s : Multiset ℕ) (σ : Equiv.Perm (Fin n)) :
      rename σ (s.map (psum n)).prod = (s.map (psum n)).prod := by
    induction s using Multiset.induction with
    | empty => simp
    | cons a s ih => simp [psum_invariant,ih]

  have characterZero (n k r : ℕ) (hk : 0<k) (hkn : k≤n) (hr : 4≤r) (he : Even r)
      (shape cycle : Nat.Partition n)
      (hs : ∀ i : Fin n, rowLength shape i.val = extendedStaircase k i.val)
      (hc : r ∈ cycle.parts) : characterValue shape cycle = 0 := by
    classical
    let e : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i : Fin n =>
      rowLength shape i.val + (n-1-i.val))
    change (vand n * (cycle.parts.map (psum n)).prod).coeff e = 0
    obtain ⟨parts,hparts⟩ := Multiset.exists_cons_of_mem hc
    rw [hparts,Multiset.map_cons,Multiset.prod_cons,mul_comm (psum n r),← mul_assoc]
    apply collisionKills
    · intro i j hij
      rw [map_mul,swapVand n i j hij,allPowersInvariant,neg_mul]
    · have eqn (i : Fin n) : e i = valueWith n k 2 i.val := by simp [e,hs,extendedStaircase,valueWith]
      simpa only [eqn] using fun i => blockedGeneral n k r 2 hk hkn (by omega) (Or.inr rfl) he i (Or.inl (by omega))

  -- The unique surviving term for a 2-cycle removes the two top boxes.
  have stripTwo (n k : ℕ) [NeZero n] (hk : 0<k) (hkn : k≤n)
      (e : Fin n →₀ ℕ) (hval : ∀ i, e i = valueWith n k 2 i.val)
      (p : MvPolynomial (Fin n) ℤ) (anti : ∀ i j : Fin n, i≠j → rename (Equiv.swap i j) p = -p) :
      (p * psum n 2).coeff e = p.coeff (e - Finsupp.single 0 2) := by
    classical
    dsimp only [psum]
    rw [Finset.mul_sum,coeff_sum,Finset.sum_eq_single (0 : Fin n)]
    · rw [X_pow_eq_monomial,coeff_mul_monomial']
      have hv : 2 ≤ e 0 := by simp [hval,valueWith]; omega
      simp [Finsupp.single_le_iff,hv]
    · intro i _ h
      rw [X_pow_eq_monomial,coeff_mul_monomial']
      simp only [Finsupp.single_le_iff,mul_one]
      split_ifs with hc
      · have hne : i.val ≠ 0 := fun h0 => h (Fin.ext (by simpa using h0))
        obtain ⟨j,hji,hj⟩ := blockedGeneral n k 2 2 hk hkn (by decide)
          (Or.inr rfl) (by decide) i (Or.inr hne) ((hval i) ▸ hc)
        apply collision _ _ i j (anti _ _ hji.symm)
        simp [Finsupp.tsub_apply,Finsupp.single_eq_of_ne hji,hval,hj]
      · rfl
    · simp

  have twiceTwo (n k : ℕ) [NeZero n] (hk : 0<k) (hkn : k≤n)
      (e : Fin n →₀ ℕ) (hval : ∀ i, e i = valueWith n k 2 i.val)
      (p : MvPolynomial (Fin n) ℤ) (anti : ∀ i j : Fin n, i≠j → rename (Equiv.swap i j) p = -p) :
      (p * psum n 2 * psum n 2).coeff e = 0 := by
    classical
    rw [stripTwo n k hk hkn e hval _ (by intro i j h; rw [map_mul,anti i j h,psum_invariant,neg_mul])]
    apply collisionKills _ _ anti
    have hb (i : Fin n) : (e - Finsupp.single (0:Fin n) 2 : Fin n →₀ ℕ) i = valueWith n k 0 i.val := by
      by_cases h : i=0
      · subst i; simp [hval,valueWith,Finsupp.tsub_apply]; omega
      · have hn : i.val ≠ 0 := fun hh => h (Fin.ext (by simpa using hh))
        simp [Finsupp.tsub_apply,Finsupp.single_eq_of_ne h,hval,valueWith,hn]
    simp only [hb]
    exact fun i => blockedGeneral n k 2 0 hk hkn (by decide) (Or.inl rfl) (by decide) i (Or.inl (by decide))

  have characterTwoTwice (n k : ℕ) [NeZero n] (hk : 0<k) (hkn : k≤n)
      (shape cycle : Nat.Partition n)
      (hs : ∀ i : Fin n, rowLength shape i.val = extendedStaircase k i.val)
      (parts : Multiset ℕ) (hc : cycle.parts = 2 ::ₘ 2 ::ₘ parts) :
      characterValue shape cycle = 0 := by
    classical
    let e : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i : Fin n =>
      rowLength shape i.val + (n-1-i.val))
    change (vand n * (cycle.parts.map (psum n)).prod).coeff e = 0
    rw [hc]
    simp only [Multiset.map_cons, Multiset.prod_cons]
    rw [show vand n * (psum n 2 * (psum n 2 * (parts.map (psum n)).prod)) =
      (vand n * (parts.map (psum n)).prod) * psum n 2 * psum n 2 by ring]
    apply twiceTwo n k hk hkn e
    · intro i; simp [e,hs,extendedStaircase,valueWith]
    · intro i j hij
      rw [map_mul,swapVand n i j hij,allPowersInvariant,neg_mul]
  rcases forbidden with ⟨r, hr, h4, he⟩ | ⟨t, ht⟩
  · exact characterZero N K r hK hKN h4 he row col hrow hr
  · let : NeZero N := ⟨by omega⟩
    exact characterTwoTwice N K hK hKN row col hrow t ht

/-- Construct the proposed shape and identify the zero set of its transpose.
The character of a conjugate partition is the sign twist. -/
def H1 : Prop :=
  ∀ k : ℕ, 6 ≤ k →
    let n := k * (k+1) / 2 + 2
    ∃ c : Nat.Partition n,
      (∀ i : Fin n, rowLength c i.val = extendedStaircase k i.val) ∧
      ∀ s : Nat.Partition n,
        ((∀ i : Fin n, rowLength s i.val = extendedStaircase k i.val) ∨
         (∀ i : Fin n, rowLength s i.val =
           ((range k).filter (fun j => i.val < extendedStaircase k j)).card)) →
        ∀ t, characterValue s t = 0 ↔ characterValue c t = 0

/-- Detect every other shape on an involution with at least two transpositions.
A possible route is to remove a maximal set of dominoes to the 2-core. -/
def H2 : Prop :=
  ∀ k : ℕ, 6 ≤ k →
    let n := k * (k+1) / 2 + 2
    ∀ s : Nat.Partition n,
      ¬ ((∀ i : Fin n, rowLength s i.val = extendedStaircase k i.val) ∨
         (∀ i : Fin n, rowLength s i.val =
           ((range k).filter (fun j => i.val < extendedStaircase k j)).card)) →
      ∃ t : Nat.Partition n, 2 ≤ t.parts.count 2 ∧
        (∀ r ∈ t.parts, r = 1 ∨ r = 2) ∧ characterValue s t ≠ 0

/-- Only rows that lose support on the odd classes and single-transposition classes
need this quantitative estimate. Count their additional nonzeros off these classes. -/
def H3 : Prop :=
  ∀ k : ℕ, 6 ≤ k →
    let n := k * (k+1) / 2 + 2
    let A := (univ : Finset (Nat.Partition n)).filter (fun t =>
      (t.parts.filter (fun r => 4 ≤ r ∧ Even r)).card = 0 ∧ t.parts.count 2 ≤ 1)
    let inside := fun s : Nat.Partition n => (A.filter (fun t => characterValue s t ≠ 0)).card
    ∀ c s : Nat.Partition n,
      (∀ i : Fin n, rowLength c i.val = extendedStaircase k i.val) →
      inside s < inside c →
      inside c - inside s < ((univ \ A).filter (fun t => characterValue s t ≠ 0)).card

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a085800.main := by
  classical
  intro hcand hinvol hdef k hk
  let n := k*(k+1)/2+2
  let A := (univ : Finset (Nat.Partition n)).filter (fun t =>
    (t.parts.filter (fun r => 4 ≤ r ∧ Even r)).card = 0 ∧ t.parts.count 2 ≤ 1)
  let Inside (s : Nat.Partition n) := (A.filter (fun t => characterValue s t ≠ 0)).card
  let Outside (s : Nat.Partition n) := ((univ \ A).filter (fun t => characterValue s t ≠ 0)).card
  let Candidate (s : Nat.Partition n) :=
    (∀ i : Fin n, rowLength s i.val = extendedStaircase k i.val) ∨
    (∀ i : Fin n, rowLength s i.val =
      ((range k).filter (fun j => i.val < extendedStaircase k j)).card)
  obtain ⟨c, hrow, hconj⟩ := hcand k hk
  have hn : k ≤ n := by
    have := Nat.mul_le_mul_left k (show 2 ≤ k+1 by omega)
    dsimp [n]; omega
  have incl (t : Nat.Partition n) (ht : t ∉ A) : characterValue c t = 0 := by
    apply staircase_vanishing (by omega : 0 < k) hn c t hrow
    by_cases large : ∃ r ∈ t.parts, 4 ≤ r ∧ Even r
    · exact Or.inl large
    right
    have empty : t.parts.filter (fun r => 4 ≤ r ∧ Even r) = 0 := by
      apply Multiset.eq_zero_of_forall_notMem
      simpa only [Multiset.mem_filter,not_exists,not_and] using large
    have two : 2 ≤ t.parts.count 2 := by
      by_contra! h
      apply ht
      exact Finset.mem_filter.mpr ⟨mem_univ _,by rw [empty]; exact ⟨by decide,by omega⟩⟩
    have hsub : (2 ::ₘ 2 ::ₘ (0 : Multiset ℕ)) ≤ t.parts := by
      rw [Multiset.le_iff_count]
      intro x
      by_cases h : x=2 <;> simp [h] <;> omega
    obtain ⟨s,hs⟩ := exists_add_of_le hsub
    exact ⟨s,by simpa using hs⟩
  have emptyOutside : Outside c = 0 := by
    simp only [Outside,Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem,
      Finset.mem_filter,Finset.mem_sdiff,Finset.mem_univ,true_and]
    exact fun t h => h.2 (incl t h.1)
  have total (s : Nat.Partition n) :
      zeroCount s + Inside s + Outside s = Fintype.card (Nat.Partition n) := by
    have split := Finset.card_filter_add_card_filter_not
      (s := (univ : Finset (Nat.Partition n))) (p := fun t => characterValue s t = 0)
    have cut := Finset.card_filter_add_card_filter_not
      (s := (univ : Finset (Nat.Partition n)).filter (fun t => characterValue s t ≠ 0))
      (p := fun t => t ∈ A)
    have left : ((univ.filter (fun t => characterValue s t ≠ 0)).filter (· ∈ A)) =
        A.filter (fun t => characterValue s t ≠ 0) := by ext t; simp [and_comm]
    have right : ((univ.filter (fun t => characterValue s t ≠ 0)).filter (· ∉ A)) =
        (univ \ A).filter (fun t => characterValue s t ≠ 0) := by ext t; simp [and_comm]
    rw [left,right] at cut
    change zeroCount s + _ = _ at split
    change Inside s + Outside s = _ at cut
    rw [Nat.add_assoc,cut]
    simpa using split
  have same (s : Nat.Partition n) (hs : Candidate s) : zeroCount s = zeroCount c := by
    unfold zeroCount
    congr 1
    ext t
    simp only [mem_filter,mem_univ,true_and]
    exact hconj s hs t
  have less (s : Nat.Partition n) (hs : ¬ Candidate s) : zeroCount s < zeroCount c := by
    obtain ⟨t,ht,_,hnz⟩ := hinvol k hk s hs
    have htA : t ∉ A := by intro h; have h' := (Finset.mem_filter.mp h).2.2; omega
    have pos : 0 < Outside s := Finset.card_pos.mpr ⟨t, by simpa [htA] using hnz⟩
    have ts := total s
    have tc := total c
    by_cases hlt : Inside s < Inside c
    · have h : Inside c - Inside s < Outside s := hdef k hk c s hrow hlt
      omega
    · omega
  change ∀ s : Nat.Partition n, (∀ t, zeroCount t ≤ zeroCount s) ↔ Candidate s
  intro s
  constructor
  · intro hm
    by_contra h
    exact (less s h).not_ge (hm c)
  · intro hs t
    rw [same s hs]
    by_cases ht : Candidate t
    · exact (same t ht).le
    · exact (less t ht).le

end OMA.R_oeis_a085800_R1
