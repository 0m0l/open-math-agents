import OMAReductions.R_mo_458525_R2
/- Credit: @bigdegenenergy. -/
open OMA.S_mo_458525

private theorem catalan_code (k : ℕ) :
    Nonempty ({p : DyckWord // p.semilength = k} ↪ Fin ((2*k).choose k / (k+1))) := by
  rw [← show catalan k = (2*k).choose k / (k+1) from catalan_eq_centralBinom_div k]
  have h := DyckWord.card_dyckWord_semilength_eq_catalan k
  exact ⟨(Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb h.le)⟩

private def returns (p : DyckWord) : Finset ℕ :=
  (Finset.Icc 1 p.toList.length).filter fun i =>
    (p.toList.take i).count DyckStep.U = (p.toList.take i).count DyckStep.D

private theorem mem_returns (p : DyckWord) (i : ℕ) :
    i ∈ returns p ↔ 1 ≤ i ∧ i ≤ p.toList.length ∧
      (p.toList.take i).count DyckStep.U = (p.toList.take i).count DyckStep.D := by
  simp [returns, and_assoc]

private theorem returns_nest (p : DyckWord) : returnCount p.nest = 1 := by
  change (returns p.nest).card = 1
  have e : returns p.nest = {p.nest.toList.length} := by
    ext i
    rw [mem_returns, Finset.mem_singleton]
    have hp : p.nest.IsNested := DyckWord.IsNested.nest
    constructor
    · rintro ⟨h₁,h₂,h₃⟩
      by_contra hh
      have := hp.2 (show 0 < i by omega) (show i < p.nest.toList.length by omega)
      omega
    · rintro rfl
      refine ⟨?_, le_rfl, ?_⟩
      · simp [DyckWord.nest]
      · simpa using p.nest.count_U_eq_count_D
  rw [e, Finset.card_singleton]

private theorem returns_add (p q : DyckWord) : returnCount (p+q) = returnCount p + returnCount q := by
  let L := p.toList.length
  let e : ℕ ↪ ℕ := ⟨fun i => L+i, fun a b h => Nat.add_left_cancel h⟩
  have he (a : ℕ) : e a = L+a := rfl
  have hl : (p+q).toList.length = L+q.toList.length := List.length_append
  have hb (i : ℕ) (hi : i ≤ L) :
      (p+q).toList.take i = p.toList.take i := List.take_append_of_le_length hi
  have hc (i : ℕ) (hi : L ≤ i) :
      (p+q).toList.take i = p.toList ++ q.toList.take (i-L) := by
    change (p.toList ++ q.toList).take i = _
    rw [List.take_append, List.take_of_length_le hi]
  have hsplit : returns (p+q) = returns p ∪ (returns q).map e := by
    ext i
    rw [mem_returns, Finset.mem_union, mem_returns, Finset.mem_map, hl]
    by_cases hi : i ≤ L
    · rw [hb i hi]
      constructor
      · rintro ⟨h₁,_,h₂⟩
        exact Or.inl ⟨h₁,hi,h₂⟩
      · rintro (⟨h₁,_,h₂⟩|⟨a,ha,hea⟩)
        · exact ⟨h₁, by omega, h₂⟩
        · rw [mem_returns] at ha
          rw [he] at hea
          omega
    · rw [hc i (by omega), List.count_append, List.count_append, p.count_U_eq_count_D]
      constructor
      · rintro ⟨h₁,h₂,h₃⟩
        right
        refine ⟨i-L, (mem_returns q _).2 ⟨by omega, by omega, by omega⟩, ?_⟩
        rw [he]; omega
      · rintro (⟨_,h₁,_⟩|⟨a,ha,hea⟩)
        · exact (hi h₁).elim
        · rw [mem_returns] at ha
          rw [he] at hea
          rw [show i-L=a by omega]
          exact ⟨by omega, by omega, by rw [ha.2.2]⟩
  have hd : Disjoint (returns p) ((returns q).map e) := by
    refine Finset.disjoint_left.2 ?_
    intro i hp hq
    rw [mem_returns] at hp
    obtain ⟨a,ha,hea⟩ := Finset.mem_map.1 hq
    rw [mem_returns] at ha
    rw [he] at hea
    omega
  change (returns (p+q)).card = (returns p).card + (returns q).card
  rw [hsplit, Finset.card_union_of_disjoint hd, Finset.card_map]

private theorem return_rec (p : DyckWord) (hp : p ≠ 0) :
    returnCount p = 1+returnCount p.outsidePart := by
  calc
    returnCount p = returnCount (p.insidePart.nest+p.outsidePart) :=
      congrArg returnCount (p.nest_insidePart_add_outsidePart hp).symm
    _ = _ := by rw [returns_add, returns_nest]

private theorem return_le (p : DyckWord) : returnCount p ≤ p.semilength := by
  generalize h : p.semilength = n
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases hp : p = 0
    · subst p
      exact le_trans (show returnCount 0 ≤ 0 by decide) (Nat.zero_le _)
    · have hlt := p.semilength_outsidePart_lt hp
      have hq := ih p.outsidePart.semilength (by omega) p.outsidePart rfl
      rw [return_rec p hp]
      omega

private def diff (N : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => N.choose (j+1) - N.choose j

private def ballot (k m : ℕ) : ℕ := diff (2*k+m-1) k

private theorem choose_order (N j : ℕ) (h : 2*j+1 ≤ N) : N.choose j ≤ N.choose (j+1) := by
  apply Nat.le_of_mul_le_mul_right (c := j+1) _ (by omega)
  rw [Nat.choose_succ_right_eq]
  exact Nat.mul_le_mul_left _ (by omega)

private theorem ballot_rec (k m : ℕ) : ballot (k+1) (m+1) = ballot (k+1) m + ballot k (m+2) := by
  let N := 2*k+m+1
  unfold ballot
  rw [show 2*(k+1)+(m+1)-1=N+1 by dsimp [N]; omega,
    show 2*(k+1)+m-1=N by dsimp [N]; omega,
    show 2*k+(m+2)-1=N by dsimp [N]; omega]
  have ho := choose_order N k (by dsimp [N]; omega)
  cases k with
  | zero => simp [diff, Nat.choose_succ_succ']; dsimp [N]
  | succ j =>
    have hj := choose_order N j (by dsimp [N]; omega)
    simp only [diff, Nat.choose_succ_succ']
    omega

private theorem binB (a b : ℕ) :
    (a+b+1).choose a * (b+1) = (a+b).choose a * (a+b+1) := by
  have h := (Nat.choose_mul_succ_eq (a+b) a).symm
  rwa [show a+b+1-a=b+1 by omega] at h

private theorem ballot_mul_formula (k m : ℕ) (hm : 0 < m) :
    ballot k m * (2*(k+m)-m) = m * (2*(k+m)-m).choose (k+m) := by
  let N := 2*k+m-1
  have hN : 2*(k+m)-m=N+1 := by dsimp [N]; omega
  have hk : N+1 = k+(k+m) := by dsimp [N]; omega
  rw [hN, ← Nat.choose_symm_of_eq_add hk]
  have h₁ : ballot k m * (k+m) = m*N.choose k := by
    cases k with
    | zero => simp [ballot, diff]
    | succ j =>
      have h := Nat.choose_succ_right_eq N j
      rw [show N-j=j+1+m by dsimp [N]; omega] at h
      change (N.choose (j+1)-N.choose j)*(j+1+m)=_
      rw [Nat.sub_mul]
      have e : N.choose (j+1)*(j+1+m)=N.choose j*(j+1+m)+m*N.choose (j+1) := by
        linear_combination h
      omega
  have h₂ := binB k (k+m-1)
  rw [show k+(k+m-1)=N by dsimp [N]; omega,
    show k+m-1+1=k+m by omega] at h₂
  refine Nat.eq_of_mul_eq_mul_right (show 0 < k+m by omega) ?_
  calc
    _ = (ballot k m * (k+m))*(N+1) := by ring
    _ = m*(N.choose k*(N+1)) := by rw [h₁]; ring
    _ = _ := by rw [← h₂]; ring

private abbrev W (k m : ℕ) := {p : DyckWord // p.semilength = k+m ∧ returnCount p = m}

private theorem ret_zero (p : DyckWord) : returnCount p = 0 → p = 0 := by
  intro h
  by_contra hn
  have hh := return_rec p hn
  omega

private theorem nz (p : DyckWord) (hp : 0 < p.semilength) : p ≠ 0 := by
  intro h
  simp [h] at hp

private noncomputable def split_code (k m : ℕ) : W (k+1) (m+1) ↪ W (k+1) m ⊕ W k (m+2) := by
  classical
  let f : W (k+1) (m+1) → W (k+1) m ⊕ W k (m+2) := fun p =>
    let P := p.val
    have hs : P.semilength = k+1+(m+1) := p.property.1
    have hp : P ≠ 0 := nz P (by omega)
    have hr := return_rec P hp
    have hl := P.semilength_insidePart_add_semilength_outsidePart_add_one hp
    have ht : returnCount P = m+1 := p.property.2
    if h : P.insidePart = 0 then
      Sum.inl ⟨P.outsidePart, by
        rw [h, DyckWord.semilength_zero] at hl
        omega, by omega⟩
    else
      let Q := P.insidePart
      Sum.inr ⟨Q.insidePart.nest + (Q.outsidePart.nest + P.outsidePart), by
        simp only [DyckWord.semilength_add, DyckWord.semilength_nest]
        have hQ := Q.semilength_insidePart_add_semilength_outsidePart_add_one h
        change Q.semilength + P.outsidePart.semilength + 1 = P.semilength at hl
        omega, by
        simp only [returns_add, returns_nest]
        omega⟩
  refine ⟨f, ?_⟩
  intro p q e
  have hp : p.val ≠ 0 := nz _ (by rw [p.property.1]; omega)
  have hq : q.val ≠ 0 := nz _ (by rw [q.property.1]; omega)
  have ep := p.val.nest_insidePart_add_outsidePart hp
  have eq := q.val.nest_insidePart_add_outsidePart hq
  dsimp [f] at e
  split at e <;> split at e
  · rename_i h₁ h₂
    have e' : p.val.outsidePart = q.val.outsidePart := congrArg Subtype.val (Sum.inl.inj e)
    apply Subtype.ext
    rw [← ep, ← eq, h₁,h₂,e']
  · contradiction
  · contradiction
  · rename_i h₁ h₂
    have e' := congrArg Subtype.val (Sum.inr.inj e)
    have decomp (a b : DyckWord) : (a.nest+b).insidePart = a ∧ (a.nest+b).outsidePart = b := by
      simp [DyckWord.insidePart_add DyckWord.nest_ne_zero,
        DyckWord.outsidePart_add DyckWord.nest_ne_zero, DyckWord.insidePart_nest, DyckWord.outsidePart_nest]
    have h₃ := congrArg DyckWord.insidePart e'
    have h₄ := congrArg DyckWord.outsidePart e'
    simp only [(decomp ..).1, (decomp ..).2] at h₃ h₄
    have h₅ := congrArg DyckWord.insidePart h₄
    have h₆ := congrArg DyckWord.outsidePart h₄
    simp only [(decomp ..).1, (decomp ..).2] at h₅ h₆
    have he : p.val.insidePart = q.val.insidePart := by
      rw [← p.val.insidePart.nest_insidePart_add_outsidePart h₁,
        ← q.val.insidePart.nest_insidePart_add_outsidePart h₂, h₃,h₅]
    exact Subtype.ext (by rw [← ep, ← eq, he,h₆])

private theorem unique_full (m : ℕ) (p q : W 0 m) : p = q := by
  induction m with
  | zero => exact Subtype.ext ((ret_zero _ p.property.2).trans (ret_zero _ q.property.2).symm)
  | succ m ih =>
    have step (a : W 0 (m+1)) : ∃ b : W 0 m, a.val = (0 : DyckWord).nest + b.val := by
      obtain ⟨x,hx,hr⟩ := a
      have h := nz x (by omega)
      have h₁ := return_rec x h
      have h₂ := return_le x.outsidePart
      have h₃ := x.semilength_insidePart_add_semilength_outsidePart_add_one h
      have he := ret_zero x.insidePart (by have := return_le x.insidePart; omega)
      refine ⟨⟨x.outsidePart, by omega, by omega⟩, ?_⟩
      simpa [he] using (x.nest_insidePart_add_outsidePart h).symm
    obtain ⟨a,ha⟩ := step p
    obtain ⟨b,hb⟩ := step q
    exact Subtype.ext (by rw [ha,hb,ih a b])

private theorem ballot_code_aux (k m : ℕ) : Nonempty (W k m ↪ Fin (ballot k m)) := by
  generalize ht : 3*k+m=t
  induction t using Nat.strong_induction_on generalizing k m with
  | h t ih =>
    cases k with
    | zero => exact ⟨⟨fun _ => ⟨0, by change 0 < 1; decide⟩, fun p q _ => unique_full m p q⟩⟩
    | succ k =>
      cases m with
      | zero =>
        haveI : IsEmpty (W (k+1) 0) := ⟨fun p => nz _ (by rw [p.property.1]; omega) (ret_zero _ p.property.2)⟩
        exact ⟨Function.Embedding.ofIsEmpty⟩
      | succ m =>
        obtain ⟨a⟩ := ih (3*(k+1)+m) (by omega) (k+1) m rfl
        obtain ⟨b⟩ := ih (3*k+(m+2)) (by omega) k (m+2) rfl
        rw [ballot_rec]
        exact ⟨(split_code k m).trans ((a.sumMap b).trans finSumFinEquiv.toEmbedding)⟩

private theorem ballot_code (n m : ℕ) (hn : 1 ≤ n) :
    Nonempty ({p : DyckWord // p.semilength = n ∧ returnCount p = m} ↪ Fin (m*(2*n-m).choose n/(2*n-m))) := by
  by_cases h : 0 < m ∧ m ≤ n
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h.2
    rw [hk, Nat.add_comm m k, ← Nat.eq_div_of_mul_eq_left (by omega) (ballot_mul_formula k m h.1)]
    exact ballot_code_aux k m
  · haveI : IsEmpty {p : DyckWord // p.semilength = n ∧ returnCount p = m} := by
      constructor
      rintro ⟨p,hp,hr⟩
      have := return_le p
      exact nz p (by omega) (ret_zero p (by omega))
    exact ⟨Function.Embedding.ofIsEmpty⟩

private def rise (x : ℕ) : ℕ → ℕ
  | 0 => 1
  | d+1 => rise x d * (x+d+1)

private theorem ratio (N K d : ℕ) (h : K ≤ N) :
    (N+d+1).choose (K+1) * ((K+1)*rise (N-K) d) = N.choose K * rise N (d+1) := by
  induction d with
  | zero =>
    simp only [rise, Nat.add_zero, one_mul, mul_one]
    simpa [mul_comm] using (Nat.add_one_mul_choose_eq N K).symm
  | succ d ih =>
    have hh := Nat.choose_mul_succ_eq (N+d+1) (K+1)
    rw [show N+d+1+1-(K+1)=N-K+d+1 by omega] at hh
    rw [show rise (N-K) (d+1) = rise (N-K) d * (N-K+d+1) by rw [rise],
      show rise N (d+1+1) = rise N (d+1) * (N+d+1+1) by rfl,
      ← mul_assoc (N.choose K), ← ih]
    calc
      _ = ((N+d+1+1).choose (K+1)*(N-K+d+1))*((K+1)*rise (N-K) d) := by ring
      _ = _ := by rw [← hh]; ring

private theorem grow (N K d a b : ℕ) (h : K ≤ N)
    (hp : a*((K+1)*rise (N-K) d) ≤ b*rise N (d+1)) :
    a*N.choose K ≤ b*(N+d+1).choose (K+1) := by
  have hr (x j : ℕ) : 0 < rise x j := by
    induction j with
    | zero => exact Nat.one_pos
    | succ j ih => rw [rise]; positivity
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (show 0 < K+1 by omega) (hr (N-K) d))
  rw [mul_assoc b, ratio _ _ _ h]
  calc
    _ = (a*((K+1)*rise (N-K) d))*N.choose K := by ring
    _ ≤ (b*rise N (d+1))*N.choose K := Nat.mul_le_mul_right _ hp
    _ = _ := by ring

private def cat (k : ℕ) := (2*k).choose k / (k+1)
private theorem cat_eq (k : ℕ) : cat k * (k+1) = (2*k).choose k := by
  rw [show cat k = catalan k from (catalan_eq_centralBinom_div k).symm, mul_comm]
  exact succ_mul_catalan_eq_centralBinom k

private theorem cat_growth (k : ℕ) : cat (k+1) ≤ 4*cat k := by
  have e := ratio (2*k) k 1 (by omega)
  rw [show 2*k+1+1=2*(k+1) by omega, show 2*k-k=k by omega, ← cat_eq, ← cat_eq k] at e
  simp only [rise] at e
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (k+2)*((k+1)*(1*(k+0+1))) by positivity)
  rw [← mul_assoc (cat (k+1)), e]
  calc
    _ = cat k * ((k+1)*(1*(2*k+0+1)*(2*k+1+1))) := by ring
    _ ≤ cat k * (4*((k+2)*((k+1)*(1*(k+0+1))))) := Nat.mul_le_mul_left _ (by ring_nf; gcongr <;> norm_num)
    _ = _ := by ring

private theorem ternary_bound (k : ℕ) (hk : 8 ≤ k) :
    12*(k+2)*(2*k+3)*cat k ≤ (3*(k+1)).choose (k+1) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have step := grow (3*(k+1)) (k+1) 2 6 1 (by omega) (by
      rw [show 3*(k+1)-(k+1)=2*(k+1) by omega]
      obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hk
      simp only [rise]; ring_nf; gcongr <;> norm_num)
    rw [one_mul, show 3*(k+1)+2+1=3*(k+2) by omega] at step
    apply le_trans _ step
    apply le_trans _ (Nat.mul_le_mul_left 6 ih)
    calc
      _ ≤ 12*(k+1+2)*(2*(k+1)+3)*(4*cat k) := Nat.mul_le_mul_left _ (cat_growth k)
      _ = (4*(12*(k+1+2)*(2*(k+1)+3)))*cat k := by ring
      _ ≤ (6*(12*(k+2)*(2*k+3)))*cat k := Nat.mul_le_mul_right _ (by nlinarith)
      _ = _ := by ring

private theorem final_bound (n : ℕ) (hn : 12 ≤ n) :
    cat (n-4) ≤ (3*(n-3)).choose (n-3) / (2*(n-3)+1) / (12*(n-2)) := by
  let k := n-4
  have h : n=k+4 := by dsimp [k]; omega
  have hh := ternary_bound k (by dsimp [k]; omega)
  rw [h]
  simp only [show k+4-4=k by omega, show k+4-3=k+1 by omega, show k+4-2=k+2 by omega]
  apply (Nat.le_div_iff_mul_le (by positivity)).2
  apply (Nat.le_div_iff_mul_le (by positivity)).2
  convert hh using 1 <;> ring

private def B (n m : ℕ) := m*(2*n-m).choose n/(2*n-m)
private def F (n r : ℕ) :=
    (∑ b ∈ Finset.Icc 1 (min r (n+1-r)), r.choose b * (n-r).choose (b-1) *
      (∑ i ∈ Finset.range (r-b+1), (r-b).choose i * (n-1+2*b+i).choose (b-1))) / r
private def D (n : ℕ) := cat (n-1)*(2*(n+2)*(n+3))
private def T (n m : ℕ) := (n-1).choose (m-1)*(n+m).choose (m-1)/m

private theorem BC (n m : ℕ) (hm : 1 ≤ m) (h : m ≤ n) : B n m ≤ cat (n-1) := by
  have e (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ n) : B n j * (2*n-j) = j*(2*n-j).choose n := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hj'
    subst n
    rw [Nat.add_comm j k]
    unfold B
    rw [← Nat.eq_div_of_mul_eq_left (by omega) (ballot_mul_formula k j hj)]
    exact ballot_mul_formula k j hj
  induction m, hm using Nat.le_induction with
  | base =>
    have he := e 1 le_rfl h
    have he' := Nat.add_one_mul_choose_eq (2*(n-1)) (n-1)
    rw [show 2*(n-1)+1=2*n-1 by omega, show n-1+1=n by omega, ← cat_eq] at he'
    have ec := cat_eq (n-1)
    rw [show n-1+1=n by omega] at ec
    rw [one_mul] at he
    apply le_of_eq
    refine Nat.eq_of_mul_eq_mul_right (show 0 < (2*n-1)*n by exact Nat.mul_pos (by omega) h) ?_
    rw [← mul_assoc, he]
    rw [show n-1+1=n by omega] at he'
    rw [← he']; ring
  | succ j hj ih =>
    apply le_trans _ (ih (by omega))
    let x := 2*n-(j+1)
    have hx : n ≤ x := by dsimp [x]; omega
    have ex : 2*n-j=x+1 := by dsimp [x]; omega
    have a := e j hj (by omega)
    rw [ex] at a
    have c := Nat.choose_mul_succ_eq x n
    have ee : B n j * (x+1-n) = j*x.choose n := by
      refine Nat.eq_of_mul_eq_mul_right (show 0 < x+1 by omega) ?_
      calc
        _ = B n j * (x+1)*(x+1-n) := by ring
        _ = _ := by rw [a,mul_assoc,← c]; ring
    apply Nat.le_of_mul_le_mul_right _ (show 0 < x*(x+1-n) by exact Nat.mul_pos (by omega) (by omega))
    rw [← mul_assoc, show B n (j+1)*x = _ from e (j+1) (by omega) h]
    calc
      _ = ((j+1)*(x+1-n))*x.choose n := by dsimp [x]; ring
      _ ≤ (j*x)*x.choose n := Nat.mul_le_mul_right _ (by
        have he : x+1-n+j=n := by dsimp [x]; omega
        have ht : x+1-n+(n-1)=x := by omega
        nlinarith [Nat.mul_le_mul_right (n-1) hj, congrArg (fun z => j*z) ht, show x+1-n ≤ n-1 by omega])
      _ = _ := by rw [mul_comm j, mul_assoc x, ← ee]; ring

private def fc (n k : ℕ) := n.descFactorial k / k.factorial
private def sm (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => sm f k + f k
private theorem sm_range (f : ℕ → ℕ) (n : ℕ) : (∑ i ∈ Finset.range n, f i) = sm f n := by
  induction n <;> simp_all [sm, Finset.sum_range_succ]
private theorem sm_cc (a b : ℕ) (f : ℕ → ℕ) : (∑ i ∈ Finset.Icc a b, f i) = sm (fun j => f (a+j)) (b+1-a) := by
  rw [show Finset.Icc a b = Finset.Ico a (b+1) by ext; simp, Finset.sum_Ico_eq_sum_range, sm_range]

private theorem smallD (n : ℕ) (hn : 11 ≤ n) (hu : n ≤ 27) :
    D n ≤ ∑ r ∈ Finset.Icc (n/2+1) n, F n r * r := by
  simp only [D,cat,F,sm_cc,sm_range,Nat.choose_eq_descFactorial_div_factorial]
  interval_cases n <;> decide +kernel

private def P (k t : ℕ) := (2*k).choose (k+1) * (k+t).choose k *
    (2^(k-1) * (5*k+t+1).choose k)

set_option maxHeartbeats 2000000 in
private theorem Pgrow (k t : ℕ) (hk : 9 ≤ k) (ht : 1 ≤ t) (hu : t ≤ 3) :
    80 * P k t ≤ P (k+1) t := by
  have a := grow (2*k) (k+1) 1 15 4 (by omega) (by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [show 2*(9+u)-(9+u+1)=8+u by omega]
    simp only [rise]; ring_nf; gcongr <;> norm_num)
  have b := grow (5*k+t+1) k 4 11 1 (by omega) (by
    rw [show 5*k+t+1-k=4*k+t+1 by omega]
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hk
    interval_cases t <;> simp only [rise] <;> ring_nf <;> gcongr <;> norm_num)
  rw [show 2*k+1+1=2*(k+1) by omega] at a
  rw [one_mul, show 5*k+t+1+4+1=5*(k+1)+t+1 by omega] at b
  have c : (k+t).choose k ≤ (k+1+t).choose (k+1) := by
    rw [Nat.choose_symm_add, Nat.choose_symm_add (a := k+1)]
    exact Nat.choose_le_choose _ (by omega)
  unfold P
  rw [show k+1-1=k-1+1 by omega, pow_succ]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4 by decide)
  calc
    _ ≤ 330 * ((2*k).choose (k+1) * (k+t).choose k * (2^(k-1) * (5*k+t+1).choose k)) := by rw [← mul_assoc 4]; exact Nat.mul_le_mul_right _ (by decide)
    _ = (15*(2*k).choose (k+1)) * (k+t).choose k * (2^(k-1)*2 * (11*(5*k+t+1).choose k)) := by ring
    _ ≤ (4*(2*(k+1)).choose (k+1+1)) * (k+1+t).choose (k+1) * (2^(k-1)*2 * (5*(k+1)+t+1).choose (k+1)) := Nat.mul_le_mul (Nat.mul_le_mul a c) (Nat.mul_le_mul_left _ b)
    _ = _ := by ring

private theorem Dgrow (n : ℕ) (hn : 28 ≤ n) : D (n+3) ≤ 80*D n := by
  have a : cat (n+3-1) ≤ 64*cat (n-1) := by
    rw [show n+3-1=n-1+1+1+1 by omega]
    exact (cat_growth _).trans ((Nat.mul_le_mul_left 4 (cat_growth _)).trans
      ((Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left 4 (cat_growth _))).trans (by ring_nf; exact le_rfl)))
  unfold D
  calc
    _ ≤ 64*cat (n-1)*(2*(n+3+2)*(n+3+3)) := Nat.mul_le_mul_right _ a
    _ = cat (n-1)*(64*(2*(n+3+2)*(n+3+3))) := by ring
    _ ≤ cat (n-1)*(80*(2*(n+2)*(n+3))) := Nat.mul_le_mul_left _ (by nlinarith)
    _ = _ := by ring

private theorem Pbound (k t : ℕ) (hk : 9 ≤ k) (ht : 1 ≤ t) (hu : t ≤ 3) :
    D (3*k+t) + 2*k ≤ P k t := by
  induction k,hk using Nat.le_induction with
  | base =>
    simp only [P,D,cat,Nat.choose_eq_descFactorial_div_factorial]
    interval_cases t <;> decide +kernel
  | succ k hk ih =>
    apply le_trans _ (Pgrow k t hk ht hu)
    apply le_trans _ (Nat.mul_le_mul_left 80 ih)
    rw [show 3*(k+1)+t=3*k+t+3 by omega]
    have := Dgrow (3*k+t) (by omega)
    omega

private theorem Fbound (k t : ℕ) (hk : 9 ≤ k) (ht : 1 ≤ t) (hu : t ≤ 3) :
    D (3*k+t) ≤ F (3*k+t) (2*k) * (2*k) := by
  let n := 3*k+t
  let r := 2*k
  let b := k+1
  have hm : b ∈ Finset.Icc 1 (min r (n+1-r)) := by
    simp only [b,n,r,Finset.mem_Icc]; omega
  let A (j : ℕ) := r.choose j * (n-r).choose (j-1) *
      (∑ i ∈ Finset.range (r-j+1), (r-j).choose i * (n-1+2*j+i).choose (j-1))
  let S := ∑ j ∈ Finset.Icc 1 (min r (n+1-r)), A j
  have hS : A b ≤ S := Finset.single_le_sum (f := A) (fun _ _ => Nat.zero_le _) hm
  have hA : P k t ≤ A b := by
    unfold A P
    rw [show n-r=k+t by dsimp [n,r]; omega, show b-1=k by dsimp [b],
      show r-b=k-1 by dsimp [r,b]; omega]
    apply Nat.mul_le_mul_left
    rw [← Nat.sum_range_choose, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    exact Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by dsimp [n,b]; omega))
  have he : D n + r ≤ S := (Pbound k t hk ht hu).trans (hA.trans hS)
  change D n ≤ S/r*r
  have ea := Nat.mod_add_div S r
  have eb := Nat.mod_lt S (show 0 < r by dsimp [r]; omega)
  rw [mul_comm]
  omega

private theorem lowerD (n : ℕ) (hn : 11 ≤ n) :
    D n ≤ ∑ r ∈ Finset.Icc (n/2+1) n, F n r * r := by
  by_cases hc : n ≤ 27
  · exact smallD n hn hc
  let k := (n-1)/3
  let t := n-3*k
  have hk : 9 ≤ k := by dsimp [k]; omega
  have ht : 1 ≤ t := by dsimp [t,k]; omega
  have hu : t ≤ 3 := by dsimp [t,k]; omega
  have h := Fbound k t hk ht hu
  rw [show 3*k+t=n by dsimp [t,k]; omega] at h
  apply h.trans
  apply Finset.single_le_sum (f := fun r => F n r * r) (fun _ _ => Nat.zero_le _)
  rw [Finset.mem_Icc]; dsimp [k]; omega

private theorem mid (N i j : ℕ) (h : i ≤ j) (h' : i+j ≤ N) : N.choose i ≤ N.choose j := by
  have aux (a : ℕ) (ha : i ≤ a) (hb : 2*a ≤ N) : N.choose i ≤ N.choose a := by
    induction a, ha using Nat.le_induction with
    | base => exact le_rfl
    | succ a ha ih => exact (ih (by omega)).trans (choose_order _ _ (by omega))
  by_cases hc : 2*j ≤ N
  · exact aux j h hc
  rw [← Nat.choose_symm (show j ≤ N by omega)]
  exact aux _ (by omega) (by omega)

private theorem tail3 (n : ℕ) (hn : 19 ≤ n) : 2*(n+2)*n ≤ (n-1).choose 3 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  apply (Nat.le_div_iff_mul_le (Nat.factorial_pos _)).2
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hn
  change _ * 6 ≤ _
  simp only [Nat.descFactorial_succ,Nat.descFactorial_zero]
  rw [show 19+u-1=18+u by omega,show 18+u-2=16+u by omega,show 18+u-1=17+u by omega]
  simp only [Nat.sub_zero]; ring_nf; omega

private theorem tail5 (n : ℕ) (hn : 19 ≤ n) :
    (n+2).choose 2 * (2*(n+2))*n ≤ (2*n-2).choose 5 := by
  rw [Nat.choose_eq_descFactorial_div_factorial (2*n-2)]
  apply (Nat.le_div_iff_mul_le (Nat.factorial_pos _)).2
  rw [Nat.choose_two_right]
  apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.div_le_self _ _))))
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hn
  change _ * 120 ≤ _
  simp only [Nat.descFactorial_succ,Nat.descFactorial_zero]
  rw [show 2*(19+u)-2=36+2*u by omega,show 36+2*u-4=32+2*u by omega,
    show 36+2*u-3=33+2*u by omega,show 36+2*u-2=34+2*u by omega,
    show 36+2*u-1=35+2*u by omega,show 19+u+2-1=20+u by omega]
  simp only [Nat.sub_zero]; ring_nf; omega

set_option maxHeartbeats 2000000 in
private theorem largeM (n m : ℕ) (hn : 10 ≤ n) (h : m ≤ n) (hm : n < 2*m) :
    B n m * (2*(n+2)) ≤ T n m := by
  by_cases hc : n ≤ 18
  · simp only [B,T,Nat.choose_eq_descFactorial_div_factorial]
    interval_cases n <;> interval_cases m <;> revert hm <;> decide +kernel
  have e : B n m ≤ (2*n-m).choose (n-m) := by
    rw [Nat.choose_symm_of_eq_add (show 2*n-m=n-m+n by omega)]
    unfold B
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2*n-m by omega)
    apply (Nat.div_mul_le_self _ _).trans
    rw [mul_comm m]
    exact Nat.mul_le_mul_left _ (by omega)
  unfold T
  apply (Nat.le_div_iff_mul_le (by omega)).2
  by_cases ha : 3 ≤ n-m
  · rw [mul_assoc, mul_comm (B n m)]
    apply Nat.mul_le_mul
    · exact (Nat.mul_le_mul_left _ h).trans ((tail3 n (by omega)).trans (mid _ _ _ (by omega) (by omega)))
    · exact e.trans ((Nat.choose_le_choose _ (show 2*n-m ≤ n+m by omega)).trans (mid _ _ _ (by omega) (by omega)))
  · have eb := e.trans ((Nat.choose_le_choose _ (show 2*n-m ≤ n+2 by omega)).trans (mid _ _ 2 (by omega) (by omega)))
    apply le_trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ eb) h)
    apply (tail5 n (by omega)).trans
    apply le_trans _ (Nat.le_mul_of_pos_left _ (Nat.choose_pos (show m-1 ≤ n-1 by omega)))
    exact (Nat.choose_le_choose _ (show 2*n-2 ≤ n+m by omega)).trans (mid _ _ _ (by omega) (by omega))

theorem OMA.solution : OMA.R_mo_458525_R2.H2 := by
  refine ⟨ballot_code, catalan_code, ?_, final_bound⟩
  intro n m hn hm h
  apply le_max_of_le_right
  by_cases hc : n < 2*m
  · apply le_max_of_le_left
    apply (Nat.le_div_iff_mul_le (by positivity)).2
    exact (largeM n m hn h hc).trans (Nat.le_add_right _ _)
  by_cases he : n = 10
  · subst n
    apply le_max_of_le_left
    change B 10 m ≤ (T 10 m + ∑ r ∈ (Finset.Icc (m+1) 10).filter (fun r => 2*r < 10+m), F 10 r * r.choose m) / 24
    rw [Finset.sum_filter]
    simp only [B,T,F,sm_cc,sm_range,Nat.choose_eq_descFactorial_div_factorial]
    have hu : m ≤ 5 := by omega
    interval_cases m <;> decide +kernel
  apply le_max_of_le_right
  apply (Nat.le_div_iff_mul_le (by positivity)).2
  apply (Nat.mul_le_mul_right _ (BC n m hm h)).trans
  apply (lowerD n (by omega)).trans
  change _ ≤ ∑ r ∈ Finset.Icc (m+1) n, F n r * r.choose m
  apply le_trans _ (Finset.sum_le_sum_of_subset (show Finset.Icc (n/2+1) n ⊆ Finset.Icc (m+1) n from by
    intro r hr; rw [Finset.mem_Icc] at *; omega) (f := fun r => F n r * r.choose m))
  apply Finset.sum_le_sum
  intro r hr
  rw [Finset.mem_Icc] at hr
  exact Nat.mul_le_mul_left _ ((Nat.choose_one_right r).symm.le.trans (mid r 1 m hm (by omega)))
