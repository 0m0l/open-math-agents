import OMAReductions.R_oeis_a269740_R1

open OMA.S_oeis_a269740 OMA.R_oeis_a269740_R1

private theorem prev (n x : ℕ) :
    x ∈ terms n ↔ ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ a j = x := by
  induction n with
  | zero => simp [terms]
  | succ n ih =>
    have step : terms (n+1) = terms n ++ [a (n+1)] := by
      simp [a,terms]
    rw [step,List.mem_append,ih,List.mem_singleton]
    constructor
    · rintro (⟨j,hj,h,e⟩|rfl)
      · exact ⟨j,hj,by omega,e⟩
      · exact ⟨n+1,by omega,le_rfl,rfl⟩
    · rintro ⟨j,hj,h,e⟩
      by_cases last : j = n+1
      · right
        rw [← last,e]
      · exact .inl ⟨j,hj,by omega,e⟩

private theorem nextGap (n : ℕ) : p n < p (n+1) := by
  cases n with
  | zero => simp [p,Nat.nth_prime_zero_eq_two]
  | succ n => exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime) (Nat.lt_succ_self n)

private theorem parity (n : ℕ) : Even (p (n+1) - p n) ↔ n+1 ≠ 2 := by
  have odd (k : ℕ) (hk : 0 < k) : Nat.nth Nat.Prime k % 2 = 1 := by
    have lt := Nat.nth_strictMono Nat.infinite_setOfPred_prime hk
    rw [Nat.nth_prime_zero_eq_two] at lt
    exact Nat.odd_iff.mp ((Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k).odd_of_ne_two lt.ne')
  rw [Nat.even_iff]
  match n with
  | 0 => simp [p,Nat.nth_prime_zero_eq_two]
  | 1 => simp [p,Nat.nth_prime_zero_eq_two,Nat.nth_prime_one_eq_three]
  | k+2 =>
    have lt := nextGap (k+2)
    simp only [p] at lt ⊢
    have := odd (k+1) (by omega)
    have := odd (k+2) (by omega)
    omega

theorem OMA.solution : OMA.R_oeis_a269740_R1.H2 := by
  classical
  intro digits
  have least (n : ℕ) : IsLeast
      {m : ℕ | 0 < m ∧ m ∉ terms n ∧ digitSum m = p (n+1) - p n} (a (n+1)) := by
    let T := {m : ℕ | 0 < m ∧ m ∉ terms n ∧ digitSum m = p (n+1) - p n}
    have ne : T.Nonempty := by
      obtain ⟨m,⟨pos,e⟩,large⟩ := (digits _ (Nat.sub_pos_of_lt (nextGap n))).exists_gt
        ((terms n).toFinset.sup id)
      refine ⟨m,pos,fun hm => large.not_ge ?_,e⟩
      exact Finset.le_sup (f := id) (List.mem_toFinset.mpr hm)
    have ea : a (n+1) = sInf T := by simp [a,terms,T]
    rw [ea]
    exact ⟨Nat.sInf_mem ne, fun _ h => Nat.sInf_le h⟩
  have spec (n : ℕ) : 0 < a (n+1) ∧ a (n+1) ∉ terms n ∧
      digitSum (a (n+1)) = p (n+1) - p n := (least n).1
  have diff (i j : ℕ) (hi : 1 ≤ i) (h : i < j) : a i ≠ a j := by
    obtain _|j := j
    · omega
    exact fun e => (spec j).2.1 ((prev _ _).mpr ⟨i,hi,by omega,e⟩)
  let E := {m : ℕ | 0 < m ∧ Even (digitSum m)}
  have inf : (Set.ofPred fun m => Even (digitSum m)).Infinite := by
    apply (digits 2 (by decide)).mono
    rintro m ⟨_,eq⟩
    change Even (digitSum m)
    rw [eq]
    exact even_two
  have eBij : Set.BijOn evenDigitSum {k : ℕ | 1 ≤ k} E := by
    have inc : StrictMono evenDigitSum := Nat.nth_strictMono inf
    have zero : evenDigitSum 0 = 0 := by
      unfold evenDigitSum
      rw [Nat.nth_zero]
      exact Nat.eq_zero_of_le_zero (Nat.sInf_le (show Even (digitSum 0) by simp [digitSum]))
    refine ⟨fun k hk => ⟨?_,Nat.nth_mem_of_infinite inf k⟩,
      inc.injective.injOn, ?_⟩
    · rw [← zero]
      exact inc (show 0 < k from hk)
    · rintro m ⟨hm,he⟩
      have mem : m ∈ Set.range evenDigitSum := by
        unfold evenDigitSum
        rw [Nat.range_nth_of_infinite inf]
        exact he
      obtain ⟨k,rfl⟩ := mem
      refine ⟨k,?_,rfl⟩
      change 1 ≤ k
      by_contra! h
      rw [show k = 0 by omega, zero] at hm
      omega
  have posSum (m : ℕ) (hm : 0 < m) : 0 < digitSum m := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      unfold digitSum
      rw [Nat.digits_def' (by decide) hm,List.sum_cons]
      by_cases h : 0 < m / 10
      · have pos := ih (m / 10) (by omega) h
        unfold digitSum at pos
        omega
      · omega
  constructor
  · intro gaps
    let J := {n : ℕ | 1 ≤ n ∧ n ≠ 2}
    have aBij : Set.BijOn a J E := by
      constructor
      · rintro (_|n) ⟨hn,hne⟩
        · omega
        refine ⟨(spec n).1,?_⟩
        rw [(spec n).2.2, parity]
        exact hne
      constructor
      · intro i hi j hj eq
        rcases lt_trichotomy i j with h|h|h
        · exact False.elim (diff i j hi.1 h eq)
        · exact h
        · exact False.elim (diff j i hj.1 h eq.symm)
      · rintro m ⟨hm,he⟩
        have hit : ∃ n : ℕ, a (n+1) = m := by
          by_contra! miss
          have inj : Function.Injective (fun n : ℕ => a (n+1)) := by
            intro i j eq
            rcases lt_trichotomy i j with h|h|h
            · exact False.elim (diff (i+1) (j+1) (by omega) (by omega) eq)
            · exact h
            · exact False.elim (diff (j+1) (i+1) (by omega) (by omega) eq.symm)
          apply (gaps _ (posSum m hm) he).image inj.injOn
          apply (Set.finite_Iic m).subset
          rintro _ ⟨n,hn,rfl⟩
          apply (least n).2
          refine ⟨hm,?_,Eq.symm hn⟩
          rw [prev]
          rintro ⟨_|j,hj,_,e⟩
          · omega
          · exact miss j e
        obtain ⟨n,eq⟩ := hit
        refine ⟨n+1,⟨by omega,(parity n).mp ?_⟩,eq⟩
        rw [← (spec n).2.2,eq]
        exact he
    have inverse := aBij.invOn_invFunOn
    have comp := (aBij.symm inverse.symm).comp eBij
    exact ⟨_,fun k hk => ⟨(comp.mapsTo hk).1,inverse.2 (eBij.mapsTo hk)⟩,comp⟩
  · rintro ⟨f,hf,_⟩ d hd he
    intro finite
    apply digits d hd
    apply (finite.image fun n => a (n+1)).subset
    rintro m ⟨hm,eq⟩
    obtain ⟨k,hk,h⟩ := eBij.surjOn (show m ∈ E from ⟨hm,eq.symm ▸ he⟩)
    obtain ⟨pos,ea⟩ := hf k hk
    have e : a (f k - 1 + 1) = m := by rw [Nat.sub_add_cancel pos,ea,h]
    refine ⟨f k - 1,?_,e⟩
    change p (f k - 1 + 1) - p (f k - 1) = d
    rw [← (spec _).2.2,e,eq]
