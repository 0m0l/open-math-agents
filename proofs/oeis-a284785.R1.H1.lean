import OMAReductions.R_oeis_a284785_R1

open OMA.S_oeis_a284785

private theorem grow (B a b : ℕ) :
    ∃ c : ℕ, B+b < c ∧
      ∀ p : ℕ, p.Prime → 0 < b → p ∣ b → (p ∣ c ↔ ¬ p ∣ a) := by
  let S := b.primeFactors.filter (fun p => ¬ p ∣ a)
  let r := ∏ p ∈ S, p
  have ps : ∀ p ∈ S, Nat.Prime p := fun p h =>
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1
  have hr : 0 < r := Finset.prod_pos (fun p h => (ps p h).pos)
  obtain ⟨q,hq,pq⟩ := Nat.exists_infinite_primes (B+b+1)
  refine ⟨r*q,lt_of_lt_of_le (by omega : B+b < q) (Nat.le_mul_of_pos_left _ hr),?_⟩
  intro p hp pos dp
  have bz := pos.ne'
  have ne : ¬ p ∣ q := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq hp pq).mp h
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero bz) dp
    omega
  rw [hp.dvd_mul,or_iff_left ne]
  have mem : p ∈ r.primeFactors ↔ p ∣ r := by
    rw [Nat.mem_primeFactors_of_ne_zero hr.ne', and_iff_right hp]
  rw [← mem,show r.primeFactors = S from Nat.primeFactors_prod ps]
  exact (Finset.mem_filter).trans (and_iff_right (Nat.mem_primeFactors.mpr ⟨hp,dp,bz⟩))

theorem OMA.solution : OMA.R_oeis_a284785_R1.H1 := by
  intro f hf i u hu unused same
  let B := (Finset.range (i+1)).sup f
  have bd : ∀ j, j ≤ i → f j ≤ B := fun j h =>
    Finset.le_sup (f := f) (Finset.mem_range.mpr (by omega))
  choose nxt hn using grow B
  let t : ℕ → ℕ × ℕ := Nat.rec (motive := fun _ => ℕ × ℕ)
    (f i,u) (fun _ z => (z.2,nxt z.1 z.2))
  let v := fun j => (t j).2
  have first : v 0 = u := rfl
  have step (j : ℕ) : B + v j < v (j+1) :=
    (hn (t j).1 (t j).2).1
  have inc : StrictMono v := strictMono_nat_of_lt_succ (fun j => by have := step j; omega)
  have vp (j : ℕ) : 0 < v j := hu.trans_le (inc.monotone (Nat.zero_le j))
  let g := fun j : ℕ => if j ≤ i then f j else v (j-(i+1))
  have front : ∀ j, j ≤ i → g j = f j := fun j hj => if_pos hj
  have back : ∀ j, g (i+1+j) = v j := by
    intro j
    simp [g,show ¬i+1+j ≤ i by omega]
  have start : g (i+1) = u := (back 0).trans first
  have sep (j k : ℕ) (hj : j ≤ i) : f j ≠ v k := by
    cases k with
    | zero => exact unused j hj
    | succ k =>
      have := step k
      have := bd j hj
      omega
  have turn (s : ℕ) (l : i < s) (p : ℕ) (hp : p.Prime) (d : p ∣ g s) :
      p ∣ g (s+1) ↔ ¬ p ∣ g (s-1) := by
    obtain ⟨j,rfl⟩ : ∃ j, s = i+1+j := ⟨s-(i+1),by omega⟩
    rw [back] at d
    rw [add_assoc (i+1) j 1,back]
    have prev : g (i+1+j-1) = (t j).1 := by
      cases j with
      | zero => exact front i le_rfl
      | succ k =>
        rw [show i+1+(k+1)-1 = i+1+k by omega,back]
    rw [prev]
    exact (hn (t j).1 (t j).2).2 p hp (vp j) d
  have ok : Valid g := by
    refine ⟨?_,?_,?_⟩
    · intro j
      unfold g
      split
      · exact hf.1.1 _
      · exact vp _
    · intro a b eq
      unfold g at eq
      split_ifs at eq with ha hb hb
      · exact hf.1.2.1 eq
      · exact (sep a _ ha eq).elim
      · exact (sep b _ hb eq.symm).elim
      · have := inc.injective eq
        omega
    intro p hp s ds hs
    by_cases si : i < s
    · have h : p ∣ g (s+1) := (turn s si p hp ds).mpr (hs.resolve_left (by omega))
      exact ⟨h,fun d => ((turn (s+1) (by omega) p hp h).mp d) ds⟩
    rw [front _ (by omega)] at ds
    rw [front _ (by omega)] at hs
    obtain ⟨d1,d2⟩ := hf.1.2.2 p hp s ds hs
    by_cases endAt : s = i
    · subst s
      have h : p ∣ g (i+1) := start.symm ▸ (same p hp ds).mpr d1
      refine ⟨h,fun d => ((turn (i+1) (by omega) p hp h).mp d) ?_⟩
      exact (front i le_rfl).symm ▸ ds
    rw [front _ (by omega)]
    refine ⟨d1,?_⟩
    by_cases last : i = s+1
    · subst i
      rw [start]
      exact fun d => d2 ((same p hp d1).mp d)
    rw [front _ (by omega)]
    exact d2
  by_contra! less
  rcases hf.2 g ok with eq|⟨j,prior,lt⟩
  · rw [← eq] at start
    omega
  · rcases lt_trichotomy j (i+1) with l|rfl|l
    · exact lt.ne (front j (by omega)).symm
    · omega
    · have := prior _ l
      omega
