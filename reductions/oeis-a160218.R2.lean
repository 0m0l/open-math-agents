import OMAStatements.S_oeis_a160218

/-!
# Three local tests for the prime conjectures about A160256

The reduced divisor determines which missing numbers are admissible.
The tests concern (1) the first admissible copy of a prime divisor,
(2) when a current missing prime is eventually admissible, and
(3) coverage of the short gap to another prime at a frontier advance.
Together they imply that every positive integer occurs, in addition to all
four assertions requested in the statement.
-/

namespace OMA.R_oeis_a160218_R2
open OMA.S_oeis_a160218

private noncomputable def lag (k : ℕ) : ℕ :=
  (terms k).getD 1 0 / Nat.gcd ((terms k).getD 1 0) ((terms k).getD 0 0)

def H1 : Prop := ∀ k : ℕ, (lag k).Prime → lag k ∉ terms k → lag k = mex (k+2)

def H2 : Prop := ∀ k : ℕ, (mex (k+2)).Prime → ∃ j ≥ k, lag j ∣ mex (k+2)

def H3 : Prop := ∀ k : ℕ, let p := mex (k+2)
  5 ≤ p → lag k ∣ p → ∃ q > p, q.Prime ∧ ∀ c, p < c → c < q → c ∈ terms k

lemma prefix_len (k : ℕ) : (terms k).length = k+2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

private theorem admissible (l : List ℕ) (hx : 0 < l.getD 1 0) :
    {m : ℕ | 1 ≤ m ∧ m ∉ l ∧ l.getD 1 0 ∣ m * l.getD 0 0}.Nonempty := by
  let x := l.getD 1 0
  let w := x*(l.sum+1)
  have h : l.sum < w := by
    dsimp [w]; nlinarith only [hx, Nat.mul_le_mul_right (l.sum+1) (show 1 ≤ x from hx)]
  exact ⟨w, by omega, fun hm => (Nat.not_le_of_gt h) (List.le_sum_of_mem hm),
    dvd_mul_of_dvd_left (dvd_mul_right x _) _⟩

private theorem prefix_facts (k : ℕ) :
    (∀ a ∈ terms k, 0 < a) ∧ (terms k).Nodup := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h1 : 1 < (terms k).length := by rw [prefix_len]; omega
    have hx : 0 < (terms k).getD 1 0 := by
      rw [List.getD_eq_getElem _ _ h1]
      exact ih.1 _ (List.getElem_mem _)
    obtain ⟨hp, hm, _⟩ := Nat.sInf_mem (admissible _ hx)
    exact ⟨by simpa only [terms,next,List.mem_cons,forall_eq_or_imp] using
      And.intro (show 0 < _ from hp) ih.1, List.nodup_cons.mpr ⟨hm,ih.2⟩⟩

private theorem increasing_prefix {k j : ℕ} (h : k ≤ j) :
    (terms k).reverse <+: (terms j).reverse := by
  induction j, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ j _ ih =>
    apply ih.trans
    simp only [terms, List.reverse_cons]
    exact List.prefix_append _ _

private theorem term_at {i k : ℕ} (hi : 0 < i) (hk : i ≤ k+2) :
    b i = (terms k).reverse[i-1]'(by simp [prefix_len]; omega) := by
  unfold b
  rw [List.getD_eq_getElem _ _ (by simp [prefix_len]; omega)]
  rcases le_total i k with h|h
  · exact (increasing_prefix h).getElem _
  · exact ((increasing_prefix h).getElem _).symm

private theorem injective_pos {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    (eq : b i = b j) : i = j := by
  rw [term_at (k:=i+j) hi (by omega), term_at (k:=i+j) hj (by omega)] at eq
  have h := (List.nodup_reverse.mpr (prefix_facts (i+j)).2).getElem_inj_iff.mp eq
  omega

private theorem mem_before (k a : ℕ) :
    a ∈ terms k ↔ ∃ i, 0 < i ∧ i ≤ k+2 ∧ b i = a := by
  rw [← List.mem_reverse, List.mem_iff_getElem]
  constructor
  · rintro ⟨j,hj,ha⟩
    have h : j < k+2 := by simpa [prefix_len] using hj
    refine ⟨j+1, by omega, by omega, ?_⟩
    simpa only [term_at (k:=k) (i:=j+1) (by omega) (by omega), Nat.add_sub_cancel] using ha
  · rintro ⟨i,hi,hk,ha⟩
    exact ⟨i-1, by simp [prefix_len]; omega, (term_at hi hk).symm.trans ha⟩

private theorem term_new (k : ℕ) :
    b (k+3) = (terms (k+1)).getD 0 0 := by
  rw [term_at (k:=k+1) (by omega) (by omega)]
  simp only [terms,List.reverse_cons,List.getD_cons_zero]
  rw [List.getElem_append_right (by simp [prefix_len])]
  simp [prefix_len]



private def Seen (N m : ℕ) := ∃ j, 1 ≤ j ∧ j ≤ N ∧ b j = m

private theorem miss_exists (N : ℕ) :
    {m : ℕ | 1 ≤ m ∧ ∀ j, 1 ≤ j → j ≤ N → b j ≠ m}.Nonempty := by
  refine ⟨(terms N).sum + 1, by omega, ?_⟩
  intro j pos lt eq
  have h := (mem_before N _).mpr ⟨j,pos, by omega,eq⟩
  have := List.le_sum_of_mem h
  omega

private theorem mex_pos (N : ℕ) : 0 < mex N := (Nat.sInf_mem (miss_exists N)).1

private theorem mex_fresh (N : ℕ) : ¬ Seen N (mex N) := by
  rintro ⟨j,hj,ht,he⟩
  exact (Nat.sInf_mem (miss_exists N)).2 j hj ht he

private theorem mex_le {N m : ℕ} (pos : 0 < m) (h : ¬ Seen N m) : mex N ≤ m := by
  exact Nat.sInf_le (s:={x : ℕ | 1 ≤ x ∧ ∀ j, 1 ≤ j → j ≤ N → b j ≠ x})
    ⟨pos,fun j a z he => h ⟨j,a,z,he⟩⟩

private theorem seen_mono {i j m : ℕ} (h : i ≤ j) (v : Seen i m) : Seen j m := by
  obtain ⟨t,ht,hi,he⟩ := v
  exact ⟨t,ht, by omega,he⟩

private theorem mex_mono {i j : ℕ} (h : i ≤ j) : mex i ≤ mex j :=
  mex_le (mex_pos j) (fun v => mex_fresh j (seen_mono h v))

private theorem seen_of_lt {j m : ℕ} (pos : 0 < m) (lt : m < mex j) : Seen j m := by
  by_contra no
  exact (Nat.not_le_of_gt lt) (mex_le pos no)

private theorem not_mem_mex (k : ℕ) : mex (k+2) ∉ terms k := by
  intro h
  exact mex_fresh _ ((mem_before _ _).mp h)

private theorem lag_criterion (k m : ℕ) :
    lag k ∣ m ↔ (terms k).getD 1 0 ∣ m*(terms k).getD 0 0 := by
  have hx : 0 < (terms k).getD 1 0 := by
    rw [List.getD_eq_getElem _ _ (by simp [prefix_len])]
    exact (prefix_facts _).1 _ (List.getElem_mem _)
  unfold lag
  rw [Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_pos_of_pos_left _ hx),
      Nat.dvd_gcd_mul_iff_dvd_mul, Nat.mul_comm]

private theorem choose_facts (k : ℕ) :
    0 < b (k+3) ∧ b (k+3) ∉ terms k ∧ lag k ∣ b (k+3) := by
  have hx : 0 < (terms k).getD 1 0 := by
    rw [List.getD_eq_getElem _ _ (by simp [prefix_len])]
    exact (prefix_facts _).1 _ (List.getElem_mem _)
  rw [term_new]
  change 0 < next (terms k) ∧ next (terms k) ∉ terms k ∧ lag k ∣ next (terms k)
  obtain ⟨pos,miss,dv⟩ := Nat.sInf_mem (admissible _ hx)
  exact ⟨pos,miss,(lag_criterion _ _).mpr dv⟩

private theorem choose_le (k m : ℕ) (pos : 0 < m) (absent : m ∉ terms k) (dv : lag k ∣ m) :
    b (k+3) ≤ m := by
  rw [term_new]
  exact Nat.sInf_le (s:={x : ℕ | 1 ≤ x ∧ x ∉ terms k ∧
    (terms k).getD 1 0 ∣ x*(terms k).getD 0 0}) ⟨pos,absent,(lag_criterion _ _).mp dv⟩

private theorem frontier_le (k : ℕ) : mex (k+2) ≤ b (k+3) :=
  mex_le (choose_facts k).1 (fun seen => (choose_facts k).2.1 ((mem_before _ _).mpr seen))

private theorem takes_frontier (k : ℕ) (dv : lag k ∣ mex (k+2)) :
    b (k+3) = mex (k+2) :=
  Nat.le_antisymm (choose_le _ _ (mex_pos _) (not_mem_mex _) dv) (frontier_le k)

private theorem at_one : b 1 = 1 := term_at (k:=0) (by decide) (by decide)
private theorem at_two : b 2 = 2 := term_at (k:=0) (by decide) (by decide)
private theorem frontier_one : mex 1 = 2 := by
  apply Nat.le_antisymm (mex_le (by decide : 0 < 2) ?_) ?_
  · rintro ⟨j,hj,hi,he⟩
    have : j = 1 := by omega
    simp [this,at_one] at he
  · by_contra! h
    have pos := mex_pos 1
    have eq : mex 1 = 1 := by omega
    exact mex_fresh _ ⟨1,by decide,by decide,at_one.trans eq.symm⟩

private theorem prime_at_frontier (h₁ : H1) (i : ℕ) (hi : 0 < i) (hp : (b i).Prime) :
    b i = mex (i-1) := by
  by_cases small : i < 3
  · interval_cases i
    · exact (Nat.not_prime_one (at_one ▸ hp)).elim
    · exact at_two.trans frontier_one.symm
  obtain ⟨k,rfl⟩ : ∃ k, i=k+3 := ⟨i-3, by omega⟩
  have h := choose_facts k
  rcases hp.eq_one_or_self_of_dvd _ h.2.2 with one|same
  · exact takes_frontier k (one ▸ one_dvd _)
  · rw [← same]
    exact h₁ k (same ▸ hp) (same ▸ h.2.1)

private theorem no_larger_prime (h₁ : H1) {k q : ℕ} (prime : q.Prime)
    (big : mex (k+2) < q) : q ∉ terms k := by
  intro mem
  obtain ⟨i,hi,hk,he⟩ := (mem_before k q).mp mem
  have := prime_at_frontier h₁ i hi (he ▸ prime)
  have := mex_mono (i:=i-1) (j:=k+2) (by omega)
  omega


private theorem mex_eq_given {N m : ℕ} (pos : 0 < m) (miss : ¬ Seen N m)
    (earlier : ∀ c, 0 < c → c < m → Seen N c) : mex N = m := by
  apply Nat.le_antisymm (mex_le pos miss)
  by_contra! h
  exact mex_fresh _ (earlier _ (mex_pos _) h)

private theorem frontier_two : mex 2 = 3 := by
  apply mex_eq_given (by decide)
  · rintro ⟨j,hj,ht,he⟩
    interval_cases j <;> simp [at_one,at_two] at he
  · intro c hc h
    interval_cases c
    · exact ⟨1,by decide,by decide,at_one⟩
    · exact ⟨2,by decide,by decide,at_two⟩

private theorem at_three : b 3 = 3 := by
  exact (takes_frontier 0 (show lag 0 ∣ mex 2 from by
    change 1 ∣ mex 2; exact one_dvd _)).trans frontier_two

private theorem frontier_three : mex 3 = 4 := by
  apply mex_eq_given (by decide)
  · rintro ⟨j,hj,ht,he⟩
    interval_cases j <;> simp [at_one,at_two,at_three] at he
  · intro c hc h
    interval_cases c
    · exact ⟨1,by decide,by decide,at_one⟩
    · exact ⟨2,by decide,by decide,at_two⟩
    · exact ⟨3,by decide,by decide,at_three⟩

private theorem at_four : b 4 = 4 := by
  apply (takes_frontier 1 ?_).trans frontier_three
  have next₀ : next (terms 0) = 3 := (term_new 0).symm.trans at_three
  change lag 1 ∣ mex 3
  rw [frontier_three]
  dsimp only [lag,terms,List.getD_cons_zero,List.getD_cons_succ]
  rw [show next [2,1] = 3 from next₀]
  decide

private theorem frontier_four : mex 4 = 5 := by
  apply mex_eq_given (by decide)
  · rintro ⟨j,hj,ht,he⟩
    interval_cases j <;> simp [at_one,at_two,at_three,at_four] at he
  · intro c hc h
    interval_cases c
    · exact ⟨1,by decide,by decide,at_one⟩
    · exact ⟨2,by decide,by decide,at_two⟩
    · exact ⟨3,by decide,by decide,at_three⟩
    · exact ⟨4,by decide,by decide,at_four⟩

private theorem stable_frontier (k : ℕ) (h : b (k+3) ≠ mex (k+2)) : mex (k+3) = mex (k+2) := by
  apply Nat.le_antisymm (mex_le (mex_pos _) ?_) (mex_mono (by omega))
  rintro ⟨j,hj,ht,he⟩
  by_cases x : j ≤ k+2
  · exact mex_fresh _ ⟨j,hj,x,he⟩
  · have : j=k+3 := by omega
    exact h (this ▸ he)

private theorem frontier_prime (h₁ : H1) (h₃ : H3) (N : ℕ) (hn : 1 ≤ N) (hh : N ≠ 3) :
    (mex N).Prime := by
  by_cases low : N < 4
  · interval_cases N
    · rw [frontier_one]; decide
    · rw [frontier_two]; decide
    · contradiction
  have hN : 4 ≤ N := by omega
  clear hh hn low
  induction N, hN using Nat.le_induction with
  | base => rw [frontier_four]; decide
  | succ N four ih =>
    obtain ⟨k,rfl⟩ : ∃ k, N=k+2 := ⟨N-2,by omega⟩
    by_cases eq : b (k+3) = mex (k+2)
    · have five := (frontier_four ▸ mex_mono four : 5 ≤ mex (k+2))
      obtain ⟨q,hq,prime,gap⟩ := h₃ k five (eq ▸ (choose_facts k).2.2)
      have answer : mex (k+3) = q := by
        apply mex_eq_given prime.pos
        · rintro ⟨j,hj,ht,he⟩
          by_cases early : j ≤ k+2
          · exact no_larger_prime h₁ prime hq ((mem_before _ _).mpr ⟨j,hj,early,he⟩)
          · have : j=k+3 := by omega
            rw [this,eq] at he
            omega
        · intro c pos lt
          rcases lt_trichotomy c (mex (k+2)) with v|v|v
          · exact seen_mono (by omega) (seen_of_lt pos v)
          · exact ⟨k+3,by omega,by omega,eq.trans v.symm⟩
          · exact seen_mono (by omega) ((mem_before _ _).mp (gap c v lt))
      rwa [answer]
    · rwa [stable_frontier k eq]

/-- The local tests imply surjectivity on all positive integers. -/
theorem all_values (h₁ : H1) (h₂ : H2) (h₃ : H3) (m : ℕ) (pos : 0 < m) :
    ∃ i, 0 < i ∧ b i = m := by
  have grow (k : ℕ) (four : 4 ≤ k+2) : ∃ j ≥ k, mex (k+2) < mex (j+2) := by
    let p := mex (k+2)
    obtain ⟨t,ht,dv⟩ := h₂ k (frontier_prime h₁ h₃ _ (by omega) (by omega))
    refine ⟨t+1,by omega,?_⟩
    have mono := mex_mono (i:=k+2) (j:=t+2) (by omega)
    have later := mex_mono (i:=t+2) (j:=t+1+2) (by omega)
    by_contra! small
    have he : mex (t+2) = mex (k+2) := by omega
    have he' : mex (t+1+2) = mex (t+2) := by omega
    have chosen := takes_frontier t (he.symm ▸ dv)
    exact mex_fresh (t+1+2) ⟨t+3,by omega,by omega,chosen.trans he'.symm⟩
  have cover (n : ℕ) : ∃ k ≥ 2, n < mex (k+2) := by
    induction n with
    | zero => exact ⟨2, by decide, mex_pos _⟩
    | succ n ih =>
      obtain ⟨k,hk,h⟩ := ih
      obtain ⟨t,ht,incr⟩ := grow k (by omega)
      exact ⟨t,by omega,by omega⟩
  obtain ⟨k,_,big⟩ := cover m
  obtain ⟨i,hi,_,he⟩ := seen_of_lt pos big
  exact ⟨i,hi,he⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a160218.main := by
  intro h₁ h₂ h₃
  refine ⟨?_, fun p hp => all_values h₁ h₂ h₃ p hp.pos, frontier_prime h₁ h₃,
    prime_at_frontier h₁⟩
  intro i j hi lt pi pj
  have fi := prime_at_frontier h₁ i hi pi
  have fj := prime_at_frontier h₁ j (by omega) pj
  have mono := mex_mono (i:=i-1) (j:=j-1) (by omega)
  have ne : b i ≠ b j := fun eq => (Nat.ne_of_lt lt) (injective_pos hi (by omega) eq)
  omega

/-- Each local condition is also forced by the original four conjectures. -/
theorem necessary (root : type_of% @OMA.S_oeis_a160218.main) : H1 ∧ H2 ∧ H3 := by
  obtain ⟨_,allPrimes,frontier,atPrime⟩ := root
  refine ⟨?_,?_,?_⟩
  · intro k prime fresh
    have h := choose_facts k
    have eq : b (k+3) = lag k := Nat.le_antisymm
      (choose_le _ _ prime.pos fresh (dvd_refl _)) (Nat.le_of_dvd h.1 h.2.2)
    exact eq.symm.trans (atPrime (k+3) (by omega) (eq ▸ prime))
  · intro k hp
    obtain ⟨i,pos,val⟩ := allPrimes _ hp
    have late : k+2 < i := by
      by_contra! h
      exact mex_fresh _ ⟨i,pos,h,val⟩
    obtain ⟨j,rfl⟩ : ∃ j, i=j+3 := ⟨i-3,by omega⟩
    exact ⟨j,by omega,val ▸ (choose_facts j).2.2⟩
  · intro k
    dsimp only
    intro five dv
    have eq := takes_frontier k dv
    have hk : k ≠ 0 := by
      rintro rfl
      change 5 ≤ mex 2 at five
      rw [frontier_two] at five
      omega
    have big : mex (k+2) < mex (k+3) := by
      apply lt_of_le_of_ne (mex_mono (by omega))
      intro same
      exact mex_fresh _ ⟨k+3,by omega,by omega,eq.trans same⟩
    refine ⟨mex (k+3),big,frontier _ (by omega) (by omega),?_⟩
    intro c hc lt
    obtain ⟨j,pos,le,val⟩ := seen_of_lt (by omega) lt
    apply (mem_before _ _).mpr
    refine ⟨j,pos,?_,val⟩
    by_contra! gt
    have : j=k+3 := by omega
    rw [this,eq] at val
    omega

/-- At the first appearance of a prime *factor*, the entire shorter
multiplication table of the reduced divisor has already appeared. -/
theorem first_prime_factor (k p : ℕ) (prime : p.Prime)
    (old : ∀ m ∈ terms k, ¬ p ∣ m) (newFactor : p ∣ b (k+3)) :
    b (k+3) = lag k * p ∧ ∀ s, 0 < s → s < p → lag k * s ∈ terms k := by
  have h := choose_facts k
  have ld : lag k ∣ (terms k).getD 1 0 := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have lagPos := Nat.pos_of_dvd_of_pos h.2.2 h.1
  have mem : (terms k).getD 1 0 ∈ terms k := by
    rw [List.getD_eq_getElem _ _ (by simp [prefix_len])]
    exact List.getElem_mem _
  have non : ¬ p ∣ lag k := fun dv => old _ mem (dvd_trans dv ld)
  obtain ⟨t,ht⟩ := h.2.2
  have tp : 0 < t := by
    by_contra! zero
    simp [Nat.eq_zero_of_le_zero zero] at ht
    omega
  have div : p ∣ t := (prime.dvd_mul.mp (ht ▸ newFactor)).resolve_left non
  have up := choose_le k (lag k*p) (Nat.mul_pos lagPos prime.pos)
    (fun m => old _ m (dvd_mul_left _ _)) (dvd_mul_right _ _)
  have eq := Nat.le_antisymm up (ht ▸ Nat.mul_le_mul_left (lag k) (Nat.le_of_dvd tp div))
  refine ⟨eq,?_⟩
  intro s pos lt
  by_contra miss
  have le := choose_le k _ (Nat.mul_pos lagPos pos) miss (dvd_mul_right _ _)
  rw [eq] at le
  exact (Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_left lt lagPos)) le

end OMA.R_oeis_a160218_R2
