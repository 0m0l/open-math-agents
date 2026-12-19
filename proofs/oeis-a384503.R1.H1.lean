import OMAReductions.R_oeis_a384503_R1

/-!
OEIS A384503, proposed by David James Sycamore. This proves the permutation
part of the conjecture.

If m is missing, the distinct sequence eventually exceeds m. At a pair
with gcd greater than one, m is admissible immediately if it is coprime to
the newer entry. Otherwise it is admissible on the following step, since
that step must share a factor with the same entry. Thus all late pairs are
coprime, and the two-back rule forces every late entry to be coprime to m.

Only finitely many multiples of m occur. A missing multiple of 2m gives
a bound E on every even entry. A missing multiple of m times E! then forces
all late prime factors p above E. The unused candidate 2p bounds the next
entry two positions on. A composite controller is at least twice its least
prime factor. A prime controller p would force either a repeat of p or the
excluded 2p. This would leave a strictly smaller entry after every two steps,
contradicting the existence of a least value in the tail.
-/

namespace SycamorePermutation
open OMA.S_oeis_a384503 OMA.R_oeis_a384503_R1

noncomputable abbrev term (n : ℕ) : ℕ := next (terms n)

def Missing (m : ℕ) : Prop := ∀ k, m ∉ terms k

lemma term_mem (n : ℕ) : term n ∈ terms (n+1) := List.mem_cons_self

lemma term_gt (n : ℕ) : 1 < term n := by
  obtain ⟨j,i,t,he,hj,hi,hone⟩ := histories_proper n
  have hpos : 0 < term n := by
    change 0 < next (terms n)
    rw [he]
    exact (next_valid hj hi).1
  have hne : term n ≠ 1 := by
    intro h
    apply next_unused n
    change term n ∈ terms n
    rwa [h]
  omega

lemma term_ne {i j : ℕ} (h : i < j) : term i ≠ term j := by
  intro he
  apply next_unused j
  change term j ∈ terms j
  rw [← he]
  exact history_mem_mono (show i+1 ≤ j by omega) (term_mem i)

lemma term_injective : Function.Injective term := by
  intro i j hij
  rcases lt_trichotomy i j with h | h | h
  · exact (term_ne h hij).elim
  · exact h
  · exact (term_ne h hij.symm).elim

lemma term_eventually_gt (m : ℕ) : ∃ N, ∀ n ≥ N, m < term n :=
  Filter.eventually_atTop.mp (term_injective.nat_tendsto_atTop.eventually (Filter.eventually_gt_atTop m))

lemma selected (n : ℕ) :
    ((term n).gcd (term (n+1)) = 1 ∧ 1 < (term n).gcd (term (n+2))) ∨
    (1 < (term n).gcd (term (n+1)) ∧ (term (n+1)).gcd (term (n+2)) = 1) :=
  (next_valid (t := terms n) (term_gt (n+1)) (term_gt n)).2.2

lemma eligible (n m : ℕ) (hm : 0 < m) (miss : Missing m)
    (h : ((term n).gcd (term (n+1)) = 1 ∧ 1 < (term n).gcd m) ∨
      (1 < (term n).gcd (term (n+1)) ∧ (term (n+1)).gcd m = 1)) :
    term (n+2) ≤ m :=
  candidate_le (t := terms n) (j := term (n+1)) (i := term n) ⟨hm,miss (n+2),h⟩

lemma missing_tail {m : ℕ} (hm : 0 < m) (miss : Missing m) :
    ∃ N, ∀ n ≥ N, (term n).gcd (term (n+1)) = 1 ∧ (term n).gcd m = 1 := by
  obtain ⟨N,hN⟩ := term_eventually_gt m
  have next_coprime (n : ℕ) (hn : N ≤ n) : (term n).gcd (term (n+1)) = 1 := by
    by_contra hne
    obtain ⟨he,_⟩ | ⟨hbad,hnext⟩ := selected n
    · exact hne he
    by_cases hc : (term (n+1)).gcd m = 1
    · have hle := eligible n m hm miss (Or.inr ⟨hbad,hc⟩)
      exact (hN (n+2) (by omega)).not_ge hle
    · have hpos := Nat.gcd_pos_of_pos_right (term (n+1)) hm
      have hle := eligible (n+1) m hm miss (Or.inl ⟨hnext,by omega⟩)
      exact (hN (n+1+2) (by omega)).not_ge hle
  refine ⟨N,fun n hn => ⟨next_coprime n hn,?_⟩⟩
  by_contra hne
  have hpos := Nat.gcd_pos_of_pos_right (term n) hm
  have hle := eligible n m hm miss (Or.inl ⟨next_coprime n hn,by omega⟩)
  exact (hN (n+2) (by omega)).not_ge hle

lemma past_or_late {x k : ℕ} (N : ℕ) (hx : x ∈ terms k) :
    x ∈ terms N ∨ ∃ j ≥ N, term j = x := by
  rcases initial_or_appended hx with hi | ⟨j,_,he⟩
  · exact Or.inl (history_mem_mono (Nat.zero_le _) hi)
  · by_cases hj : j < N
    · left
      rw [← he]
      exact history_mem_mono (show j+1 ≤ N by omega) (term_mem j)
    · exact Or.inr ⟨j,by omega,he⟩

lemma missing_multiple {m : ℕ} (hm : 1 < m) (miss : Missing m) (d : ℕ) (hd : 0 < d) :
    ∃ y : ℕ, 1 < y ∧ d ∣ y ∧ Missing y := by
  obtain ⟨N,hN⟩ := missing_tail (by omega) miss
  let b := (terms N).sum+1
  let y := m*d*b
  have hmd : 0 < m*d := Nat.mul_pos (by omega) hd
  have hb : 0 < b := Nat.succ_pos _
  have hbig : (terms N).sum < y := by
    have hle := Nat.mul_le_mul_right b (show 1 ≤ m*d by omega)
    simp only [one_mul] at hle
    dsimp only [b,y] at *
    omega
  have hmy : m ∣ y := ⟨d*b, by dsimp [y]; ring⟩
  have hdy : d ∣ y := ⟨m*b, by dsimp [y]; ring⟩
  have hy : 0 < y := Nat.mul_pos hmd hb
  refine ⟨y,lt_of_lt_of_le hm (Nat.le_of_dvd hy hmy),hdy,fun k hk => ?_⟩
  rcases past_or_late N hk with hp | ⟨j,hj,he⟩
  · exact hbig.not_ge (entry_le_sum hp)
  · have hdv : m ∣ term j := he ▸ hmy
    have hcommon := Nat.dvd_gcd hdv (dvd_refl m)
    rw [(hN j hj).2] at hcommon
    have := Nat.le_of_dvd (by decide : 0 < 1) hcommon
    omega

lemma no_missing {m : ℕ} (hm : 1 < m) : ¬ Missing m := by
  classical
  intro miss
  obtain ⟨y,hy,dtwo,missy⟩ := missing_multiple hm miss 2 (by decide)
  obtain ⟨A,hA⟩ := missing_tail (Nat.zero_lt_of_lt hy) missy
  let E := (terms A).sum + 2
  have large_even_absent (p : ℕ) (hp : E < p) : Missing (2*p) := by
    intro k hk
    rcases past_or_late A hk with h | ⟨j,hj,he⟩
    · have hle := entry_le_sum h
      dsimp [E] at hp
      omega
    · have hdvd : 2 ∣ term j := ⟨p,he⟩
      have hd := Nat.dvd_gcd hdvd dtwo
      rw [(hA j hj).2] at hd
      norm_num at hd
  obtain ⟨z,hz,dfac,missz⟩ := missing_multiple hm miss E.factorial (Nat.factorial_pos _)
  obtain ⟨N,hN⟩ := missing_tail (Nat.zero_lt_of_lt hz) missz
  have decreasing (n : ℕ) (hn : N ≤ n) : term (n+2) < term n := by
    let p := (term n).minFac
    have hx := term_gt n
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hd : p ∣ term n := Nat.minFac_dvd _
    have hlarge : E < p := by
      by_contra! h
      have hc := Nat.dvd_gcd hd ((Nat.dvd_factorial hp.pos h).trans dfac)
      rw [(hN n hn).2] at hc
      have := Nat.le_of_dvd (by decide : 0 < 1) hc
      exact hp.one_lt.not_ge this
    have absent := large_even_absent p hlarge
    have htwice : p ∣ 2*p := ⟨2,by ring⟩
    have hl : p ≤ (term n).gcd (2*p) :=
      Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega)) (Nat.dvd_gcd hd htwice)
    have upper := eligible n (2*p) (by have := hp.pos; omega) absent
      (Or.inl ⟨(hN n hn).1,hp.one_lt.trans_le hl⟩)
    have fresh : term n ≠ term (n+2) := term_ne (by omega)
    obtain ⟨r,hr⟩ := hd
    by_cases hr2 : 2 ≤ r
    · have hle := Nat.mul_le_mul_left p hr2
      rw [← hr] at hle
      omega
    have hr1 : r=1 := by
      rcases r with _ | r
      · simp at hr
        omega
      · omega
    have heqp : term n = p := by simpa [hr1] using hr
    have share : 1 < (term n).gcd (term (n+2)) := by
      rcases selected n with h | h
      · exact h.2
      · have := (hN n hn).1
        omega
    rw [heqp] at share
    have hpn : p ∣ term (n+2) := hp.dvd_iff_not_coprime.mpr (fun h => share.ne' h.gcd_eq_one)
    obtain ⟨q,hq⟩ := hpn
    have qge : 2 ≤ q := by
      rcases q with _ | q
      · simp at hq
        have := term_gt (n+2)
        omega
      · by_contra! hb
        have h0 : q=0 := by omega
        simp [h0] at hq
        exact fresh (heqp.trans hq.symm)
    have hlo := Nat.mul_le_mul_left p qge
    have eqtwo : term (n+2) = 2*p := by rw [← hq] at hlo; omega
    have hh := term_mem (n+2)
    rw [eqtwo] at hh
    exact (absent _ hh).elim
  have exists_value : ∃ v : ℕ, ∃ n ≥ N, term n = v := ⟨term N,N,le_rfl,rfl⟩
  obtain ⟨i,hi,he⟩ := Nat.find_spec exists_value
  have hlt : term (i+2) < Nat.find exists_value := he ▸ decreasing i hi
  exact Nat.find_min exists_value hlt ⟨i+2,by omega,rfl⟩

lemma initial_value (n : ℕ) (hn : 1 ≤ n) (h3 : n ≤ 3) : a n = n := by
  rw [a,if_neg (by omega),position_stable (k := 0) (Nat.zero_le _) (by omega)]
  interval_cases n <;> rfl

lemma term_above_three (n : ℕ) : 3 < term n := by
  have h (v : ℕ) (hv : v ∈ terms 0) : term n ≠ v := by
    intro e
    apply next_unused n
    change term n ∈ terms n
    rw [e]
    exact history_mem_mono (Nat.zero_le _) hv
  have := h 2 (by decide)
  have := h 3 (by decide)
  have := term_gt n
  omega

lemma index_cases (n : ℕ) : n ≤ 3 ∨ ∃ k, n = k+4 := by
  by_cases h : n ≤ 3
  · exact Or.inl h
  · exact Or.inr ⟨n-4,by omega⟩

theorem permutation : OMA.R_oeis_a384503_R1.H1 := by
  refine ⟨?_,?_,?_⟩
  · intro n hn
    change 1 ≤ n at hn
    change 1 ≤ a n
    rcases index_cases n with h | ⟨k,rfl⟩
    · rwa [initial_value n hn h]
    · rw [append_position]
      exact (term_gt k).le
  · intro i hi j hj he
    change 1 ≤ i at hi
    change 1 ≤ j at hj
    rcases index_cases i with h | ⟨k,rfl⟩ <;> rcases index_cases j with h' | ⟨l,rfl⟩
    · rwa [initial_value i hi h, initial_value j hj h'] at he
    · rw [initial_value i hi h,append_position] at he
      change i = term l at he
      have := term_above_three l
      omega
    · rw [append_position,initial_value j hj h'] at he
      change term k = j at he
      have := term_above_three k
      omega
    · rw [append_position,append_position] at he
      have hkl : k=l := term_injective he
      omega
  · intro m hm
    change 1 ≤ m at hm
    by_cases h : m ≤ 3
    · exact ⟨m,hm,initial_value m hm h⟩
    obtain ⟨k,hk⟩ : ∃ k, m ∈ terms k := by
      by_contra! hall
      exact no_missing (by omega : 1 < m) hall
    rcases initial_or_appended hk with h0 | ⟨j,_,he⟩
    · have hor : m=3 ∨ m=2 ∨ m=1 := by simpa [terms] using h0
      omega
    · exact ⟨j+4, show 1≤j+4 by omega, (append_position j).trans he⟩

end SycamorePermutation

theorem OMA.solution : OMA.R_oeis_a384503_R1.H1 := SycamorePermutation.permutation
