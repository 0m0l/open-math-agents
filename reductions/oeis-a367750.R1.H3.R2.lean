import OMAReductions.R_oeis_a367750_R1

/-!
# A367750: a local test for the first gap in the prime terms

Suppose the prime values seen so far are exactly the primes below p.
A jump over p can only happen at a pair of nonprime terms whose product
is divisible by every smaller prime. It suffices to rule out p dividing
the older term, then p dividing the newer one when it misses the older.
Neither test mentions the output of the next step or assumes surjectivity.
-/

namespace OMA.R_oeis_a367750_R1_H3_R2
open OMA.S_oeis_a367750

/-- Exclude the first missing prime from the older term. -/
def H1 : Prop :=
  ∀ k p : ℕ, p.Prime →
    (∀ r : ℕ, r.Prime → (r ∈ terms k ↔ r < p)) →
    ¬ (a (k+1)).Prime → ¬ (a (k+2)).Prime →
    (∀ r : ℕ, r.Prime → r < p → r ∣ a (k+1) * a (k+2)) →
    ¬ p ∣ a (k+1)

/-- Exclude the first missing prime from the newer term when it misses the older one. -/
def H2 : Prop :=
  ∀ k p : ℕ, p.Prime →
    (∀ r : ℕ, r.Prime → (r ∈ terms k ↔ r < p)) →
    ¬ (a (k+1)).Prime → ¬ (a (k+2)).Prime →
    (∀ r : ℕ, r.Prime → r < p → r ∣ a (k+1) * a (k+2)) →
    ¬ p ∣ a (k+1) → ¬ p ∣ a (k+2)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a367750.R2.lean#L12-L18 (via LTS Wiki)
lemma member_le_sum (l : List ℕ) {v : ℕ} (hv : v ∈ l) : v ≤ l.sum := by
  induction l with
  | nil => simp at hv
  | cons x xs ih =>
    rcases List.mem_cons.mp hv with rfl | h
    · simp
    · have hle := ih h; simp only [List.sum_cons]; omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a367750.R2.lean#L20-L27 (via LTS Wiki)
lemma least_novel_spec (l : List ℕ) {p : ℕ} (hp : 0 < p) :
    0 < lnm l p ∧ p ∣ lnm l p ∧ lnm l p ∉ l := by
  apply Nat.sInf_mem (s := {t : ℕ | 0 < t ∧ p ∣ t ∧ t ∉ l})
  refine ⟨p * (l.sum + 1), by positivity, dvd_mul_right _ _, ?_⟩
  intro h
  have hm := member_le_sum l h
  have hlt := Nat.mul_le_mul_right (l.sum + 1) hp
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a367750.R2.lean#L35-L43 (via LTS Wiki)
lemma fresh_prime_spec {i j : ℕ} (hi : 0 < i) (hj : 0 < j) :
    let q := sInf {q : ℕ | q.Prime ∧ ¬ q ∣ i*j}
    q.Prime ∧ ¬ q ∣ i*j := by
  apply Nat.sInf_mem (s := {q : ℕ | q.Prime ∧ ¬ q ∣ i*j})
  obtain ⟨p, hbig, hprime⟩ := Nat.exists_infinite_primes (i*j+1)
  refine ⟨p,hprime,?_⟩
  intro hd
  have := Nat.le_of_dvd (Nat.mul_pos hi hj) hd
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a367750.R2.lean#L45-L48 (via LTS Wiki)
lemma length_terms (k : ℕ) : (terms k).length = k+2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms,ih,Nat.add_assoc]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a367750.R2.lean#L50-L50 (via LTS Wiki)
lemma a_one : a 1 = 1 := by rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a367750.R2.lean#L52-L57 (via LTS Wiki)
lemma next_eq_a (k : ℕ) : a (k+3) = next (terms k) := by
  unfold a
  rw [show k+3-1=k+2 by omega, terms, terms, List.reverse_cons, List.reverse_cons, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simp [length_terms])]
  rw [List.getElem?_append_right (by simp [length_terms])]
  simp [length_terms]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a367750.R2.lean#L59-L62 (via LTS Wiki)
lemma head_eq_a (k : ℕ) : (terms k).headD 0 = a (k+2) := by
  cases k with
  | zero => rfl
  | succ k => exact (next_eq_a k).symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a367750.R2.lean#L64-L67 (via LTS Wiki)
lemma tail_head_eq_a (k : ℕ) : (terms k).tail.headD 0 = a (k+1) := by
  cases k with
  | zero => rfl
  | succ k => exact head_eq_a k

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a367750.R2.lean#L69-L89 (via LTS Wiki)
lemma mem_terms_iff {k x : ℕ} : x ∈ terms k ↔ ∃ j, 1 ≤ j ∧ j ≤ k+2 ∧ a j = x := by
  induction k with
  | zero =>
    constructor
    · intro h
      have hh : x=2 ∨ x=1 := by simpa [terms] using h
      rcases hh with rfl | rfl
      · exact ⟨2, by decide, by decide, rfl⟩
      · exact ⟨1, by decide, by decide, rfl⟩
    · rintro ⟨j,hj,hj',h⟩
      interval_cases j <;> subst x <;> decide
  | succ k ih =>
    rw [terms, List.mem_cons, ih, ← next_eq_a]
    constructor
    · rintro (rfl | ⟨j,hj,hk,h⟩)
      · exact ⟨k+3,by omega,by omega,rfl⟩
      · exact ⟨j,hj,by omega,h⟩
    · rintro ⟨j,hj,hk,h⟩
      by_cases he : j = k+3
      · subst j; exact Or.inl h.symm
      · exact Or.inr ⟨j,hj,by omega,h⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a367750.R2.lean#L91-L95 (via LTS Wiki)
lemma lnm_composite {l : List ℕ} {p : ℕ} (hp : p.Prime) (hm : p ∈ l) : ¬ (lnm l p).Prime := by
  intro h
  have hx := least_novel_spec l hp.pos
  have he := (Nat.prime_dvd_prime_iff_eq hp h).mp hx.2.1
  exact hx.2.2 (he ▸ hm)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a367750.R2.lean#L97-L101 (via LTS Wiki)
lemma forced_composite {p m : ℕ} (hp : p.Prime) (hm : 0 < m) (hd : p ∣ m) : ¬ (p*m).Prime := by
  have hl := (hp.two_le).trans (Nat.le_of_dvd hm hd)
  intro h
  have he := (Nat.prime_dvd_prime_iff_eq hp h).mp (dvd_mul_right _ _)
  nlinarith [Nat.mul_le_mul_left p hl, hp.two_le]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a367750.R2.lean#L103-L127 (via LTS Wiki)
lemma local_transition {l : List ℕ} {i j : ℕ}
    (hi' : l.tail.headD 0 = i) (hj' : l.headD 0 = j) (hi : 0 < i) (hj : 0 < j)
    (hmi : i ∈ l) (hmj : j ∈ l) (hadj : ¬(i.Prime ∧ j.Prime)) :
    0 < next l ∧ ((next l).Prime → ¬ j.Prime ∧ ¬ (next l) ∣ j) := by
  simp only [next,hi',hj']
  by_cases hpi : i.Prime
  · have hpj : ¬j.Prime := fun h => hadj ⟨hpi,h⟩
    simp only [hpi,hpj,not_false_eq_true,and_self,if_true]
    by_cases hd : i ∣ j
    · simp [hd,Nat.mul_pos hi hj,forced_composite hpi hj hd]
    · simp [hd,(least_novel_spec l hpi.pos).1,lnm_composite hpi hmi]
  · by_cases hpj : j.Prime
    · simp only [hpi,hpj,false_and,if_false,not_false_eq_true,and_self,if_true]
      by_cases hd : j ∣ i
      · have hc : ¬ (i*j).Prime := by simpa only [Nat.mul_comm] using (forced_composite hpj hi hd)
        simp [hd,hc,hi,hj]
      · simp [hd,(least_novel_spec l hpj.pos).1,lnm_composite hpj hmj]
    · simp only [hpi,hpj,false_and,if_false]
      let q := sInf {q : ℕ | q.Prime ∧ ¬q ∣ i*j}
      change 0 < lnm l q ∧ ((lnm l q).Prime → ¬False ∧ ¬lnm l q ∣ j)
      have hq := fresh_prime_spec hi hj
      have hf := least_novel_spec l hq.1.pos
      refine ⟨hf.1,fun _ => ⟨by simp,?_⟩⟩
      intro hd
      exact hq.2 (dvd_mul_of_dvd_right (hf.2.1.trans hd) i)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a367750.R2.lean#L129-L145 (via LTS Wiki)
lemma list_state (k : ℕ) : (∀ x ∈ terms k, 0 < x) ∧
    (((terms k).headD 0).Prime → ¬((terms k).tail.headD 0).Prime ∧ ¬((terms k).headD 0) ∣ ((terms k).tail.headD 0)) := by
  induction k with
  | zero =>
    constructor
    · simp [terms]
    · decide
  | succ k ih =>
    have hmj : (terms k).headD 0 ∈ terms k := by rw [head_eq_a]; exact mem_terms_iff.mpr ⟨k+2,by omega,by omega,rfl⟩
    have hmi : (terms k).tail.headD 0 ∈ terms k := by rw [tail_head_eq_a]; exact mem_terms_iff.mpr ⟨k+1,by omega,by omega,rfl⟩
    have hnew := local_transition (l := terms k) rfl rfl (ih.1 _ hmi) (ih.1 _ hmj) hmi hmj (fun h => (ih.2 h.2).1 h.1)
    constructor
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hnew.1
      · exact ih.1 _ hx
    · exact hnew.2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a367750.R2.lean#L147-L148 (via LTS Wiki)
lemma a_pos {j : ℕ} (hj : 1 ≤ j) : 0 < a j :=
  (list_state j).1 _ (mem_terms_iff.mpr ⟨j,hj,by omega,rfl⟩)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a367750.R2.lean#L150-L152 (via LTS Wiki)
lemma prime_guard (k : ℕ) (h : (a (k+2)).Prime) :
    ¬ (a (k+1)).Prime ∧ ¬ a (k+2) ∣ a (k+1) := by
  simpa only [head_eq_a,tail_head_eq_a] using (list_state k).2 (by simpa only [head_eq_a] using h)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a367750.R2.lean#L154-L161 (via LTS Wiki)
lemma recurrence (k : ℕ) : a (k+3) =
    let i := a (k+1)
    let j := a (k+2)
    if i.Prime ∧ ¬j.Prime then (if i ∣ j then i*j else lnm (terms k) i)
    else if j.Prime ∧ ¬i.Prime then (if j ∣ i then i*j else lnm (terms k) j)
    else lnm (terms k) (sInf {q : ℕ | q.Prime ∧ ¬ q ∣ i*j}) := by
  rw [next_eq_a]
  simp only [next,head_eq_a,tail_head_eq_a]

/-- A prime output is new and is the least prime missing from the product. -/
lemma prime_birth (k : ℕ) (h : (a (k+3)).Prime) :
    ¬ (a (k+1)).Prime ∧ ¬ (a (k+2)).Prime ∧ a (k+3) ∉ terms k ∧
    ∀ r : ℕ, r.Prime → r < a (k+3) → r ∣ a (k+1) * a (k+2) := by
  have hj : ¬ (a (k+2)).Prime := (prime_guard (k+1) h).1
  have hi : ¬ (a (k+1)).Prime := by
    intro hi
    have hm : a (k+1) ∈ terms k := mem_terms_iff.mpr ⟨k+1, by omega, by omega, rfl⟩
    rw [recurrence] at h
    by_cases hd : a (k+1) ∣ a (k+2)
    · exact forced_composite hi (a_pos (by omega)) hd (by simpa [hi,hj,hd] using h)
    · exact lnm_composite hi hm (by simpa [hi,hj,hd] using h)
  let S := {r : ℕ | r.Prime ∧ ¬ r ∣ a (k+1) * a (k+2)}
  have hp : (sInf S).Prime :=
    (fresh_prime_spec (a_pos (j:=k+1) (by omega)) (a_pos (j:=k+2) (by omega))).1
  have eq : a (k+3) = lnm (terms k) (sInf S) := by
    rw [recurrence]
    simp [hi,hj,S]
  obtain ⟨_,hd,hn⟩ := least_novel_spec (terms k) hp.pos
  have he : sInf S = a (k+3) := (Nat.prime_dvd_prime_iff_eq hp h).mp (eq.symm ▸ hd)
  refine ⟨hi,hj,eq.symm ▸ hn,?_⟩
  intro r hr hlt
  by_contra hmiss
  exact (not_le_of_gt hlt) (he ▸ (Nat.sInf_le (s:=S) (m:=r) ⟨hr,hmiss⟩))

/-- An initial segment of prime values stays an initial segment. -/
lemma initial_segment (left : H1) (right : H2) (k : ℕ) :
    ∀ q ∈ terms k, Nat.Prime q → ∀ r : ℕ, r.Prime → r < q → r ∈ terms k := by
  induction k with
  | zero =>
    intro q hq _ r hr hlt
    have h : q = 2 ∨ q = 1 := by simpa [terms] using hq
    have := hr.two_le
    omega
  | succ k ih =>
    rw [terms, ← next_eq_a]
    intro q hq hprime r hr hlt
    rcases List.mem_cons.mp hq with heq | hold
    · subst q
      apply List.mem_cons_of_mem
      by_contra absent
      obtain ⟨hi,hj,_,cover⟩ := prime_birth k hprime
      let S := {p : ℕ | p.Prime ∧ p ∉ terms k}
      have hne : S.Nonempty := ⟨r,hr,absent⟩
      let p := sInf S
      obtain ⟨hp,missing⟩ : p.Prime ∧ p ∉ terms k := Nat.sInf_mem hne
      have ple : p ≤ r := Nat.sInf_le (s:=S) ⟨hr,absent⟩
      have seg : ∀ t : ℕ, t.Prime → (t ∈ terms k ↔ t < p) := by
        intro t ht
        constructor
        · intro mem
          rcases lt_trichotomy t p with h | h | h
          · exact h
          · exact (missing (h ▸ mem)).elim
          · exact (missing (ih t mem ht p hp h)).elim
        · intro lt
          by_contra hm
          exact (Nat.notMem_of_lt_sInf (s:=S) lt) ⟨ht,hm⟩
      have small : ∀ t : ℕ, t.Prime → t < p → t ∣ a (k+1) * a (k+2) :=
        fun t ht h => cover t ht (by omega)
      have hleft := left k p hp seg hi hj small
      have hright := right k p hp seg hi hj small hleft
      exact (hp.dvd_mul.mp (cover p hp (by omega))).elim hleft hright
    · exact List.mem_cons_of_mem _ (ih q hold hprime r hr hlt)

theorem main : H1 → H2 → OMA.R_oeis_a367750_R1.H3 := by
  intro left right n m hn hnm hpn hpm
  have hn2 : 2 ≤ n := by
    by_contra! hl
    rw [show n = 1 by omega,a_one] at hpn
    exact Nat.not_prime_one hpn
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k+3 := ⟨m-3, by omega⟩
  have mem : a n ∈ terms k := mem_terms_iff.mpr ⟨n,hn,by omega,rfl⟩
  have fresh := (prime_birth k hpm).2.2.1
  rcases lt_trichotomy (a n) (a (k+3)) with h | h | h
  · exact h
  · exact (fresh (h ▸ mem)).elim
  · exact (fresh (initial_segment left right k _ mem hpn _ hpm h)).elim

end OMA.R_oeis_a367750_R1_H3_R2
