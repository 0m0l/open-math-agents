import OMAReductions.R_oeis_a117339_R2

/-! The weighted sum of the two current terms is a decreasing measure. Its two
weights depend on the residues modulo six and are packed into one numeral. -/
section
open OMA.S_oeis_a117339 OMA.R_oeis_a117339_R2

def weight (i j : Fin 6) :=
  let k := 138848424460324628307320756693333204624066621027356281992213436520473461285559007035201138287491 / 464^(6*i.val+j.val) % 464
  (k/29, k%29)

def res (a : ℕ) : Fin 6 := ⟨a%6,by omega⟩

def score (a b : ℕ) :=
  let w := weight (res a) (res b)
  w.1*a+w.2*b

abbrev fits (v w : ℕ×ℕ) (d : ℕ) := w.2 ≤ d*v.1 ∧ d*w.1+w.2 < d*v.2

lemma table : ∀ i j t s : Fin 6,
    (i+j=t → t.val%4=1 → fits (weight i j) (weight j t) 1) ∧
    (i+j=s*t → s.val%4=1 → fits (weight i j) (weight j t) 11) ∧
    (weight i j).1 ≤ 28 ∧ (weight i j).2 ≤ 28 := by
  decide

lemma box {v w : ℕ×ℕ} {a b c d : ℕ} (hb : 0<b) (h : fits v w d) (hc : d*c ≤ a+b) :
    w.1*b+w.2*c < v.1*a+v.2*b :=
  Nat.lt_of_mul_lt_mul_left (a := d) (by nlinarith [Nat.mul_le_mul_left w.2 hc, Nat.mul_le_mul_right a h.1, Nat.mul_lt_mul_of_pos_right h.2 hb])

lemma primeRes {p : ℕ} (hp : p.Prime) (h : 7<p) : p%6%4=1 := by
  have := hp.eq_one_or_self_of_dvd 2
  have := hp.eq_one_or_self_of_dvd 3
  omega

lemma descent {a b p : ℕ} (hb : 0<b) (hp : p ∈ (a+b).primeFactorsList) (big : 7<p) :
    0<reduceSum (a+b) ∧ score b (reduceSum (a+b)) < score a b := by
  have := Nat.le_of_mem_primeFactorsList hp
  unfold reduceSum
  split_ifs with h
  · exact ⟨by omega, box hb ((table _ _ (res (a+b)) 0).1 (Fin.ext (Nat.add_mod a b 6).symm) (primeRes h (by omega))) (by omega)⟩
  have ne := List.ne_nil_of_mem hp
  have hq := (Nat.primeFactorsList_sorted _).pairwise.rel_getLast hp
  have mq := List.getLast_mem ne
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast ne, Option.getD_some]
  generalize (a+b).primeFactorsList.getLast ne = q at *
  obtain ⟨pq, ⟨c, e⟩, -⟩ := Nat.mem_primeFactorsList'.1 mq
  have := primeRes pq (by omega)
  rw [e, Nat.mul_div_cancel_left c pq.pos]
  exact ⟨Nat.pos_of_ne_zero (by rintro rfl; omega), box hb ((table _ _ (res c) (res q)).2.1 (Fin.ext ((Nat.add_mod a b 6).symm.trans (e ▸ Nat.mul_mod q c 6))) this) (e ▸ Nat.mul_le_mul_right c (by omega))⟩

lemma reach (a b : ℕ) (ha : 0<a) (hb : 0<b) :
    ∃ i ≤ score a b, 0<term a b i ∧ 0<term a b (i+1) ∧ ∀ p ∈ (term a b i+term a b (i+1)).primeFactorsList, p≤7 := by
  by_cases h : ∀ p ∈ (a+b).primeFactorsList, p≤7
  · exact ⟨0, by omega, ha, hb, h⟩
  push Not at h
  obtain ⟨p, hp, big⟩ := h
  obtain ⟨hc, lt⟩ := descent hb hp big
  obtain ⟨i, hi, hx⟩ := reach b _ hb hc
  exact ⟨1+i, by omega, by rw [Nat.add_assoc, ← shift a b 1 i, ← shift a b 1 (i+1)]; exact hx⟩
termination_by score a b

theorem OMA.solution : OMA.R_oeis_a117339_R2.H1 := by
  intro a b ha hb
  obtain ⟨i,hi,rest⟩ := reach a b ha hb
  have L := (table (res a) (res b) 0 0).2.2
  have := Nat.mul_le_mul L.1 (le_max_left a b)
  have := Nat.mul_le_mul L.2 (le_max_right a b)
  simp only [score] at hi
  exact ⟨i, by omega, rest⟩

end
