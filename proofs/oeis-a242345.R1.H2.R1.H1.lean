import OMAReductions.R_oeis_a242345_R1_H2_R1

-- Credit: @vavo

open OMA.S_oeis_a242345

private def rows : List (ℕ × List ℕ) :=
  [ (0,[]), (0,[]), (31,[2, 7, 11, 13]), (0,[]), (0,[]), (0,[]), (0,[]), (0,[]),
    (0,[]), (0,[]), (11,[2, 3, 5, 67]), (0,[]), (0,[]), (0,[]), (0,[]), (0,[]),
    (19,[2, 2, 2, 2, 2, 3, 3, 7]), (0,[]), (0,[]), (0,[]), (0,[]), (0,[]), (0,[]), (0,[]),
    (0,[]), (0,[]), (2,[2, 1013]), (0,[]), (2,[2, 2, 3, 13, 13]), (0,[]), (0,[]), (0,[]),
    (0,[]), (0,[]), (0,[]), (0,[]), (0,[]), (0,[]), (11,[2, 1019]), (0,[]),
    (0,[]), (0,[]), (0,[]), (0,[]), (0,[]), (0,[]), (0,[]), (0,[]),
    (0,[]), (0,[]), (0,[]), (0,[]), (2,[2, 2, 3, 3, 3, 19]), (0,[]), (0,[]), (0,[]),
    (0,[]), (0,[]), (0,[]), (0,[]), (0,[]), (0,[]), (17,[2, 1031]), (0,[]),
    (0,[]), (0,[]), (0,[]), (0,[]), (2,[2, 2, 11, 47]), (0,[]), (0,[]), (0,[]),
    (0,[]), (0,[]), (0,[]), (0,[]), (0,[]), (0,[]), (0,[]), (0,[]),
    (17,[2, 2, 2, 2, 2, 5, 13]), (0,[]), (2,[2, 3, 347]), (0,[]), (0,[]), (0,[]), (13,[2, 7, 149]), (0,[]),
    (59,[2, 2, 2, 3, 3, 29]), (0,[]), (0,[]), (0,[]), (0,[]), (0,[]), (0,[]), (0,[]),
    (0,[]), (0,[]), (2,[2, 1049]), (0,[]), (0,[]), (0,[]), (0,[]), (0,[]),
    (0,[]), (0,[]), (0,[]), (0,[]), (0,[]), (0,[]), (13,[2, 5, 211]), (0,[]),
    (47,[2, 2, 2, 2, 2, 2, 3, 11]), (0,[]), (0,[]), (0,[]), (0,[]), (0,[]), (0,[]), (0,[]),
    (0,[]), (0,[]), (0,[]), (0,[]), (0,[]), (0,[]), (0,[]), (0,[]),
    (29,[2, 2, 2, 2, 7, 19]), (0,[]), (2,[2, 3, 5, 71]), (0,[]), (0,[]), (0,[]), (0,[]), (0,[]),
    (43,[2, 2, 2, 3, 89]), (0,[]), (0,[]), (0,[]), (2,[2, 2, 5, 107]), (0,[]), (3,[2, 3, 3, 7, 17]), (0,[]),
    (0,[]), (0,[]), (0,[]), (0,[]), (0,[]), (0,[]), (0,[]), (0,[]),
    (3,[2, 2, 2, 269]), (0,[]), (0,[]), (0,[]), (0,[]), (0,[]), (0,[]), (0,[]),
    (23,[2, 2, 2, 2, 3, 3, 3, 5]), (0,[]), (0,[]), (0,[]), (0,[]), (0,[]), (0,[]), (0,[]),
    (0,[]), (0,[]), (0,[]), (0,[]), (0,[]), (0,[]), (0,[]), (0,[]),
    (0,[]), (0,[]), (137,[2, 3, 3, 11, 11]), (0,[]), (0,[]), (0,[]), (0,[]), (0,[]),
    (0,[]), (0,[]), (0,[]), (0,[]), (0,[]), (0,[]), (0,[]), (0,[]),
    (0,[]), (0,[]), (0,[]), (0,[]), (0,[]), (0,[]), (0,[]), (0,[]),
    (0,[]), (0,[]), (37,[2, 3, 367]), (0,[]), (0,[]), (0,[]), (17,[2, 1103]), (0,[]),
    (0,[]), (0,[]), (0,[]), (0,[]), (2,[2, 2, 7, 79]), (0,[]), (0,[]), (0,[]),
    (0,[]), (0,[]), (0,[]), (0,[]), (2,[2, 2, 3, 5, 37]), (0,[]), (0,[]), (0,[]),
    (0,[]), (0,[]), (0,[]), (0,[]), (0,[]), (0,[]), (0,[]), (0,[]),
    (0,[]), (0,[]), (0,[]), (0,[]), (2,[2, 2, 13, 43]), (0,[]), (71,[2, 3, 373]), (0,[]),
    (0,[]), (0,[]), (2,[2, 19, 59]), (0,[]), (0,[]), (0,[]), (0,[]), (0,[]),
    (0,[]), (0,[]), (43,[2, 3, 3, 5, 5, 5]), (0,[]), (0,[]), (0,[]), (0,[]), (0,[]),
    (0,[]), (0,[]), (0,[]), (0,[]), (0,[]), (0,[]), (0,[]), (0,[]),
    (0,[]), (0,[]), (2,[2, 11, 103]), (0,[]), (2,[2, 2, 3, 3, 3, 3, 7]), (0,[]), (0,[]), (0,[]),
    (3,[2, 2, 2, 2, 2, 71]), (0,[]), (0,[]), (0,[]), (0,[]), (0,[]), (0,[]), (0,[]),
    (179,[2, 2, 2, 3, 5, 19]), (0,[]), (0,[]), (0,[]), (0,[]), (0,[]), (59,[2, 3, 3, 127]), (0,[]),
    (0,[]), (0,[]), (0,[]), (0,[]), (2,[2, 2, 3, 191]), (0,[]), (0,[]), (0,[]),
    (23,[2, 2, 2, 7, 41]), (0,[]), (0,[]), (0,[]) ]

private theorem factor_mem (ds : List ℕ) (q : ℕ) (hq : q.Prime)
    (hd : q ∣ ds.prod) (hp : ∀ d ∈ ds, Nat.Prime d) : q ∈ ds := by
  induction ds with
  | nil => exact (hq.ne_one (Nat.dvd_one.mp hd)).elim
  | cons a l ih =>
    rw [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hq
        (hp a (by simp))).mp h))
    · exact List.mem_cons.mpr (.inr (ih h fun d hm => hp d (by simp [hm])))

private def full (p g : ℕ) (ds : List ℕ) : Bool :=
  decide ((g % p)^(p-1) % p = 1 % p) &&
    ds.all (fun d => decide ((g % p)^((p-1)/d) % p ≠ 1 % p))

private theorem full_sound {p g : ℕ} {ds : List ℕ} (hl : 1 < p)
    (he : ds.prod = p-1) (hp : ∀ d ∈ ds, Nat.Prime d)
    (h : full p g ds = true) : IsPrimitiveRootMod g p := by
  have eq (k : ℕ) : (g : ZMod p)^k = 1 ↔ (g % p)^k % p = 1 % p := by
    rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff']
    rw [Nat.pow_mod g]
  simp only [full, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  apply orderOf_eq_of_pow_and_pow_div_prime (by omega) ((eq _).mpr h.1)
  intro q hq hd
  exact fun hx => h.2 q (factor_mem ds q hq (he.symm ▸ hd) hp) ((eq _).mp hx)

private def valid (i : ℕ) : Bool :=
  let p := 2001+i
  let (q,ds) := rows.getD i (0,[])
  decide (Nat.gcd p (Nat.factorial 48) ≠ 1) || (decide (q.Prime ∧ q < p ∧ ds.prod = p-1) &&
    ds.all (fun d => decide d.Prime) && full p q ds && full p (2^q-q) ds)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem checked : (List.range 300).all valid = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a242345_R1_H2_R1.H1 := by
  intro p hp lo hi
  obtain ⟨i,hi',rfl⟩ : ∃ i : ℕ, i < 300 ∧ p = 2001+i :=
    ⟨p-2001,by omega,by omega⟩
  have h := List.all_eq_true.mp checked i (List.mem_range.mpr hi')
  unfold valid at h
  generalize rows.getD i (0,[]) = z at h
  obtain ⟨q,ds⟩ := z
  have hc : Nat.gcd (2001+i) (Nat.factorial 48) = 1 :=
    hp.coprime_iff_not_dvd.mpr (fun hd => by have := hp.dvd_factorial.mp hd; omega)
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, hc, ne_eq, not_true_eq_false, false_or] at h
  obtain ⟨⟨⟨⟨hq,lt,he⟩,hd⟩,h₁⟩,h₂⟩ := h
  exact ⟨q,hq,lt,full_sound (by omega) he hd h₁,full_sound (by omega) he hd h₂⟩
