import OMAStatements.S_oeis_a374908

open OMA.S_oeis_a374908

private def raw (n : ℕ) := ((Nat.digits 10 n).map digitSegments).sum
private abbrev score := sevenSegmentTotal
private def close (u v : ℕ) := u ≤ v+4 ∧ v ≤ u+4

private lemma consRaw {n : ℕ} (hn : n ≠ 0) :
    raw n = digitSegments (n%10) + raw (n/10) := by
  unfold raw
  rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hn]
  simp

-- A carry across a 9 replaces six segments by six, so it propagates the same bound.
private lemma unit (n : ℕ) : close (raw n) (raw (n+1)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · unfold close
      decide
    rw [consRaw hn, consRaw (Nat.succ_ne_zero n)]
    by_cases hd : n%10=9
    · rw [hd, show (n+1)%10=0 by omega, show (n+1)/10=n/10+1 by omega]
      have h := ih (n/10) (by omega)
      change close (6+_) (6+_)
      unfold close at *
      omega
    · rw [show (n+1)%10=n%10+1 by omega, show (n+1)/10=n/10 by omega]
      have h : close (digitSegments (n%10)) (digitSegments (n%10+1)) := by
        have : n%10 ≤ 8 := by omega
        unfold close
        interval_cases e : n%10 <;> decide
      unfold close at *
      omega

private lemma power (n j : ℕ) (hj : 10^j ≤ n) :
    close (score n) (score (n+10^j)) := by
  have h (n j : ℕ) (hj : 10^j ≤ n) : close (raw n) (raw (n+10^j)) := by
    induction j generalizing n with
    | zero => simpa using unit n
    | succ j ih =>
      rw [pow_succ] at *
      have : 0 < 10^j := by positivity
      rw [consRaw (by omega : n ≠ 0), consRaw (by omega : n+10^j*10 ≠ 0)]
      simp only [Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ (by decide : 0<10)]
      have h := ih (n/10) (by omega)
      unfold close at *
      omega
  have : 0 < 10^j := by positivity
  simpa [score, sevenSegmentTotal, raw, show n ≠ 0 by omega, show n+10^j ≠ 0 by omega] using h n j hj

private lemma blocks (y k : ℕ) (hy : 10 ≤ y) :
    score y ≤ score (y+10*k)+4*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := (power (y+10*k) 1 (by simp; omega)).1
    simp only [pow_one] at h
    rw [Nat.mul_succ, ← Nat.add_assoc]
    omega

-- Equal last digits force the distance to the barrier to be a multiple of ten.
-- Moving down one ten can increase the score by at most four.
private lemma step (x y k : ℕ) (hx : 10^(k+1) ≤ x) (hy : 10 ≤ y)
    (hs : y ≤ x+10^(k+1)) (ha : x%10=y%10)
    (hb : (x+score x)%10=(y+score y)%10) :
    y+score y ≤ x+score x+10^(k+1) := by
  have h := (power x (k+1) hx).2
  rw [pow_succ] at *
  have h' := blocks y ((x+10^k*10-y)/10) hy
  rw [show y+10*((x+10^k*10-y)/10)=x+10^k*10 by omega] at h'
  omega

private lemma bounds (l : List ℕ) (hl : ∀ z ∈ l, z < 10) :
    l.length ≤ (l.map digitSegments).sum ∧ (l.map digitSegments).sum ≤ 7*l.length := by
  induction l with
  | nil => simp
  | cons z l ih =>
    simp only [List.forall_mem_cons] at hl
    have h := ih hl.2
    have hz : 1 ≤ digitSegments z ∧ digitSegments z ≤ 7 := by
      have := hl.1
      interval_cases z <;> decide
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

private lemma digitsBound (x : ℕ) (hx : x ≠ 0) :
    (Nat.digits 10 x).length ≤ score x ∧ score x ≤ 7*(Nat.digits 10 x).length := by
  simpa [score, sevenSegmentTotal, hx] using bounds (Nat.digits 10 x) (fun _ h => Nat.digits_lt_base (by decide) h)

private lemma monoA : StrictMono a := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [a, Nat.lt_add_right_iff_pos]
  rcases eq_or_ne (a n) 0 with h | h
  · rw [h]; decide
  · exact lt_of_lt_of_le (List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr h)) (digitsBound _ h).1

private lemma room (k : ℕ) (hk : 3 ≤ k) : 7*k*(k+2) ≤ 10^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ]; nlinarith only [ih, hk, Nat.zero_le (k*k)]

-- Far enough along the sequence, p successive increments fit within one leading decimal place.
private lemma start (N p : ℕ) :
    ∃ i k, N ≤ i ∧ 0 < k ∧ 10^k ≤ a i ∧ a (i+p) ≤ a i+10^k := by
  let i := N+10^(p+3)
  let k := Nat.log 10 (a i)
  have hi : 10^(p+3) ≤ a i := (Nat.le_add_left _ N).trans (monoA.id_le i)
  have hk : p+3 ≤ k := Nat.le_log_of_pow_le (by decide) hi
  have hlog : a i < 10^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hroom : 7*p*(k+2) ≤ 10^k := le_trans (by gcongr; omega) (room k (by omega))
  have walk (j : ℕ) (hj : j ≤ p) : a (i+j) ≤ a i+7*j*(k+2) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h := ih (by omega)
      have hd : 7*j*(k+2) ≤ 7*p*(k+2) := by gcongr; omega
      have hx : a (i+j) < 10^(k+2) := by
        rw [pow_succ,pow_succ]
        rw [pow_succ] at hlog
        omega
      have hp : 0 < 10^(p+3) := by positivity
      have hm := monoA.monotone (Nat.le_add_right i j)
      have hs := (digitsBound _ (by omega : a (i+j) ≠ 0)).2
      have hl := (Nat.digits_length_le_iff (by decide : 1<10) _).mpr hx
      rw [Nat.add_succ, a]
      change a (i+j)+score _ ≤ _
      nlinarith only [h, hs, hl]
  refine ⟨i,k,Nat.le_add_right _ _,by omega,Nat.pow_log_le_self _ ?_,(walk p le_rfl).trans (Nat.add_le_add_left hroom _)⟩
  have : 0 < 10^(p+3) := by positivity
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a374908.main := by
  rintro ⟨N,p,hp,per⟩
  obtain ⟨i,k,hi,hk,hs,hb⟩ := start N p
  cases k with
  | zero => omega
  | succ k =>
    let T := 10^(k+1)
    have ht : 10 ≤ T := by
      dsimp [T]; rw [pow_succ]
      have : 0 < 10^k := by positivity
      omega
    -- Periodicity keeps the gap bounded by T at every later index.
    have bound (t : ℕ) : a (i+t+p) ≤ a (i+t)+T := by
      induction t with
      | zero => simpa using hb
      | succ t ih =>
        have hx := hs.trans (monoA.monotone (Nat.le_add_right i t))
        have hy := ht.trans (hx.trans (monoA.monotone (Nat.le_add_right (i+t) p)))
        have h := per (i+t+1) (by omega)
        rw [show i+t+1+p=i+t+p+1 by omega] at h
        rw [show i+(t+1)+p=i+t+p+1 by omega]
        exact step _ _ k hx hy ih (per (i+t) (by omega)).symm h.symm
    -- Eventually a single increment needs more than T segments.
    let n := i+10^T
    have hn : 10^T ≤ a n := (Nat.le_add_left _ i).trans (monoA.id_le n)
    have hd : T < (Nat.digits 10 (a n)).length := by
      by_contra! h
      exact hn.not_gt ((Nat.digits_length_le_iff (by decide : 1<10) _).mp h)
    have hz : 0 < 10^T := by positivity
    have hs' := (digitsBound (a n) (by omega)).1
    have he := monoA.monotone (by omega : n+1 ≤ n+p)
    change a n + score (a n) ≤ a (n+p) at he
    have hh : a (n+p) ≤ a n+T := bound (10^T)
    omega
