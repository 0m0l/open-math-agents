import OMAStatements.S_oeis_a297443

-- Clark Kimberling's conjecture, formalized in #12895 and first proved in #16780.
-- Appending a ternary digit increases variation by at most two. Track the
-- first two possible inputs at each variation as the final digit is appended.
namespace OMA.TernaryVariation
open OMA.S_oeis_a297443

-- The base-nine repunit counts pairs of alternating ternary digits.
def rep : ℕ → ℕ
  | 0 => 0
  | j+1 => 9 * rep j + 1

-- At variations 1,2,3,4 the first words are 10,20,102,202 in base three.
-- The runners-up are 12,101,120,1021. Each block of four more variation
-- units inserts another alternating pair of digits; t = (9^j-1)/8.
def row (t : ℕ) : ℕ → ℕ × ℕ
  | 0 => (30*t+3, 42*t+5)
  | 1 => (54*t+6, 90*t+10)
  | 2 => (90*t+11, 126*t+15)
  | _ => (162*t+20, 270*t+34)

def ranks : ℕ → ℕ × ℕ
  | 0 => (1,2)
  | n+1 => row (rep (n/4)) (n%4)

private theorem block_ranks (j i : ℕ) :
    ranks (4*j+i+1) = row (rep (j+i/4)) (i%4) := by
  simp only [ranks]
  rw [show (4*j+i)/4 = j+i/4 by omega, show (4*j+i)%4=i%4 by omega]

private theorem append_digit (q r : ℕ) (hq : 0 < q) (hr : r < 3) :
    totVar (3*q+r) = totVar q + ((r-q%3)+(q%3-r)) := by
  unfold totVar
  rw [Nat.digits_def' (by decide : 1 < 3) (by omega : 0 < 3*q+r)]
  rw [show (3*q+r)%3=r by omega, show (3*q+r)/3=q by omega]
  rw [Nat.digits_def' (by decide : 1 < 3) hq, tvar]
  omega

private theorem digit (q r n v k : ℕ) (hq : 0 < q) (hr : r < 3)
    (hm : n = 3*q+r) (h : totVar q = v) (hv : k = v + ((r-q%3)+(q%3-r))) :
    totVar n = k := by rw [hm,append_digit q r hq hr,h,hv]

private theorem seeds (j : ℕ) :
    totVar (30*rep j+3) = 4*j+1 ∧ totVar (54*rep j+6) = 4*j+2 ∧
    totVar (42*rep j+5) = 4*j+1 := by
  induction j with
  | zero => decide
  | succ j ih =>
    obtain ⟨u,v,w⟩ := ih
    simp only [rep]
    have up (q k : ℕ) (hq : 0 < q) (hd : q%3=0) (h : totVar q=k) :
        totVar (9*q+6) = k+4 := by
      have e := digit q 2 (3*q+2) k (k+2) hq (by decide) rfl h (by omega)
      exact digit (3*q+2) 0 _ _ _ (by omega) (by decide) (by omega) e (by omega)
    have down (q k : ℕ) (hq : 0 < q) (hd : q%3=2) (h : totVar q=k) :
        totVar (9*q+2) = k+4 := by
      have e := digit q 0 (3*q) k (k+2) hq (by decide) (by omega) h (by omega)
      exact digit (3*q) 2 _ _ _ (by omega) (by decide) (by omega) e (by omega)
    constructor
    · convert up _ _ (by omega) (by omega) u using 1 <;> first | omega | (congr 1; omega)
    constructor
    · convert up _ _ (by omega) (by omega) v using 1 <;> first | omega | (congr 1; omega)
    · convert down _ _ (by omega) (by omega) w using 1 <;> first | omega | (congr 1; omega)

private theorem attained (n : ℕ) :
    totVar (ranks n).1 = n ∧ totVar (ranks n).2 = n ∧
    0 < (ranks n).1 ∧ (ranks n).1 < (ranks n).2 := by
  cases n with
  | zero => decide
  | succ n =>
    obtain ⟨j,i,hi,rfl⟩ : ∃ j i, i < 4 ∧ n = 4*j+i :=
      ⟨n/4,n%4,by omega,by omega⟩
    obtain ⟨u,v,w⟩ := seeds j
    have x := digit _ 2 (90*rep j+11) _ (4*j+3) (by omega) (by decide) (by omega) u (by omega)
    have y := digit _ 2 (162*rep j+20) _ (4*j+4) (by omega) (by decide) (by omega) v (by omega)
    have z := digit _ 0 (126*rep j+15) _ (4*j+3) (by omega) (by decide) (by omega) w (by omega)
    have b := digit _ 1 (90*rep j+10) _ (4*j+2) (by omega) (by decide) (by omega) u (by omega)
    have c := digit _ 1 (270*rep j+34) _ (4*j+4) (by omega) (by decide) (by omega) x (by omega)
    rw [block_ranks]
    interval_cases i <;> norm_num [row] <;> omega

-- Increasing a terminal 1 to 2 changes the variation by exactly one.
private theorem next_ne (s : ℕ) (hs : 3 ≤ s) (hd : s%3=1) : totVar (s+1) ≠ totVar s := by
  have a := append_digit (s/3) 1 (by omega) (by decide)
  have b := append_digit (s/3) 2 (by omega) (by decide)
  rw [show 3*(s/3)+1=s by omega] at a
  rw [show 3*(s/3)+2=s+1 by omega] at b
  omega

def OutsideGap (p : ℕ × ℕ) (x : ℕ) : Prop := x = p.1 ∨ p.2 ≤ x

-- An admissible prefix is either the first word or at least the runner-up.
-- The only extra boundary to rule out is its immediate successor; if the
-- runner-up ends in 1, changing it to 2 changes the variation.
private theorem transition (k q r : ℕ) (hr : r < 3) (hq : OutsideGap (ranks k) q)
    (hex : 3 ≤ (ranks k).2 → (ranks k).2%3=1 → q ≠ (ranks k).2+1)
    (hthree : k=0 → q≠3) :
    OutsideGap (ranks (k+((r-q%3)+(q%3-r)))) (3*q+r) := by
  generalize hd : q%3 = d
  have hdlt : d < 3 := by omega
  cases k with
  | zero =>
    interval_cases d <;> interval_cases r <;>
      norm_num [ranks,row,rep,OutsideGap] at hq hex hthree ⊢ <;> omega
  | succ n =>
    obtain ⟨j,i,hi,rfl⟩ : ∃ j i, i < 4 ∧ n = 4*j+i :=
      ⟨n/4,n%4,by omega,by omega⟩
    change OutsideGap (ranks (4*j+i+1+((r-d)+(d-r)))) (3*q+r)
    rw [show 4*j+i+1+((r-d)+(d-r)) = 4*j+(i+((r-d)+(d-r)))+1 by omega]
    simp only [block_ranks] at hq hex ⊢
    interval_cases i <;> interval_cases d <;> interval_cases r <;>
      norm_num [row,rep,OutsideGap] at hq hex ⊢ <;> omega

theorem gap (m : ℕ) (hm : 0 < m) : OutsideGap (ranks (totVar m)) m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h : m < 3
    · interval_cases m <;> unfold OutsideGap <;> decide
    let q := m/3
    let r := m%3
    have hq : 0 < q := by dsimp [q]; omega
    have hr : r < 3 := Nat.mod_lt _ (by decide)
    have eqm : m=3*q+r := by dsimp [q,r]; omega
    have e := transition (totVar q) q r hr (ih q (by dsimp [q]; omega) hq)
    have witness := (attained (totVar q)).2.1
    rw [eqm,append_digit q r hq hr]
    apply e
    · intro hs hd he
      exact next_ne _ hs hd (by simpa only [← he] using witness.symm)
    · intro h0 he
      exact (by decide : totVar 3 ≠ 0) (he ▸ h0)

private theorem recurrence (n : ℕ) : ((ranks (n+6)).1 : ℤ) =
    (ranks (n+5)).1 + 2*((ranks (n+4)).1 : ℤ) - 2*((ranks (n+3)).1 : ℤ) +
    3*((ranks (n+2)).1 : ℤ) - 3*((ranks (n+1)).1 : ℤ) := by
  obtain ⟨j,i,hi,rfl⟩ : ∃ j i, i < 4 ∧ n = 4*j+i := ⟨n/4,n%4,by omega,by omega⟩
  have val (s : ℕ) : ranks (4*j+i+(s+1)) = row (rep (j+(i+s)/4)) ((i+s)%4) := by
    rw [show 4*j+i+(s+1) = 4*j+(i+s)+1 by omega,block_ranks]
  simp only [val]
  interval_cases i <;> norm_num [row,rep] <;> ring

private theorem first_eq (n : ℕ) : a n = (ranks n).1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 6
    · interval_cases n <;> rfl
    obtain ⟨m,rfl⟩ : ∃ m, n=m+6 := ⟨n-6,by omega⟩
    rw [a,recurrence m]
    simp only [ih (m+5) (by omega), ih (m+4) (by omega), ih (m+3) (by omega),
      ih (m+2) (by omega), ih (m+1) (by omega)]

-- Both entries are attained, and every positive input other than the first
-- lies at or beyond the second.
theorem first_two (n : ℕ) : IsLeast {m : ℕ | 0 < m ∧ totVar m = n} (ranks n).1 ∧
    IsLeast {m : ℕ | 0 < m ∧ totVar m = n ∧ m ≠ (ranks n).1} (ranks n).2 := by
  obtain ⟨h₁,h₂,hp,hs⟩ := attained n
  constructor
  · refine ⟨⟨hp,h₁⟩,?_⟩
    rintro m ⟨hm,he⟩
    have h := gap m hm
    rw [he] at h
    rcases h with h|h <;> omega
  · refine ⟨⟨by omega,h₂,by omega⟩,?_⟩
    rintro m ⟨hm,he,hn⟩
    have h := gap m hm
    rw [he] at h
    exact h.resolve_left hn

end OMA.TernaryVariation

open OMA.TernaryVariation in
theorem OMA.solution : type_of% @OMA.S_oeis_a297443.main :=
  fun n => ⟨(ranks n).1,(first_eq n).symm,(first_two n).1⟩
