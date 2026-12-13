import OMAReductions.R_oeis_a117150_R1

-- Credit: @GearoidDC
open OMA.S_oeis_a117150

private noncomputable def gap (l : List ℕ) := sInf {m : ℕ | 0 < m ∧ m ∉ l}

private lemma spec (l : List ℕ) : 0 < gap l ∧ gap l ∉ l := by
  apply Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ m ∉ l})
  have bound : ∃ b : ℕ, ∀ x ∈ l, x ≤ b := by
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons a l ih =>
      obtain ⟨b,h⟩ := ih
      refine ⟨a+b, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl|hh
      · omega
      · have := h x hh; omega
  obtain ⟨b,h⟩ := bound
  exact ⟨b+1, Nat.succ_pos _, fun hm => (Nat.not_succ_le_self b) (h _ hm)⟩

private lemma low {l : List ℕ} {x : ℕ} (hx : 0 < x) (h : x ∉ l) : gap l ≤ x :=
  Nat.sInf_le (s := {m : ℕ | 0 < m ∧ m ∉ l}) ⟨hx,h⟩

private lemma grow (l : List ℕ) (x : ℕ) :
    gap l ≤ gap (l ++ [x]) ∧ gap (l ++ [x]) ≠ x := by
  obtain ⟨hp,hn⟩ := spec (l ++ [x])
  simp only [List.mem_append, List.mem_singleton, not_or] at hn
  exact ⟨low hp hn.1, hn.2⟩

private lemma sizeB (n : ℕ) : (build n).length = n+1 := by
  induction n with
  | zero => simp [build]
  | succ n ih => rw [build,step]; split <;> simp [ih]

private lemma appendB (n : ℕ) :
    build (n+1) = build n ++ [A094077 (n+2)] := by
  change build (n+1) = build n ++ [(build (n+1)).getLastD 0]
  rw [build,step]
  split <;> simp

private lemma rule (n : ℕ) :
    A094077 (n+2) = if n%2 = 0 then A094077 (n+1) + (n+2) else gap (build n) := by
  change (build (n+1)).getLastD 0 = if n%2 = 0 then (build n).getLastD 0 + (n+2) else gap (build n)
  rw [build,step,sizeB,show n+1+1 = n+2 by omega, show (n+2)%2 = n%2 by omega]
  split <;> simp [gap]

-- In the odd phase the last entry was the previous gap. In the even
-- phase the next gap bounds the base of every earlier even insertion.
private lemma inv (n : ℕ) :
    (∀ x ∈ build n, x ≤ gap (build n) + n + 1) ∧
    (n % 2 = 0 → A094077 (n+1) < gap (build n) ∧
      ∀ x ∈ build n, x ≤ A094077 (n+1) + n + 1) ∧
    n / 2 + 1 < gap (build n) := by
  induction n with
  | zero =>
    have h := spec (build 0)
    have h1 : gap (build 0) ≠ 1 := fun e => h.2 (by rw [e]; simp [build])
    have a : A094077 (0+1) = 1 := by simp [A094077,build]
    have small : ∀ x ∈ build 0, x = 1 := by simp [build]
    refine ⟨fun x hx => ?_, fun _ => ⟨by omega, fun x hx => ?_⟩, by omega⟩ <;>
      have := small x hx <;> omega
  | succ n ih =>
    have g := grow (build n) (A094077 (n+2))
    rw [← appendB] at g
    have r := rule n
    have m : ∀ x ∈ build (n+1), x ∈ build n ∨ x = A094077 (n+2) := by
      rw [appendB]; simp
    refine ⟨fun x hx => ?_, fun he => ?_, ?_⟩
    · rcases m x hx with h|h
      · have := ih.1 x h; omega
      · split at r
        · have := ih.2.1 (by omega); omega
        · omega
    · rw [show n+1+1 = n+2 by omega]
      rw [if_neg (by omega)] at r
      refine ⟨by omega, fun x hx => ?_⟩
      rcases m x hx with h|h
      · have := ih.1 x h; omega
      · omega
    · split at r <;> omega

private lemma fresh (n : ℕ) : A094077 (n+2) ∉ build n := by
  intro h
  have r := rule n
  split at r
  · have := (inv n).2.1 (by omega) |>.2 _ h
    omega
  · rw [r] at h
    exact (spec _).2 h

private lemma memB (n x : ℕ) :
    x ∈ build n ↔ ∃ j : ℕ, j ≤ n ∧ A094077 (j+1) = x := by
  induction n with
  | zero => simp [build,A094077,eq_comm]
  | succ n ih =>
    rw [appendB, List.mem_append,List.mem_singleton,ih]
    constructor
    · rintro (⟨j,h,e⟩|e)
      · exact ⟨j,by omega,e⟩
      · exact ⟨n+1,le_rfl,e.symm⟩
    · rintro ⟨j,h,e⟩
      rcases Nat.eq_or_lt_of_le h with rfl|hlt
      · exact Or.inr e.symm
      · exact Or.inl ⟨j,by omega,e⟩

private lemma sep {i j : ℕ} (h : i < j) : A094077 (i+1) ≠ A094077 (j+1) := by
  cases j with
  | zero => omega
  | succ j => exact fun e => fresh j ((memB _ _).mpr ⟨i,by omega,e⟩)

theorem OMA.solution : OMA.R_oeis_a117150_R1.H1 := by
  refine ⟨?_,?_,?_⟩
  · rintro (_|_|n) hx
    · exact False.elim (Nat.lt_irrefl 0 hx)
    · change 0 < A094077 1
      simp [A094077,build]
    · change 0 < A094077 (n+2)
      rw [rule]; split
      · omega
      · exact (spec _).1
  · intro i hi j hj e
    change 0 < i at hi
    change 0 < j at hj
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    rcases lt_trichotomy i j with h|h|h
    · exact (sep h e).elim
    · rw [h]
    · exact (sep h e.symm).elim
  · intro x hx
    have hm : x ∈ build (2*x) := by
      by_contra hn
      have := low hx hn
      have := (inv (2*x)).2.2
      omega
    obtain ⟨j,_,e⟩ := (memB _ _).mp hm
    exact ⟨j+1,Nat.succ_pos _,e⟩
