import OMAReductions.R_oeis_a007063_R1_H1_R2
import Mathlib
namespace Expulsion

def right (r : Nat) (p : Nat → Nat) (t : Nat) : Prop := r+t < p t

/-- The exact H1 recurrence, including absorption. -/
def Law (r : Nat) (p : Nat → Nat) : Prop :=
  ∀ t, p (t+1) = if p t = 0 ∨ p t = r+t then 0 else
    if p t < r+t then 2*(r+t-p t) else 2*(p t-(r+t))-1

def Period (r : Nat) (p : Nat → Nat) (L : Nat) : Prop :=
  ∀ t, right r p (t+L) ↔ right r p t

def Eventual (r : Nat) (p : Nat → Nat) : Prop :=
  ∃ L, 0<L ∧ ∃ T, ∀ t ≥ T, right r p (t+L) ↔ right r p t

structure Live (r : Nat) (p : Nat → Nat) : Prop where
  bounds : ∀ t, 0 < p t ∧ p t < 2*(r+t)
  miss : ∀ t, p t ≠ r+t
  law : Law r p

private theorem shift {r p} (h : Live r p) (T : Nat) :
    Live (r+T) (fun t => p (T+t)) := by
  constructor
  · intro t; simpa [Nat.add_assoc] using h.bounds (T+t)
  · intro t; simpa [Nat.add_assoc] using h.miss (T+t)
  · intro t; simpa [Nat.add_assoc] using h.law (T+t)

private theorem step_int {r p} (h : Live r p) (t : Nat) :
    (p (t+1) : Int) = if r+t < p t then 2*((p t : Int)-(r+t))-1
      else 2*(((r+t : Nat) : Int)-p t) := by
  have he := h.law t
  have hb := h.bounds t
  have hm := h.miss t
  split <;> rename_i br
  · simp [show p t ≠ 0 by omega, hm, show ¬ p t < r+t by omega] at he
    omega
  · simp [show p t ≠ 0 by omega, hm, show p t < r+t by omega] at he
    omega

private def mag (x : Int) := if 0≤x then x else -x

/-- For a repeated branch pattern, the signed increment over its period
    is confined to [0,2L]. Excess would expand faster than the row. -/
private theorem delta_bound (r L : Nat) (d : Nat → Int)
    (bound : ∀ t, mag (d t) ≤ 2*((r:Int)+t+L))
    (step : ∀ t, d (t+1)=2*(d t-L) ∨ d (t+1)=2*(L-d t)) :
    ∀ t, 0 ≤ d t ∧ d t ≤ 2*(L:Int) := by
  have grow (t : Nat) : 2*mag (d t)-2*(L:Int) ≤ mag (d (t+1)) := by
    rcases step t with he|he <;> rw [he] <;> unfold mag <;> split <;> split <;> omega
  have capped (t : Nat) : mag (d t) ≤ 2*(L:Int) := by
    apply Int.le_of_not_gt
    intro huge
    have one := grow t
    have two := grow (t+1)
    change 2*mag (d (t+1))-2*(L:Int) ≤ mag (d (t+2)) at two
    have fast (j : Nat) : 2*(L:Int)+4+4*j ≤ mag (d (t+2+j)) := by
      induction j with
      | zero => simp only [Nat.add_zero, Int.natCast_zero, Int.mul_zero, Int.add_zero]; omega
      | succ j ih =>
        have next := grow (t+2+j)
        rw [Nat.add_assoc (t+2) j 1] at next
        omega
    have big := fast (2*(r+t+L+5))
    have small := bound (t+2+2*(r+t+L+5))
    omega
  intro t
  have now := capped t
  have next := capped (t+1)
  rcases step t with he|he <;> rw [he] at next <;> unfold mag at now next <;>
    split at now <;> split at next <;> omega

private theorem collision (L : Nat) (pos : 0<L) (g : Nat → Nat)
    (inside : ∀ t, 0<g (t+1) ∧ g (t+1)<2*L)
    (even : ∀ t, g (t+1)%2=0) :
    ∃ i j, i<j ∧ j<L ∧ g (i+1)=g (j+1) := by
  apply Classical.byContradiction
  intro no
  let code := fun t => g (t+1)/2
  have nd : ((List.range L).map code).Nodup := by
    apply List.pairwise_map.mpr
    apply List.pairwise_lt_range.imp_of_mem
    intro i j hi hj hij eq
    have h := List.mem_range.mp hj
    have ei := even i
    have ej := even j
    change g (i+1)/2=g (j+1)/2 at eq
    exact no ⟨i,j,hij,h,by omega⟩
  have sub : (List.range L).map code ⊆ List.range' 1 (L-1) := by
    intro a ha
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp ha
    apply List.mem_range'_1.mpr
    have ev := even t
    have h := inside t
    dsimp [code]
    omega
  have impossible := nd.length_le_of_subset sub
  simp at impossible
  omega

theorem no_period (L : Nat) : ∀ r p, 0<L → Live r p → ¬ Period r p L := by
  induction L using Nat.strongRecOn with
  | ind L ih =>
    intro r p pos live per
    let d := fun t => (p (t+L):Int) - p t
    have bound (t : Nat) : mag (d t) ≤ 2*((r:Int)+t+L) := by
      have a := live.bounds t
      have b := live.bounds (t+L)
      unfold mag; dsimp [d]; split <;> omega
    have branch (t : Nat) :
        (right r p t → d (t+1)=2*(d t-L)) ∧
        (¬right r p t → d (t+1)=2*(L-d t)) := by
      have base := step_int live t
      have later := step_int live (t+L)
      have same := per t
      unfold right at *
      have times : t+1+L=t+L+1 := by omega
      dsimp [d]; rw [times]
      constructor
      · intro h; simp [h,same.mpr h] at base later; omega
      · intro h
        have hn : ¬r+(t+L)<p (t+L) := fun contra => h (same.mp contra)
        simp [h,hn] at base later; omega
    have db := delta_bound r L d bound (fun t => by
      by_cases h : right r p t
      · exact Or.inl ((branch t).1 h)
      · exact Or.inr ((branch t).2 h))
    let g := fun t => (d t).toNat
    have castg (t : Nat) : (g t : Int)=d t := Int.toNat_of_nonneg (db t).1
    have tent (t : Nat) : g (t+1)=if L<g t then 2*(g t-L) else 2*(L-g t) := by
      have a := castg t
      have b := castg (t+1)
      have bd := db (t+1)
      by_cases test : right r p t
      · have he := (branch t).1 test; split <;> omega
      · have he := (branch t).2 test; split <;> omega
    have high (t : Nat) (ht : L<g t) : right r p t := by
      apply Classical.byContradiction
      intro no
      have := (branch t).2 no
      have b := db (t+1)
      have a := castg t
      omega
    have top (t : Nat) : g t ≠ 2*L := by
      intro eq
      have stays (j : Nat) : g (t+j)=2*L := by
        induction j with
        | zero => exact eq
        | succ j ih =>
          rw [← Nat.add_assoc, tent, ih, if_pos (by omega)]; omega
      have desc (j : Nat) : p (t+j+1)<p (t+j) := by
        have h := high (t+j) (by rw [stays]; omega)
        have he := step_int live (t+j)
        unfold right at h
        simp [h] at he
        have hb := live.bounds (t+j)
        omega
      have decrease (j : Nat) : p (t+j)+j ≤ p t := by
        induction j with
        | zero => simp
        | succ j ih =>
          have := desc j
          rw [← Nat.add_assoc t j 1]
          omega
      have := decrease (p t+1)
      omega
    have nz (t : Nat) : g t ≠ 0 := by
      intro eq
      have ht := tent t
      simp [eq] at ht
      exact top (t+1) ht
    have neq (t : Nat) : g t ≠ L := by
      intro eq
      have ht := tent t
      simp [eq] at ht
      exact nz (t+1) ht
    have detect (t : Nat) : right r p t ↔ L<g t := by
      refine ⟨?_,high t⟩
      intro h
      have he := (branch t).1 h
      have b := db (t+1)
      have a := castg t
      have ne := neq t
      omega
    obtain ⟨i,j,hij,hj,hg⟩ := collision L pos g (fun t => by
      have a := db (t+1); have b := castg (t+1); have c := top (t+1); have e := nz (t+1); omega)
      (fun t => by rw [tent]; split <;> omega)
    have repeatG (n : Nat) : g (i+1+n)=g (j+1+n) := by
      induction n with
      | zero => exact hg
      | succ n ih =>
        rw [← Nat.add_assoc, ← Nat.add_assoc, tent, tent (j+1+n), ih]
    let T := i+1
    apply ih (j-i) (by omega) (r+T) (fun n => p (T+n)) (by omega) (shift live T)
    intro n
    change (r+T)+(n+(j-i)) < p (T+(n+(j-i))) ↔ (r+T)+n < p (T+n)
    rw [Nat.add_assoc r T, Nat.add_assoc r T]
    change right r p (T+(n+(j-i))) ↔ right r p (T+n)
    rw [detect, detect]
    have idx : T+(n+(j-i))=j+1+n := by dsimp [T]; omega
    rw [idx]
    exact (repeatG n ▸ Iff.rfl)

theorem no_eventual {r p} (live : Live r p) : ¬ Eventual r p := by
  rintro ⟨L,hl,T,per⟩
  apply no_period L (r+T) (fun n => p (T+n)) hl (shift live T)
  intro n
  simpa [right, Nat.add_assoc] using per (T+n) (by omega)

theorem hit_iff_eventual (r : Nat) (p : Nat → Nat)
    (hp : 0<p 0 ∧ p 0<2*r) (law : Law r p) :
    (∃ t, p t=r+t) ↔ Eventual r p := by
  constructor
  · rintro ⟨t,ht⟩
    have zero (j : Nat) : p (t+1+j)=0 := by
      induction j with
      | zero => simpa [ht] using law t
      | succ j ih =>
        rw [← Nat.add_assoc (t+1) j 1, law (t+1+j), ih]; simp
    refine ⟨1,by omega,t+1,?_⟩
    intro n hn
    have h0 := zero (n-(t+1))
    have h1 := zero (n+1-(t+1))
    rw [show t+1+(n-(t+1))=n by omega] at h0
    rw [show t+1+(n+1-(t+1))=n+1 by omega] at h1
    simp [right,h0,h1]
  · intro eventual
    apply Classical.byContradiction
    intro no
    have miss (t : Nat) : p t ≠ r+t := fun e => no ⟨t,e⟩
    have bounds (t : Nat) : 0<p t ∧ p t<2*(r+t) := by
      induction t with
      | zero => simpa using hp
      | succ t ih =>
        have he := law t
        simp [show p t ≠ 0 by omega, miss t] at he
        have ne := miss t
        split at he <;> omega
    exact no_eventual ⟨bounds,miss,law⟩ eventual

end Expulsion


namespace Expulsion

def gap (x y : ℕ) := x - y + (y - x)

def jump (p : ℕ → ℕ) (L t : ℕ) := gap (p t) (p (t + L))

def factor (L : ℕ) := (2*L+4)*(2^L+2)

private theorem deficit_step {r p} (h : Live r p) (t : ℕ) :
    2*(r+t+1)-p (t+1)+3 ≤ 2*(2*(r+t)-p t+3) ∧
    2*(r+t+1)-p (t+1)+3 ≤ 2*(p t+3) := by
  have cur := h.bounds t
  have next := h.bounds (t+1)
  have miss := h.miss t
  have law := h.law t
  rw [if_neg (by omega)] at law
  split at law <;> omega

theorem lag_envelope {r p} (h : Live r p) (t L : ℕ) :
    2*(r+t+(L+1))-p (t+(L+1))+3 ≤ 2^(L+1)*(p t+3) := by
  induction L with
  | zero => simpa using (deficit_step h t).2
  | succ L ih =>
    have hs := (deficit_step h (t+(L+1))).1
    have hh := Nat.mul_le_mul_left 2 ih
    simpa only [Nat.add_assoc, pow_succ, Nat.mul_assoc, Nat.mul_left_comm,
      Nat.mul_comm] using (show 2*(r+(t+(L+1))+1)-p (t+(L+1)+1)+3 ≤
        2*(2^(L+1)*(p t+3)) from hs.trans (by simpa only [Nat.add_assoc] using hh))

private theorem flip_jump {r p} (h : Live r p) (L t : ℕ) (pos : 0 < L)
    (flip : ¬ (right r p (t+L) ↔ right r p t)) :
    r+t+1 ≤ factor L * (max (jump p L t) (jump p L (t+1))+1) := by
  let g := max (jump p L t) (jump p L (t+1))
  have g0 : gap (p t) (p (t+L)) ≤ g := Nat.le_max_left _ _
  have g1 : gap (p (t+1)) (p (t+1+L)) ≤ g := Nat.le_max_right _ _
  unfold gap at g0 g1
  unfold right at flip
  have curr := h.bounds t
  have law := h.law t
  have miss := h.miss t
  rw [if_neg (by omega)] at law
  have small : p (t+1) ≤ 2*(g+L) := by
    by_cases b : r+t < p t <;> by_cases c : r+(t+L) < p (t+L)
    all_goals split at law <;> omega
  have later : p (t+1+L) ≤ 2*(g+L)+g := by omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
  have env := lag_envelope h (t+1) k
  rw [show k+1 = L by omega] at env
  have scale := Nat.mul_le_mul_left (2^L) (show p (t+1)+3 ≤ 2*(g+L)+3 by omega)
  have bound : r+t+1 ≤ (2*(g+L)+3)*(2^L+2) := by
    rw [Nat.mul_add, Nat.mul_comm (2*(g+L)+3) (2^L)]
    omega
  have a : 2*(g+L)+3 ≤ (2*L+4)*(g+1) := by nlinarith
  calc
    _ ≤ _ := bound
    _ ≤ ((2*L+4)*(g+1))*(2^L+2) := Nat.mul_le_mul_right _ a
    _ = _ := by unfold factor; dsimp [g]; ring

/-- At every fixed positive lag, a surviving trajectory has infinitely many
    displacements of linear order in the row number. -/
theorem linear_jumps {r p} (h : Live r p) (L : ℕ) (pos : 0 < L) (T : ℕ) :
    ∃ t ≥ T, r+t ≤ factor L * (jump p L t+1) := by
  have notper := no_eventual h
  have flip : ∃ t ≥ T, ¬ (right r p (t+L) ↔ right r p t) := by
    by_contra! regs
    exact notper ⟨L,pos,T,regs⟩
  obtain ⟨t,ht,hf⟩ := flip
  have b := flip_jump h L t pos hf
  by_cases order : jump p L t ≤ jump p L (t+1)
  · rw [max_eq_right order] at b
    exact ⟨t+1,by omega,by simpa only [Nat.add_assoc] using b⟩
  · rw [max_eq_left (by omega)] at b
    exact ⟨t,ht,Nat.le_trans (by omega) b⟩

def SmoothLag (r : ℕ) (p : ℕ → ℕ) : Prop :=
  ∃ L : ℕ, 0 < L ∧ ∀ m : ℕ, ∃ T : ℕ, ∀ t ≥ T, m * jump p L t ≤ r+t

theorem hit_iff_smooth {r p} (hp : 0 < p 0 ∧ p 0 < 2*r) (law : Law r p) :
    (∃ t, p t = r+t) ↔ SmoothLag r p := by
  constructor
  · rintro ⟨t,ht⟩
    have zero (j : ℕ) : p (t+1+j)=0 := by
      induction j with
      | zero => simpa [ht] using law t
      | succ j ih =>
        rw [← Nat.add_assoc (t+1) j 1, law (t+1+j), ih]; simp
    refine ⟨1,by omega,fun m => ⟨t+1,?_⟩⟩
    intro n hn
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
    simp [jump,gap,zero, Nat.add_assoc (t+1) j 1]
  · rintro ⟨L,pos,smooth⟩
    by_contra! miss
    have bounds (t : ℕ) : 0 < p t ∧ p t < 2*(r+t) := by
      induction t with
      | zero => simpa using hp
      | succ t ih =>
        have he := law t
        rw [if_neg (by have := miss t; omega)] at he
        have hm := miss t
        split at he <;> omega
    obtain ⟨T,reg⟩ := smooth (2*factor L)
    obtain ⟨t,ht,b⟩ := linear_jumps ⟨bounds,miss,law⟩ L pos (T+2*factor L+1)
    have c := reg t (by omega)
    rw [Nat.mul_add, Nat.mul_one] at b
    rw [Nat.mul_assoc] at c
    omega

end Expulsion

theorem OMA.solution : OMA.R_oeis_a007063_R1_H1_R2.H2 := by
  intro i p hi hp hlt f hf law regular
  exact (Expulsion.hit_iff_smooth (r := i) (p := f) (by rw [hf]; omega) law).2 regular
