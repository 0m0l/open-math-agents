import OMAReductions.R_oeis_a007063_R1_H1_R1

-- Reduction oeis-a007063.R1.H1.R1.H1.R2 of step oeis-a007063.R1.H1.R1.H1
-- Credit: @minimumnz

namespace OMA.R_oeis_a007063_R1_H1_R1_H1_R2

/- Unfold the reflection by carrying one orientation bit. A surviving trajectory
   would give a weighted binary expansion of 8 with all tails confined to
   an interval narrower than the next weight. It cannot be eventually periodic.
   The remaining questions separate bounded and unbounded gaps between ones. -/

def H1 : Prop := ¬ ∃ i : ℕ, 2 ≤ i ∧ ∃ b : ℕ → Bool,
    (∀ p : ℕ, 0 < p → ∀ n, ∃ t ≥ n, b (t+p) ≠ b t) ∧
    (∃ K : ℕ, ∀ n, ∃ j < K, b (n+j) = true) ∧
    ∀ t : ℕ, let r := 8*2^t - ∑ j ∈ Finset.range t,
      (if b j then 4*((i:ℤ)+j)+7 else 0)*2^(t-1-j)
    7 ≤ r ∧ r ≤ 4*((i:ℤ)+t)+4

def H2 : Prop := ¬ ∃ i : ℕ, 2 ≤ i ∧ ∃ b : ℕ → Bool,
    (∀ p : ℕ, 0 < p → ∀ n, ∃ t ≥ n, b (t+p) ≠ b t) ∧
    (∀ k : ℕ, ∃ n : ℕ, 7 * (2:ℤ)^k ≤ 4*((i:ℤ)+n+k)+4 ∧
      ∀ j < k, b (n+j) = false) ∧
    ∀ t : ℕ, let r := 8*2^t - ∑ j ∈ Finset.range t,
      (if b j then 4*((i:ℤ)+j)+7 else 0)*2^(t-1-j)
    7 ≤ r ∧ r ≤ 4*((i:ℤ)+t)+4

section

lemma escape {a : ℤ} (x : ℕ → ℤ) (start : 0 < x 0)
    (step : ∀ t, 2*x t ≤ x (t+1)) (limit : ∀ t, x t ≤ a + 4*(t:ℤ)) : False := by
  have lin (t : ℕ) : (t:ℤ)+1 ≤ x t := by
    induction t with
    | zero => omega
    | succ t ih => have := step t;omega
  have fast (t : ℕ) : 5*(t:ℤ) ≤ x (t+4) := by
    induction t with
    | zero => have := lin 4; norm_num;omega
    | succ t ih =>
      have h := step (t+4)
      have l := lin (t+4)
      rw [show t.succ+4 = (t+4)+1 by omega]
      omega
  have hh := fast (a.toNat+20)
  have := limit (a.toNat+20+4)
  omega

lemma signBound {a : ℤ} (d : ℕ → ℤ) (h : ∀ t, d t ≤ a+4*(t:ℤ))
    (lo : ∀ t, 2*d t ≤ d (t+1)) (t : ℕ) : d t ≤ 0 := by
  by_contra! ht
  exact escape (a:=a+4*t) (fun j => d (t+j)) ht (fun j => lo (t+j)) (fun j => by
    have := h (t+j);omega)

variable {i : ℕ} (b : ℕ → Bool) (s : ℕ → ℤ)
    (bd : ∀ t : ℕ, 7 ≤ s t ∧ s t ≤ 4*((i:ℤ)+t)+4)
    (rec : ∀ t : ℕ, s (t+1) = 2*s t - if b t then 4*((i:ℤ)+t)+7 else 0)
include bd rec

lemma constantImpossible (t : ℕ) (c : Bool) (hc : ∀ j, b (t+j) = c) : False := by
  apply escape (a:=4*((i:ℤ)+t)+11)
    (fun j => if c then 4*((i:ℤ)+(↑(t+j):ℤ))+11-s (t+j) else s (t+j))
  · have := bd t; cases c <;> simp <;> omega
  · intro j
    rw [← Nat.add_assoc, rec, hc]
    cases c <;> simp <;> omega
  · intro j
    have := bd (t+j)
    split <;> omega

lemma difference (p n : ℕ) (hp : 0 < p) (per : ∀ t, n ≤ t → b (t+p) = b t) :
    ∀ t, n ≤ t → 0 < s (t+p) - s t ∧ s (t+p) - s t < 4*(p:ℤ) := by
  let d t := s (t+p) - s t
  have step (t) (ht : n ≤ t) : d (t+1) = 2*d t - if b t then 4*(p:ℤ) else 0 := by
    dsimp only [d]
    rw [show t+1+p=t+p+1 by omega,rec,rec,per t ht]
    split <;> omega
  have bound (t) (ht : n ≤ t) : 0 ≤ d t ∧ d t ≤ 4*(p:ℤ) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ht
    have neg := signBound (a:=4*((i:ℤ)+n+p)+4) (fun k => -d (n+k))
      (fun k => by have := bd (n+k); have := bd (n+k+p); unfold d; omega)
      (fun k => by rw [← Nat.add_assoc,step _ (by omega)];split <;>omega) j
    have pos := signBound (a:=4*((i:ℤ)+n+p)+4) (fun k => d (n+k)-4*(p:ℤ))
      (fun k => by have := bd (n+k); have := bd (n+k+p); unfold d; omega)
      (fun k => by rw [← Nat.add_assoc,step _ (by omega)];split <;>omega) j
    omega
  intro t ht
  change 0 < d t ∧ d t < 4*(p:ℤ)
  have := bound t ht
  constructor
  · by_contra! he
    have future (j : ℕ) : d (t+j) = 0 := by
      induction j with
      | zero => rw [Nat.add_zero]; omega
      | succ j ih =>
        rw [← Nat.add_assoc]
        have h := step (t+j) (by omega)
        have := bound (t+j+1) (by omega)
        split at h <;> omega
    apply constantImpossible b s bd rec t false
    intro j
    have h := step (t+j) (by omega)
    rw [future, Nat.add_assoc, future (j+1)] at h
    split at h <;> first | omega | exact Bool.eq_false_iff.mpr (by assumption)
  · by_contra! he
    have future (j : ℕ) : d (t+j) = 4*(p:ℤ) := by
      induction j with
      | zero => rw [Nat.add_zero]; omega
      | succ j ih =>
        rw [← Nat.add_assoc]
        have h := step (t+j) (by omega)
        have := bound (t+j+1) (by omega)
        split at h <;> omega
    apply constantImpossible b s bd rec t true
    intro j
    have h := step (t+j) (by omega)
    rw [future, Nat.add_assoc, future (j+1)] at h
    split at h <;> first | assumption | omega

lemma nonperiodic : ∀ p : ℕ, 0 < p → ∀ n, ∃ t ≥ n, b (t+p) ≠ b t := by
  classical
  by_contra! h
  let P (p : ℕ) := 0 < p ∧ ∃ n, ∀ t ≥ n, b (t+p) = b t
  have hex : ∃ p, P p := h
  let p := Nat.find hex
  obtain ⟨hp,n,per⟩ := show P p from Nat.find_spec hex
  let d t := s (t+p)-s t
  have bound : ∀ t ≥ n, 0 < d t ∧ d t < 4*(p:ℤ) := difference b s bd rec p n hp per
  have step (t) (ht : n ≤ t) : d (t+1) = 2*d t - if b t then 4*(p:ℤ) else 0 := by
    dsimp only [d]
    rw [show t+1+p=t+p+1 by omega,rec,rec,per t ht]
    split <;> omega
  have dvd (t) (ht : n+2 ≤ t) : 4 ∣ d t := by
    have h1 := step (t-2) (by omega)
    have h2 := step (t-1) (by omega)
    rw [show t-2+1=t-1 by omega] at h1
    rw [show t-1+1=t by omega] at h2
    split_ifs at h1 h2 <;> omega
  let a (j : Fin p) : Fin (p-1) := ⟨(d (n+2+j.val)/4 - 1).toNat, by
    have := bound (n+2+j.val) (by omega)
    have := dvd (n+2+j.val) (by omega)
    omega⟩
  have force (u v) (hu : n ≤ u) (hv : n ≤ v) (he : d u = d v) :
      b u = b v ∧ d (u+1) = d (v+1) := by
    have h1 := step u hu
    have h2 := step v hv
    have := bound (u+1) (by omega)
    have := bound (v+1) (by omega)
    cases e : b u <;> cases f : b v <;> simp [e,f] at h1 h2 ⊢ <;> omega
  have smaller (j k : Fin p) (lt : j < k) (eq : a j = a k) : False := by
    have deq (m : ℕ) : d (n+2+j.val+m) = d (n+2+k.val+m) := by
      induction m with
      | zero =>
        have e := congrArg Fin.val eq
        dsimp only [a] at e
        have := bound (n+2+j.val) (by omega)
        have := dvd (n+2+j.val) (by omega)
        have := bound (n+2+k.val) (by omega)
        have := dvd (n+2+k.val) (by omega)
        simp only [Nat.add_zero]
        omega
      | succ m ih => exact (force _ _ (by omega) (by omega) ih).2
    have newP : P (k.val-j.val) := by
      refine ⟨by omega,n+2+j.val,?_⟩
      intro t ht
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le ht
      rw [show n+2+j.val+m+(k.val-j.val) = n+2+k.val+m by omega]
      exact (force _ _ (by omega) (by omega) (deq m)).1.symm
    have hmin : p ≤ k.val-j.val := Nat.find_min' hex newP
    omega
  obtain ⟨j,k,hne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt a (by simp;omega)
  rcases lt_or_gt_of_ne hne with hj|hk
  · exact smaller j k hj eq
  · exact smaller k j hk eq.symm
end

lemma formula {i : ℕ} (b : ℕ → Bool) (s : ℕ → ℤ)
    (init : s 0 = 8)
    (rec : ∀ t : ℕ, s (t+1) = 2*s t - if b t then 4*((i:ℤ)+t)+7 else 0)
    (t : ℕ) :
    s t = 8*2^t - ∑ j ∈ Finset.range t,
      (if b j then 4*((i:ℤ)+j)+7 else 0)*2^(t-1-j) := by
  induction t with
  | zero => simp [init]
  | succ t ih =>
    rw [rec,ih,Finset.sum_range_succ]
    have eq : (∑ j ∈ Finset.range t,
        (if b j then 4*((i:ℤ)+j)+7 else 0)*2^(t+1-1-j)) =
        2*∑ j ∈ Finset.range t, (if b j then 4*((i:ℤ)+j)+7 else 0)*2^(t-1-j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j hj
      have := Finset.mem_range.mp hj
      rw [show t+1-1-j=t-1-j+1 by omega, pow_succ]
      ring
    rw [eq, show t+1-1-t=0 by omega, pow_zero, pow_succ]
    ring

lemma encode (i : ℕ) (hi : 1 ≤ i) (f : ℕ → ℕ) (hf : f 0 = 2 * i - 1)
    (st : ∀ t, f (t + 1) =
      if f t = 0 ∨ f t = i + t then 0
      else if f t < i + t then 2 * (i + t - f t) else 2 * (f t - (i + t)) - 1)
    (miss : ∀ t, f t ≠ i+t) :
    ∃ (b : ℕ → Bool) (s : ℕ → ℤ), s 0 = 8 ∧
      (∀ t : ℕ, 7 ≤ s t ∧ s t ≤ 4*((i:ℤ)+t)+4) ∧
      (∀ t : ℕ, s (t+1) = 2*s t - if b t then 4*((i:ℤ)+t)+7 else 0) := by
  have inv (t : ℕ) : 1 ≤ f t ∧ f t < 2*(i+t) := by
    induction t with
    | zero => simp only [hf,Nat.add_zero];omega
    | succ t ih =>
      have ht := miss t
      rw [st]
      split_ifs <;>omega
  let q : ℕ → Bool := Nat.rec (motive:=fun _ => Bool) false (fun t a => if f t < i+t then !a else a)
  have hq (t : ℕ) : q (t+1) = if f t < i+t then !(q t) else q t := rfl
  let s (t : ℕ) : ℤ := if q t then 2*(f t:ℤ)+5 else 4*((i:ℤ)+t)+6-2*(f t:ℤ)
  refine ⟨fun t => q (t+1),s,?_,?_,?_⟩
  · dsimp only [s]
    rw [show q 0 = false from rfl,if_neg (by decide),hf]
    omega
  · intro t
    have := inv t
    unfold s
    split <;>omega
  · intro t
    have := inv t
    have ht := miss t
    have h := st t
    rw [if_neg (by omega)] at h
    unfold s
    simp only [hq]
    cases e : q t <;> by_cases hlt : f t < i+t <;> simp [hlt] at h ⊢ <;> omega

lemma gap {i : ℕ} (b : ℕ → Bool) (s : ℕ → ℤ)
    (bd : ∀ t : ℕ, 7 ≤ s t ∧ s t ≤ 4*((i:ℤ)+t)+4)
    (rec : ∀ t : ℕ, s (t+1) = 2*s t - if b t then 4*((i:ℤ)+t)+7 else 0)
    (n k : ℕ) (zeroes : ∀ j < k, b (n+j) = false) :
    7 * (2:ℤ)^k ≤ 4*((i:ℤ)+n+k)+4 := by
  have grow (m : ℕ) (hm : m ≤ k) : 7 * (2:ℤ)^m ≤ s (n+m) := by
    induction m with
    | zero => simpa using (bd n).1
    | succ m ih =>
      rw [← Nat.add_assoc, rec, zeroes m hm, pow_succ]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have := ih (by omega)
      omega
  have := grow k le_rfl
  have := bd (n+k)
  omega

theorem main : H1 → H2 → OMA.R_oeis_a007063_R1_H1_R1.H1 := by
  intro h₁ h₂ i hi f hf st
  by_contra! miss
  have hi2 : 2 ≤ i := by have := miss 0; omega
  obtain ⟨b,s,init,bd,rec⟩ := encode i hi f hf st miss
  have np := nonperiodic b s bd rec
  have tails (t : ℕ) := bd t
  simp only [formula b s init rec] at tails
  by_cases synd : ∃ K : ℕ, ∀ n, ∃ j < K, b (n+j) = true
  · exact h₁ ⟨i,hi2,b,np,synd,tails⟩
  · refine h₂ ⟨i,hi2,b,np,?_,tails⟩
    push Not at synd
    intro k
    obtain ⟨n,hn⟩ := synd k
    have hz : ∀ j < k, b (n+j) = false := by simpa using hn
    exact ⟨n,gap b s bd rec n k hz,hz⟩


end OMA.R_oeis_a007063_R1_H1_R1_H1_R2
