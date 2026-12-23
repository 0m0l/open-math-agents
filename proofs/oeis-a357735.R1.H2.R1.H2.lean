import OMAReductions.R_oeis_a357735_R1_H2_R1
import Mathlib

namespace Greedy

def Often (P : ℕ → ℕ → Prop) : Prop :=
  ∀ N : ℕ, ∃ n t : ℕ, N ≤ n ∧ N ≤ t ∧ P n t

lemma Often.mono {P R : ℕ → ℕ → Prop} (hp : Often P)
    (h : ∀ n t, P n t → R n t) : Often R := by
  intro N
  obtain ⟨n,t,hn,ht,h0⟩ := hp N
  exact ⟨n,t,hn,ht,h n t h0⟩

lemma often_fin {ι : Type} (s : Finset ι) (P : ι → ℕ → ℕ → Prop)
    (h : Often (fun n t => ∃ i ∈ s, P i n t)) : ∃ i ∈ s, Often (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => obtain ⟨_,_,_,_,_,hm,_⟩ := h 0; simp at hm
  | @insert a s _ ih =>
    by_cases ha : Often (P a)
    · exact ⟨a,Finset.mem_insert_self _ _,ha⟩
    unfold Often at ha
    push Not at ha
    obtain ⟨K,hK⟩ := ha
    have hr : Often (fun n t => ∃ i ∈ s, P i n t) := by
      intro N
      obtain ⟨n,t,hn,ht,i,hi,hp⟩ := h (N+K)
      refine ⟨n,t,by omega,by omega,i,?_,hp⟩
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact (hK n t (by omega) (by omega) hp).elim
      · exact hi
    obtain ⟨i,hi,hp⟩ := ih hr
    exact ⟨i,Finset.mem_insert_of_mem hi,hp⟩

lemma often_color {ι : Type} [Fintype ι] {P : ℕ → ℕ → Prop}
    (h : Often P) (f : ℕ → ℕ → ι) : ∃ i, Often (fun n t => P n t ∧ f n t = i) := by
  obtain ⟨i,_,hi⟩ := often_fin Finset.univ (fun i n t => P n t ∧ f n t = i)
    (h.mono fun n t hp => ⟨f n t,Finset.mem_univ _,hp,rfl⟩)
  exact ⟨i,hi⟩

structure Run where
  Q : Finset ℕ
  S : ℕ → ℕ
  X : ℕ → ℕ
  F : ℕ → ℕ → ℕ
  D : ℕ
  M : ℕ
  B : ℕ
  hm : 0 < M
  sel : ∀ n ≥ B, ∃ q ∈ Q, X n = F n q
  grow : ∀ n ≥ B, ∀ q ∈ Q, F n q ≤ F (n+1) q
  step : ∀ n ≥ B, ∀ q ∈ Q, F (n+1) q = F n q ∨ F n q = X n ∧ F (n+1) q ≤ X n + D
  jump : ∀ n ≥ B, X (n+1) ≤ X n + D
  later : ∀ n t : ℕ, ∃ i : ℕ, t ≤ X (n+i)
  transfer : ∀ n m t c : ℕ, B ≤ n → B ≤ m → B ≤ t → M ∣ c →
    S n % M = S m % M →
    (∀ q ∈ Q, (F n q < t ∧ F m q < t+c) ∨ (t ≤ F n q ∧ F m q = F n q + c)) →
    (X n < t ↔ X m < t+c) ∧
    (t ≤ X n → X m = X n + c ∧ S (n+1) % M = S (m+1) % M ∧
      ∀ q ∈ Q, (F (n+1) q < t ∧ F (m+1) q < t+c) ∨
        (t ≤ F (n+1) q ∧ F (m+1) q = F (n+1) q + c))

namespace Run
variable (r : Run)

def Near (U : Finset ℕ) (K n t : ℕ) : Prop :=
  r.B ≤ n ∧ r.B ≤ t ∧
  (∀ q ∈ r.Q, r.F n q ≤ t+K) ∧ (∀ q ∈ U, t ≤ r.F n q)

def Good (U : Finset ℕ) : Prop := ∃ K : ℕ, Often (r.Near U K)

lemma good_empty : r.Good ∅ := by
  refine ⟨0,fun N => ⟨N+r.B, N+r.B+r.Q.sup (r.F (N+r.B)),by omega,by omega,
    by omega,by omega,?_,by simp⟩⟩
  intro q hq
  have hh : r.F (N+r.B) q ≤ r.Q.sup (r.F (N+r.B)) := Finset.le_sup hq
  omega

lemma maximal : ∃ U ⊆ r.Q, r.Good U ∧
    ∀ q ∈ r.Q, r.Good (insert q U) → q ∈ U := by
  classical
  let s := r.Q.powerset.filter r.Good
  have h : s.Nonempty := ⟨∅,Finset.mem_filter.mpr ⟨by simp,r.good_empty⟩⟩
  obtain ⟨U,hU,hmax⟩ := Finset.exists_max_image s Finset.card h
  obtain ⟨hs,hg⟩ := Finset.mem_filter.mp hU
  have hs' := Finset.mem_powerset.mp hs
  refine ⟨U,hs',hg,?_⟩
  intro q hq he
  by_contra hn
  have hu : insert q U ∈ s := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.insert_subset hq hs'),he⟩
  have hle := hmax _ hu
  rw [Finset.card_insert_of_notMem hn] at hle
  omega

lemma align {U : Finset ℕ}
    (hmax : ∀ q ∈ r.Q, r.Good (insert q U) → q ∈ U) {K : ℕ} (hg : Often (r.Near U K)) :
    ∃ n t, r.Near U K n t ∧ (∀ q ∈ r.Q, t ≤ r.F n q → q ∈ U) ∧
    ∀ N : ℕ, ∃ m c : ℕ, N ≤ m ∧ N ≤ t+c ∧ 0 < c ∧ n < m ∧ r.Near U K m (t+c) ∧
      r.M ∣ c ∧ r.S n % r.M = r.S m % r.M ∧
      ∀ q ∈ r.Q, (r.F n q < t ∧ r.F m q < t+c) ∨ (t ≤ r.F n q ∧ r.F m q = r.F n q+c) := by
  classical
  let f (n t : ℕ) : Fin r.M × Fin r.M × (↥r.Q → Fin (K+2)) :=
    (⟨t % r.M,Nat.mod_lt _ r.hm⟩,⟨r.S n % r.M,Nat.mod_lt _ r.hm⟩,
      fun q => ⟨min (r.F n q + 1 - t) (K+1),by omega⟩)
  obtain ⟨i,hi⟩ := often_color hg f
  obtain ⟨n,t,_,_,hp,hf⟩ := hi 0
  have mem (q : ℕ) (hq : q ∈ r.Q) (ht : t ≤ r.F n q) : q ∈ U := by
    refine hmax q hq ⟨K,hi.mono ?_⟩
    rintro m s ⟨hw,hf'⟩
    refine ⟨hw.1,hw.2.1,hw.2.2.1,?_⟩
    intro p hpp
    rcases Finset.mem_insert.mp hpp with rfl | hpp
    · have hqv := congrArg (fun w : Fin r.M × Fin r.M × (↥r.Q → Fin (K+2)) =>
        (w.2.2 ⟨p,hq⟩).val) (hf.trans hf'.symm)
      dsimp only [f] at hqv
      omega
    · exact hw.2.2.2 p hpp
  refine ⟨n,t,hp,mem,?_⟩
  intro N
  obtain ⟨m,s,hm,hs,hw,hf'⟩ := hi (N+n+t+1)
  have he := hf.trans hf'.symm
  have ht := congrArg (fun w => w.1.val) he
  have hS := congrArg (fun w => w.2.1.val) he
  dsimp only [f] at ht hS
  have hc : r.M ∣ s-t := (Nat.modEq_iff_dvd' (show t ≤ s by omega)).mp ht
  refine ⟨m,s-t,by omega,by omega,by omega,by omega,by rwa [Nat.add_sub_of_le (by omega)],hc,hS,?_⟩
  intro q hq
  have hqv := congrArg (fun w => (w.2.2 (⟨q,hq⟩ : ↥r.Q)).val) he
  dsimp only [f] at hqv
  have h1 := hp.2.2.1 q hq
  have h2 := hw.2.2.1 q hq
  omega

def Match (n m t c : ℕ) : Prop :=
  r.S n % r.M = r.S m % r.M ∧
  ∀ q ∈ r.Q, (r.F n q < t ∧ r.F m q < t+c) ∨ (t ≤ r.F n q ∧ r.F m q = r.F n q+c)

lemma follow {n m t c : ℕ} (hn : r.B ≤ n) (hm : r.B ≤ m) (ht : r.B ≤ t)
    (hc : r.M ∣ c) (h0 : r.Match n m t c) (d : ℕ)
    (hh : ∀ i < d, t ≤ r.X (n+i)) :
    (r.X (n+d) < t ↔ r.X (m+d) < t+c) ∧ (t ≤ r.X (n+d) → r.X (m+d) = r.X (n+d)+c) := by
  have ha (j : ℕ) (hj : j ≤ d) : r.Match (n+j) (m+j) t c := by
    induction j with
    | zero => exact h0
    | succ i ih =>
      have hw := ih (by omega)
      have hd := r.transfer (n+i) (m+i) t c (by omega) (by omega) ht hc hw.1 hw.2
      exact (hd.2 (hh i hj)).2
  have hw := ha d le_rfl
  have hd := r.transfer (n+d) (m+d) t c (by omega) (by omega) ht hc hw.1 hw.2
  exact ⟨hd.1,fun hl => (hd.2 hl).1⟩

lemma grow_all {n : ℕ} (hn : r.B ≤ n) (i : ℕ) {q : ℕ} (hq : q ∈ r.Q) :
    r.F n q ≤ r.F (n+i) q := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => exact ih.trans (r.grow (n+i) (by omega) q hq)

lemma bound_all {n K : ℕ} (hn : r.B ≤ n) (h : ∀ q ∈ r.Q, r.F n q ≤ K) (i : ℕ) :
    ∀ q ∈ r.Q, r.F (n+i) q ≤ K+i*r.D := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    intro q hq
    have hg := ih q hq
    rw [Nat.succ_mul,← Nat.add_assoc K]
    rcases r.step (n+i) (by omega) q hq with he | ⟨he,hb⟩
    · exact he.le.trans (hg.trans (Nat.le_add_right _ _))
    · exact hb.trans (Nat.add_le_add_right (he ▸ hg) _)

lemma approach {U : Finset ℕ} (hU : U ⊆ r.Q) {n t K d : ℕ}
    (hn : r.Near U K n t) (hd : r.X (n+d) < t) (ht : r.B+r.D ≤ t) :
    ∃ m ≥ n, ∃ q ∈ r.Q, q ∉ U ∧ r.Near (insert q U) (K+d*r.D+r.D+r.D) m (t-r.D) := by
  have hn0 := hn.1
  have init := r.bound_all hn0 hn.2.2.1 d
  let a := n+d
  have ha : r.B ≤ a := by omega
  have hex := r.later a t
  let j := Nat.find hex
  have hj : t ≤ r.X (a+j) := Nat.find_spec hex
  have hprev (l : ℕ) (hl : l < j) : r.X (a+l) < t := Nat.lt_of_not_ge (Nat.find_min hex hl)
  have hj0 : 0 < j := by
    by_contra! hle
    rw [show j = 0 by omega,add_zero] at hj
    exact hd.not_ge hj
  let l := j-1
  let m := a+l
  have hm : r.B ≤ m := by omega
  have hlt : r.X m < t := hprev l (by omega)
  have hm1 : t ≤ r.X m+r.D := by
    rw [show a+j=m+1 by omega] at hj
    exact hj.trans (r.jump m hm)
  obtain ⟨q,hq,hf⟩ := r.sel m hm
  have hfixed (p : ℕ) (hp : p ∈ U) : t ≤ r.F m p :=
    (hn.2.2.2 p hp).trans (r.grow_all hn0 (d+l) (hU hp) |>.trans_eq
      (congrArg (fun z => r.F z p) (by omega)))
  refine ⟨m,by omega,q,hq,?_⟩
  refine ⟨fun h => hlt.not_ge (hf.symm ▸ hfixed q h),hm,by omega,?_,?_⟩
  · intro p hp
    have hu (i : ℕ) (hi : i ≤ l) : r.F (a+i) p ≤ t+K+d*r.D+r.D := by
      induction i with
      | zero => exact (init p hp).trans (Nat.le_add_right _ _)
      | succ i ih =>
        have hx := ih (by omega)
        have hw := hprev i (by omega)
        rcases r.step (a+i) (by omega) p hp with he | ⟨_,he⟩
        · exact he.le.trans hx
        · exact he.trans (by omega)
    have hbound : r.F m p ≤ t+K+d*r.D+r.D := hu l le_rfl
    omega
  · intro p hp
    rcases Finset.mem_insert.mp hp with he | he
    · subst p
      omega
    · exact (Nat.sub_le _ _).trans (hfixed p he)

theorem periodic : ∃ n d c : ℕ, 0 < d ∧ 0 < c ∧
    ∀ i ≥ n, r.X (i+d) = r.X i + c := by
  classical
  obtain ⟨U,hU,⟨K,hg⟩,hmax⟩ := r.maximal
  obtain ⟨n,t,hp,_,hr⟩ := r.align hmax hg
  by_cases hg' : ∃ i : ℕ, r.X (n+i) < t
  · let d := Nat.find hg'
    have hdrop : r.X (n+d) < t := Nat.find_spec hg'
    have hb (i : ℕ) (hi : i < d) : t ≤ r.X (n+i) := Nat.le_of_not_gt (Nat.find_min hg' hi)
    let L := K+d*r.D+r.D+r.D
    have growU : Often (fun m u => ∃ q ∈ r.Q, q ∉ U ∧ r.Near (insert q U) L m u) := by
      intro N
      obtain ⟨m,c,hm,ht,_,_,hp',hc,hS,hf⟩ := hr (N+r.B+r.D)
      have hd' := (r.follow hp.1 hp'.1 hp.2.1 hc ⟨hS,hf⟩ d hb).1.mp hdrop
      obtain ⟨j,hj,hq⟩ := r.approach hU hp' hd' (by omega)
      exact ⟨j,t+c-r.D,by omega,by omega,hq⟩
    obtain ⟨q,hq,hw⟩ := often_fin r.Q
      (fun q m u => q ∉ U ∧ r.Near (insert q U) L m u) growU
    obtain ⟨_,_,_,_,hno,_⟩ := hw 0
    exact (hno (hmax q hq ⟨L,hw.mono fun _ _ h => h.2⟩)).elim
  · push Not at hg'
    obtain ⟨m,c,_,_,hc0,hm,hp',hc,hS,hf⟩ := hr 0
    refine ⟨n,m-n,c,by omega,hc0,?_⟩
    intro i hi
    have he := (r.follow hp.1 hp'.1 hp.2.1 hc ⟨hS,hf⟩ (i-n)
      (fun j _ => hg' j)).2 (hg' _)
    rwa [show m+(i-n) = i+(m-n) by omega,show n+(i-n)=i by omega] at he

end Run
end Greedy
/-!
# Prime terms of the greedy sequence A357735

The elementary facts on indices, greediness and composite sums down to
the lemma composite are adapted from @treybeathard-jpg, PR 261285.
The finite-state argument below is independent of the recurrence of even sums.
-/

namespace Greedy
open OMA.S_oeis_a357735
noncomputable section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a357777.lean (adapted indexing)
private lemma terms_succ (k : ℕ) : terms (k + 1) = ((terms (k + 1)).headD 0) :: terms k := rfl

private lemma s_succ (k : ℕ) : (terms (k + 1)).sum = ((terms (k + 1)).headD 0) + (terms k).sum := rfl

private lemma gcd_gt_one_of_prime_dvd {p x y : ℕ} (hp : p.Prime) (hx : p ∣ x) (hy : p ∣ y)
    (hy0 : 0 < y) : 1 < Nat.gcd x y :=
  hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right x hy0) (Nat.dvd_gcd hx hy))

private lemma lower (k : ℕ) : k + 3 ≤ (terms k).sum := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have h : 0 < (terms k).sum := by omega
    let T := {m : ℕ | 0 < m ∧ m ∉ terms k ∧ m ≠ (terms k).sum ∧ 1 < Nat.gcd m (terms k).sum}
    have hn : T.Nonempty := by
      refine ⟨(terms k).sum + (terms k).sum, by omega, fun hmem => ?_, by omega, ?_⟩
      · have hh : (terms k).sum + (terms k).sum ≤ (terms k).sum := List.le_sum_of_mem hmem
        omega
      · rw [Nat.gcd_comm, Nat.gcd_add_self_right, Nat.gcd_self]
        omega
    have ht : ((terms (k+1)).headD 0) ∈ T := (isLeast_csInf hn).1
    have := ht.1
    rw [s_succ]
    omega

private lemma step (k : ℕ) :
    (0 < ((terms (k+1)).headD 0) ∧ ((terms (k+1)).headD 0) ∉ terms k ∧ ((terms (k+1)).headD 0) ≠ (terms k).sum ∧ 1 < Nat.gcd (((terms (k+1)).headD 0)) (terms k).sum) ∧
    ∀ y, 0 < y → y ∉ terms k → y ≠ (terms k).sum → 1 < Nat.gcd y (terms k).sum → ((terms (k+1)).headD 0) ≤ y := by
  let T := {m : ℕ | 0 < m ∧ m ∉ terms k ∧ m ≠ (terms k).sum ∧ 1 < Nat.gcd m (terms k).sum}
  have := lower k
  have hn : T.Nonempty := by
    refine ⟨(terms k).sum + (terms k).sum, by omega, fun hmem => ?_, by omega, ?_⟩
    · have hh : (terms k).sum + (terms k).sum ≤ (terms k).sum := List.le_sum_of_mem hmem
      omega
    · rw [Nat.gcd_comm, Nat.gcd_add_self_right, Nat.gcd_self]
      omega
  have ht : IsLeast T (((terms (k+1)).headD 0)) := isLeast_csInf hn
  exact ⟨ht.1,fun y hp hm hd hg => ht.2 ⟨hp,hm,hd,hg⟩⟩

private lemma b_gt (k : ℕ) : 1 < ((terms k).headD 0) := by
  cases k with
  | zero => exact Nat.lt_succ_self 1
  | succ k => exact (step k).1.2.2.2.trans_le (Nat.gcd_le_left _ (step k).1.1)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a357777.lean (adapted indexing)
private lemma mem_terms {k y : ℕ} :
    y ∈ terms k ↔ y = 1 ∨ ∃ i ≤ k, ((terms i).headD 0) = y := by
  induction k with
  | zero => simp [terms, eq_comm, or_comm]
  | succ k ih =>
    rw [terms_succ, List.mem_cons, ih]
    constructor
    · rintro (h | h | ⟨i, hi, rfl⟩)
      · exact Or.inr ⟨k + 1, le_rfl, h.symm⟩
      · exact Or.inl h
      · exact Or.inr ⟨i, by omega, rfl⟩
    · rintro (h | ⟨i, hi, rfl⟩)
      · exact Or.inr (Or.inl h)
      · rcases eq_or_lt_of_le hi with rfl | hi
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨i, by omega, rfl⟩)

private lemma b_inj : Function.Injective (fun k : ℕ => (terms k).headD 0) := by
  intro i j h
  have excl : ∀ i j, i < j → ((terms i).headD 0) ≠ ((terms j).headD 0) := by
    intro i j hij hij'
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    exact (step k).1.2.1 (mem_terms.mpr (Or.inr ⟨i, by omega, hij'⟩))
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (excl i j hij h).elim
  · exact hij
  · exact (excl j i hij h.symm).elim

private lemma eventually_gt (C : ℕ) : ∃ K : ℕ, ∀ k ≥ K, C < ((terms k).headD 0) := by
  have hfin : {k : ℕ | ((terms k).headD 0) ≤ C}.Finite := (Set.finite_le_nat C).preimage b_inj.injOn
  obtain ⟨M, hM⟩ := hfin.bddAbove
  refine ⟨M + 1, fun k hk => ?_⟩
  by_contra hle
  push Not at hle
  have := hM hle
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a357777.lean (adapted indexing)
private lemma terms_length (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [terms_succ, List.length_cons, ih]

private lemma b_read (k d : ℕ) : (terms (k + d)).reverse.getD (k + 1) 0 = ((terms k).headD 0) := by
  induction d with
  | zero =>
    rw [Nat.add_zero, List.getD_reverse _ (by rw [terms_length]; omega), terms_length]
    rw [show k + 2 - 1 - (k + 1) = 0 by omega]
    exact List.headD_eq_getD.symm
  | succ d ih =>
    rw [← Nat.add_assoc, terms_succ, List.reverse_cons, List.getD_append]
    · exact ih
    · simp [terms_length]

private lemma a_add_two (k : ℕ) : a (k + 2) = ((terms k).headD 0) := by
  simpa [a, show k + 2 ≠ 0 by omega, show k + 2 - 1 = k + 1 by omega] using b_read k 2

theorem composite (k : ℕ) : ¬(terms (k+1)).sum.Prime := by
  have h := (step k).1
  intro hp
  have hd : Nat.gcd (((terms (k+1)).headD 0)) (terms k).sum ∣ (terms (k+1)).sum := by
    rw [s_succ]
    exact dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  rcases (Nat.dvd_prime hp).mp hd with hh|hh
  · exact h.2.2.2.ne' hh
  · have hl := Nat.gcd_le_left (terms k).sum h.1
    have := lower k
    rw [s_succ] at hh
    omega

def S (n : ℕ) := (terms n).sum
def X (n : ℕ) := (terms (n+1)).headD 0
def F (n q : ℕ) := sInf {x : ℕ | 0 < x ∧ q ∣ x ∧ x ∉ terms n}
def pool (P : ℕ) := (Finset.range (P+1)).filter Nat.Prime
def Limited (P : ℕ) := ∀ n, ((terms n).headD 0).Prime → (terms n).headD 0 ≤ P

lemma S_succ (n : ℕ) : S (n+1) = X n + S n := rfl
lemma S_pos (n : ℕ) : 0 < S n := lt_of_lt_of_le (by omega) (lower n)
lemma S_mono : StrictMono S := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [S_succ]
  exact Nat.lt_add_of_pos_left (step n).1.1

lemma X_pos (n : ℕ) : 0 < X n := (step n).1.1

lemma in_pool {p P : ℕ} : p ∈ pool P ↔ p.Prime ∧ p ≤ P := by
  simp [pool,and_comm]

lemma F_least (n : ℕ) {q : ℕ} (hq : q.Prime) :
    IsLeast {x : ℕ | 0 < x ∧ q ∣ x ∧ x ∉ terms n} (F n q) := by
  apply isLeast_csInf
  have hh : S n < q*(S n+1) :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_left _ hq.pos)
  exact ⟨_,lt_trans (S_pos n) hh,dvd_mul_right _ _,fun h => hh.not_ge (List.le_sum_of_mem h)⟩

lemma pair_le {x y : ℕ} {l : List ℕ} (hx : x ∈ l) (hy : y ∈ l) (hne : x ≠ y) :
    x+y ≤ l.sum := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hx'
    · have h := List.le_sum_of_mem ((List.mem_cons.mp hy).resolve_left (Ne.symm hne))
      omega
    rcases List.mem_cons.mp hy with rfl | hy'
    · have h := List.le_sum_of_mem hx'
      omega
    exact (ih hx' hy').trans (Nat.le_add_left _ _)

lemma F_lt {n q : ℕ} (hq : q.Prime) (hd : q ∣ S n) (hl : 3*q < S n) :
    F n q < S n := by
  by_contra! h
  have hp := hq.pos
  have used (x : ℕ) (hx : 0 < x) (h1 : q ∣ x) (h2 : x < S n) : x ∈ terms n := by
    by_contra hu
    exact h2.not_ge (h.trans ((F_least n hq).2 ⟨hx,h1,hu⟩))
  have h1 := used (S n-q) (by omega) (Nat.dvd_sub hd (dvd_refl q)) (by omega)
  have h2 := used (S n-2*q) (by omega) (Nat.dvd_sub hd (dvd_mul_left q 2)) (by omega)
  have hb : (S n-q)+(S n-2*q) ≤ S n := pair_le h1 h2 (by omega)
  omega

lemma best {n q P : ℕ} (hn : 3*P < n) (hq : q ∈ pool P) (hd : q ∣ S n) :
    X n ≤ F n q := by
  obtain ⟨hpr,hb⟩ := in_pool.mp hq
  have hs : n+3 ≤ S n := lower n
  have hf := F_lt hpr hd (by omega)
  obtain ⟨hx,hqf,hu⟩ := (F_least n hpr).1
  exact (step n).2 _ hx hu hf.ne (gcd_gt_one_of_prime_dvd hpr hqf hd (S_pos n))

lemma witness {P : ℕ} (h : Limited P) (n : ℕ) (hn : 0 < n) :
    ∃ q ∈ pool P, q ∣ X n ∧ q ∣ S n := by
  have hg : 1 < Nat.gcd (X n) (S n) := (step n).1.2.2.2
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd hg.ne'
  have hx : q ∣ X n := hd.trans (Nat.gcd_dvd_left _ _)
  have hs : q ∣ S n := hd.trans (Nat.gcd_dvd_right _ _)
  refine ⟨q,in_pool.mpr ⟨hq,?_⟩,hx,hs⟩
  have hne : q ≠ S n := by
    rintro rfl
    cases n with
    | zero => omega
    | succ k => exact composite k hq
  by_cases hu : q ∈ terms n
  · rcases mem_terms.mp hu with he | ⟨i,_,hi⟩
    · exact (hq.ne_one he).elim
    subst q
    exact h i hq
  have hle : X n ≤ q := (step n).2 _ hq.pos hu hne
    (gcd_gt_one_of_prime_dvd hq (dvd_refl q) hs (S_pos n))
  have he := le_antisymm hle (Nat.le_of_dvd (X_pos n) hx)
  rw [← he] at hq ⊢
  exact h (n+1) hq

lemma selected {P : ℕ} (h : Limited P) {n : ℕ} (hn : 3*P < n) :
    ∃ q ∈ pool P, q ∣ S n ∧ X n = F n q := by
  obtain ⟨q,hq,hx,hs⟩ := witness h n (by omega)
  exact ⟨q,hq,hs,le_antisymm (best hn hq hs)
    ((F_least n (in_pool.mp hq).1).2 ⟨X_pos n,hx,(step n).1.2.1⟩)⟩

lemma F_grow {q : ℕ} (hq : q.Prime) (n : ℕ) : F n q ≤ F (n+1) q := by
  obtain ⟨hx,hd,hu⟩ := (F_least (n+1) hq).1
  exact (F_least n hq).2 ⟨hx,hd,fun h => hu (List.mem_cons_of_mem _ h)⟩

lemma F_fixed {q n : ℕ} (hq : q.Prime) (hd : F n q ≠ X n) :
    F (n+1) q = F n q := by
  obtain ⟨hx,hdv,hu⟩ := (F_least n hq).1
  exact le_antisymm ((F_least (n+1) hq).2
    ⟨hx,hdv,fun h => (List.mem_cons.mp h).elim hd hu⟩) (F_grow hq n)

def start (P : ℕ) := S (3*P+1) + 1

lemma unused {P : ℕ} (h : Limited P) (n : ℕ) {x : ℕ} (hx : start P ≤ x) :
    x ∉ terms n ↔ ∀ q ∈ pool P, q ∣ x → F n q ≤ x := by
  have hlarge : S (3*P+1) < x := hx
  constructor
  · intro hm q hq hd
    exact (F_least n (in_pool.mp hq).1).2 ⟨by omega,hd,hm⟩
  · intro hf hu
    induction n with
    | zero =>
      have hh : x ≤ S 0 := List.le_sum_of_mem hu
      have hh' := S_mono.monotone (show 0 ≤ 3*P+1 by omega)
      omega
    | succ n ih =>
      rw [terms_succ] at hu
      rcases List.mem_cons.mp hu with hm|hm
      · change x = X n at hm
        have hnn : 3*P < n := by
          by_contra! hsmall
          have hh := S_mono.monotone (show n+1 ≤ 3*P+1 by omega)
          rw [S_succ] at hh
          omega
        obtain ⟨q,hq,_,he⟩ := selected h hnn
        have hpr := (in_pool.mp hq).1
        have hdiv : q ∣ x := by rw [hm,he]; exact (F_least n hpr).1.2.1
        have hle := hf q hq hdiv
        have hge := F_grow hpr n
        have hne := (F_least (n+1) hpr).1.2.2
        apply hne
        rw [terms_succ]
        exact List.mem_cons.mpr (Or.inl (show F (n+1) q = X n by omega))
      · exact ih (fun q hq hd => (F_grow (in_pool.mp hq).1 n).trans (hf q hq hd)) hm

lemma divides {q P : ℕ} (hq : q ∈ pool P) : q ∣ P.factorial :=
  Nat.dvd_factorial (in_pool.mp hq).1.pos (in_pool.mp hq).2

def gap (P : ℕ) := P.factorial + P

lemma next_bound {P : ℕ} (h : Limited P) {n q : ℕ} (hq : q ∈ pool P)
    (hl : start P ≤ X n) (he : F n q = X n) :
    F (n+1) q ≤ X n + gap P := by
  let w := P.factorial * (X n / P.factorial + 1)
  have hw : X n < w := Nat.lt_mul_div_succ _ (Nat.factorial_pos P)
  have hw' : w ≤ X n + P.factorial := by
    unfold w
    rw [Nat.mul_add,mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  obtain ⟨hp,hq'⟩ := in_pool.mp hq
  have hd (p : ℕ) (hmem : p ∈ pool P) : p ∣ w := dvd_mul_of_dvd_left (divides hmem) _
  have hu : w+q ∉ terms n := by
    apply (unused h n (show start P ≤ w+q by omega)).mpr
    intro p hmem hdiv
    have hpq := (Nat.dvd_add_iff_right (hd p hmem)).mpr hdiv
    have heq := (Nat.prime_dvd_prime_iff_eq (in_pool.mp hmem).1 hp).mp hpq
    subst p
    omega
  have hu' : w+q ∉ terms (n+1) := by
    rw [terms_succ,List.mem_cons]
    exact fun h0 => h0.elim (fun h1 => (show w+q ≠ X n by omega) h1) hu
  have hb : F (n+1) q ≤ w+q :=
    (F_least _ hp).2 ⟨by omega,dvd_add (hd q hq) (dvd_refl q),hu'⟩
  unfold gap
  omega

lemma used_shift {P n m t c : ℕ} (h : Limited P) (ht : start P ≤ t)
    (hc : P.factorial ∣ c)
    (hf : ∀ q ∈ pool P, (F n q < t ∧ F m q < t+c) ∨ (t ≤ F n q ∧ F m q = F n q+c))
    (x : ℕ) (hx : t ≤ x) :
    x ∉ terms n ↔ x+c ∉ terms m := by
  rw [unused h n (ht.trans hx),unused h m (show start P ≤ x+c by omega)]
  constructor
  · intro hw q hq hdiv
    have hd := (Nat.dvd_add_iff_left ((divides hq).trans hc)).mpr hdiv
    have hqf := hw q hq hd
    rcases hf q hq with hl|hr <;> omega
  · intro hw q hq hdiv
    have hqf := hw q hq (dvd_add hdiv ((divides hq).trans hc))
    rcases hf q hq with hl|hr <;> omega

def Matched (P n m t c : ℕ) :=
  ∀ q ∈ pool P, (F n q < t ∧ F m q < t+c) ∨ (t ≤ F n q ∧ F m q = F n q+c)

lemma shift_next {P n m t c : ℕ} (h : Limited P) (ht : start P ≤ t)
    (hc : P.factorial ∣ c) (hf : Matched P n m t c)
    (htx : t ≤ X n) (he : X m = X n+c) : Matched P (n+1) (m+1) t c := by
  have ht0 : 0 < t := lt_of_lt_of_le (Nat.succ_pos _) ht
  have hu (x : ℕ) (hx : t ≤ x) : x ∉ terms (n+1) ↔ x+c ∉ terms (m+1) := by
    change x ∉ X n :: terms n ↔ x+c ∉ X m :: terms m
    simp only [List.mem_cons,not_or,he,add_left_inj,used_shift h ht hc hf x hx]
  intro q hq
  have hp := (in_pool.mp hq).1
  rcases hf q hq with ⟨hl,hl'⟩|⟨hl,hl'⟩
  · left
    rw [F_fixed hp (show F n q ≠ X n by omega),F_fixed hp (show F m q ≠ X m by omega)]
    exact ⟨hl,hl'⟩
  · have hnq := F_grow hp n
    have hmq := F_grow hp m
    obtain ⟨h0,h1,h2⟩ := (F_least (n+1) hp).1
    obtain ⟨h3,h4,h5⟩ := (F_least (m+1) hp).1
    have hv := (divides hq).trans hc
    have hb : F (m+1) q ≤ F (n+1) q + c :=
      (F_least _ hp).2 ⟨by omega,dvd_add h1 hv,(hu _ (by omega)).mp h2⟩
    have hk : F (m+1) q - c ∉ terms (n+1) := by
      apply (hu _ (by omega)).mpr
      rwa [Nat.sub_add_cancel (by omega)]
    have ha : F (n+1) q ≤ F (m+1) q - c :=
      (F_least _ hp).2 ⟨by omega,Nat.dvd_sub h4 hv,hk⟩
    exact Or.inr ⟨by omega,by omega⟩

lemma shift {P n m t c : ℕ} (h : Limited P) (hn : 3*P < n) (hm : 3*P < m)
    (ht : start P ≤ t) (hc : P.factorial ∣ c)
    (hS : S n % P.factorial = S m % P.factorial) (hf : Matched P n m t c) :
    (X n < t ↔ X m < t+c) ∧ (t ≤ X n → X m = X n+c ∧
      S (n+1) % P.factorial = S (m+1) % P.factorial ∧ Matched P (n+1) (m+1) t c) := by
  have same (q : ℕ) (hq : q ∈ pool P) : q ∣ S n ↔ q ∣ S m :=
    Nat.ModEq.dvd_iff hS (divides hq)
  obtain ⟨p,hp,hd,he⟩ := selected h hn
  obtain ⟨q,hq,hd',he'⟩ := selected h hm
  have h1 := best hm hp ((same p hp).mp hd)
  have h2 := best hn hq ((same q hq).mpr hd')
  have hp' := hf p hp
  have hq' := hf q hq
  refine ⟨by omega,?_⟩
  intro hl
  have hxm : X m = X n+c := by omega
  refine ⟨hxm,?_,shift_next h ht hc hf hl hxm⟩
  rw [S_succ,S_succ]
  have hx : X n ≡ X m [MOD P.factorial] := by
    rw [hxm]
    exact (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr (by simpa using hc)
  exact hx.add hS

theorem limited_period {P : ℕ} (h : Limited P) :
    ∃ n d c : ℕ, 0 < d ∧ 0 < c ∧ ∀ i ≥ n, X (i+d) = X i + c := by
  obtain ⟨N,hN⟩ := eventually_gt (start P)
  let B := N + start P + 3*P + 1
  have large (n : ℕ) (hn : B ≤ n) : start P ≤ X n :=
    (hN (n+1) (by omega)).le
  have valid (n : ℕ) (hn : B ≤ n) : 3*P < n := by omega
  have advance (n : ℕ) (hn : B ≤ n) (q : ℕ) (hq : q ∈ pool P) (he : F n q = X n) :
      F (n+1) q ≤ X n + gap P := next_bound h hq (large n hn) he
  let r : Run := {
    Q := pool P
    S := S
    X := X
    F := F
    M := P.factorial
    D := gap P
    B := B
    hm := Nat.factorial_pos P
    sel := by
      intro n hn
      obtain ⟨q,hq,_,he⟩ := selected h (valid n hn)
      exact ⟨q,hq,he⟩
    grow := fun n _ _ hq => F_grow (in_pool.mp hq).1 n
    step := by
      intro n hn q hq
      by_cases he : F n q = X n
      · exact Or.inr ⟨he,advance n hn q hq he⟩
      · exact Or.inl (F_fixed (in_pool.mp hq).1 he)
    jump := by
      intro n hn
      obtain ⟨q,hq,hd,he⟩ := selected h (valid n hn)
      have hd' : q ∣ S (n+1) := by
        rw [S_succ,he]
        exact dvd_add (F_least n (in_pool.mp hq).1).1.2.1 hd
      exact (best (valid (n+1) (by omega)) hq hd').trans (advance n hn q hq he.symm)
    later := by
      intro n t
      obtain ⟨j,hj⟩ := eventually_gt t
      exact ⟨j,(hj (n+j+1) (by omega)).le⟩
    transfer := fun n m _ _ hn hm ht hc hs hf =>
      shift h (valid n hn) (valid m hm) (by omega) hc hs hf
  }
  exact r.periodic

lemma limited_gap {P : ℕ} (h : Limited P) {p : ℕ} (hp : p.Prime) (hb : P < p) :
    ∃ N : ℕ, ∀ n ≥ N, ¬p ∣ S n := by
  obtain ⟨M,hM⟩ := eventually_gt p
  refine ⟨M+p,?_⟩
  intro n hn hd
  have hl : n+3 ≤ S n := lower n
  have hu : p ∉ terms n := by
    intro hm
    rcases mem_terms.mp hm with he | ⟨i,_,hi⟩
    · exact hp.ne_one he
    subst p
    exact hb.not_ge (h i hp)
  have he := (step n).2 p hp.pos hu (show p ≠ S n by omega)
    (gcd_gt_one_of_prime_dvd hp (dvd_refl p) hd (S_pos n))
  exact (hM (n+1) (by omega)).not_ge he

lemma schur (T : ℕ → ℕ) (n d C P : ℕ) (hd : 0 < d) (hc : 0 < C)
    (hS : StrictMono T) (hper : ∀ i ≥ n, T (i+d+1) - T (i+d) = T (i+1) - T i + C) :
    ∃ p : ℕ, p.Prime ∧ P < p ∧ ∀ N : ℕ, ∃ i ≥ N, p ∣ T i := by
  let A := T (n+d) - T n
  let B := d*C
  let V := T (n+d)
  have ha : 0 < A := Nat.sub_pos_of_lt (hS (by omega))
  have hb : 0 < B := Nat.mul_pos hd hc
  have hv : 0 < V := lt_of_le_of_lt (Nat.zero_le (T n)) (hS (by omega))
  have dif (j : ℕ) : T (n+j+d) = T (n+j) + A + j*C := by
    induction j with
    | zero =>
      have h := hS (show n < n+d by omega)
      unfold A
      simp only [add_zero,zero_mul]
      omega
    | succ j ih =>
      have h := hper (n+j) (by omega)
      have h1 := hS (show n+j < n+j+1 by omega)
      have h2 := hS (show n+j+d < n+j+d+1 by omega)
      rw [show n+(j+1)+d=n+j+d+1 by omega,show n+(j+1)=n+j+1 by omega,Nat.succ_mul]
      omega
  have block (t : ℕ) : T (n+d+2*t*d) = V + t*(2*A+B+2*t*B) := by
    induction t with
    | zero => simp [V]
    | succ t ih =>
      have h1 := dif (d+2*t*d)
      have h2 := dif (d+2*t*d+d)
      rw [show n+d+2*(t+1)*d=n+(d+2*t*d+d)+d by ring,h2,← add_assoc n (d+2*t*d) d,h1,
        ← add_assoc n d (2*t*d),ih]
      unfold B
      ring
  let t := V * P.factorial
  let E := 2*A+B+2*t*B
  have he : 0 < E := by unfold E; omega
  have hpos := Nat.mul_pos (Nat.factorial_pos P) he
  obtain ⟨p,hp,hdiv⟩ := Nat.exists_prime_and_dvd (show 1+P.factorial*E ≠ 1 by omega)
  have hpgt : P < p := by
    by_contra! hle
    have hpd : p ∣ P.factorial*E := dvd_mul_of_dvd_left (Nat.dvd_factorial hp.pos hle) _
    exact hp.not_dvd_one ((Nat.dvd_add_iff_left hpd).mpr hdiv)
  refine ⟨p,hp,hpgt,?_⟩
  intro N
  let u := t+N*p
  refine ⟨n+d+2*u*d,?_,?_⟩
  · have h1 := Nat.le_mul_of_pos_right N hp.pos
    have h2 := Nat.le_mul_of_pos_right (2*u) hd
    omega
  · rw [block]
    have heq : V+u*(2*A+B+2*u*B) =
        V*(1+P.factorial*E) + N*p*(2*A+B+2*(u+t)*B) := by
      unfold u E t
      ring
    rw [heq]
    exact dvd_add (dvd_mul_of_dvd_right hdiv _) (dvd_mul_of_dvd_left (dvd_mul_left p N) _)

theorem prime_terms (P : ℕ) : ∃ n : ℕ, 1 ≤ n ∧ (a n).Prime ∧ P < a n := by
  by_contra! h
  have hb : Limited P := by
    intro n hn
    have hw := h (n+2) (by omega)
    rw [a_add_two] at hw
    exact hw hn
  obtain ⟨n,d,C,hd,hC,hper⟩ := limited_period hb
  have stepDiff (i : ℕ) (hi : n ≤ i) :
      S (i+d+1) - S (i+d) = S (i+1) - S i + C := by
    rw [S_succ (i+d),S_succ i,hper i hi]
    omega
  obtain ⟨p,hp,hb',hv⟩ := schur S n d C P hd hC S_mono stepDiff
  obtain ⟨N,hN⟩ := limited_gap hb hp hb'
  obtain ⟨i,hi,hh⟩ := hv N
  exact hN i hi hh

end
end Greedy

theorem OMA.solution : OMA.R_oeis_a357735_R1_H2_R1.H2 := Greedy.prime_terms
