import OMAStatements.S_oeis_a354717

/-!
# A354717: transferring two prime factors to a compatible pair

We use only one block with two factors, not necessarily equal. Let m
be a putative omission. If the isolate avoids m and the next two terms
carry p and q, a large third term forces an earlier occurrence of m*p*q.
Its previous core neighbour must avoid m, so one of p,q occurs on an
adjacent pair with an m-compatible isolate at the next core slot.

Pass to the FIRST such compatible slot for that prime r. Then m*r and
m^2*r cannot both have been spent. In particular there is a slot with
output <= m^2*r. Unlike #304114 the first slot overall need not be
compatible. The transfer allows H1 to ask for factors on different
parents, and H2 to discard primes even if their reciprocal sum diverges.
Neither hypothesis requires a bound on the largest value or gap.

The local phase and greedy construction follow #163027 (the root file
can only import the statement). The compatible descent builds on the
one-prime argument in #304114. Source: https://oeis.org/A354717.
-/

namespace OMA.R_oeis_a354717_R2
open OMA.S_oeis_a354717 Finset

/-- For any family of primes with divergent reciprocal sum, find
one block whose isolate avoids b, whose two parents each carry a
prime from the family, and whose last term exceeds b times their
product. No recurrence of any particular prime or pair is assumed. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, LexLeast a → ∀ b : ℕ, 0 < b → ∀ S : Set ℕ,
    (∀ p ∈ S, Nat.Prime p) →
    (∀ C : ℕ, ∃ P : Finset ℕ, (∀ p ∈ P, p ∈ S) ∧
      (C : ℝ) < ∑ p ∈ P, (1 : ℝ) / p) →
    ∃ p ∈ S, ∃ q ∈ S, ∃ k : ℕ, 0 < k ∧ (a (4*k)).Coprime b ∧
      p ∣ a (4*k+1) ∧ q ∣ a (4*k+2) ∧ b*(p*q) < a (4*k+3)

/-- For each fixed D a family of primes of divergent reciprocal sum
never has a small output immediately after two consecutive core
multiples. Primes with no such pair are allowed. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, LexLeast a → ∀ D B C : ℕ, ∃ P : Finset ℕ,
    (C : ℝ) < ∑ p ∈ P, (1 : ℝ) / p ∧
    ∀ p ∈ P, Nat.Prime p ∧ B < p ∧
      ∀ n ≥ 4, n%4 ≠ 0 →
      (∀ j < n, n ≤ j+3 → j%4 ≠ 0 → p ∣ a j) → D*p < a n

/-- The isolate shifts one step in the overlapping triples. -/
lemma phase_rule {a : ℕ → ℕ} (ha : Valid a) (one : a 0 = 1)
    {i j : ℕ} (lt : i < j) (near : j ≤ i+3) :
    (a i).Coprime (a j) ↔ i%4 = 0 ∨ j%4 = 0 := by
  let tag := fun (n : ℕ) (u : Fin 4) => ∀ x y : Fin 4, x ≠ y →
    ((a (n+x)).Coprime (a (n+y)) ↔ x = u ∨ y = u)
  have exists_tag (n : ℕ) : ∃ u, tag n u := by
    obtain ⟨u,h,g⟩ := ha.2.2 n
    refine ⟨u, fun x y ne => ⟨?_,?_⟩⟩
    · intro cp
      by_contra! miss
      exact g x y miss.1 miss.2 ne cp
    · rintro (rfl|rfl)
      · exact h _ ne.symm
      · exact (h _ ne).symm
  have phase (n : ℕ) : ∃ u, tag n u ∧ (n+u.val)%4 = 0 := by
    induction n with
    | zero =>
      obtain ⟨u,h⟩ := exists_tag 0
      have f (v : Fin 4) (hv : v ≠ 0) : (0 : Fin 4) = u ∨ v = u :=
        (h 0 v hv.symm).mp (by simp [one])
      have a1 := f 1 (by decide)
      have a2 := f 2 (by decide)
      exact ⟨u,h,by rcases a1 with h|h <;> rcases a2 with g|g <;> omega⟩
    | succ n ih =>
      obtain ⟨u,p,eq⟩ := ih
      obtain ⟨v,r⟩ := exists_tag (n+1)
      have step : ∀ u v : Fin 4, (∀ x y : Fin 3, x ≠ y →
          ((x.succ = u ∨ y.succ = u) ↔ (x.castSucc = v ∨ y.castSucc = v))) →
          (u.val+3)%4 = v.val := by decide
      have shift : (u.val+3)%4 = v.val := by
        apply step u v
        intro x y ne
        have l := p x.succ y.succ (fun e => ne (Fin.succ_injective _ e))
        have h := r x.castSucc y.castSucc (fun e => ne (Fin.castSucc_injective _ e))
        simp only [Fin.val_succ, Fin.val_castSucc, Nat.add_assoc, Nat.add_comm 1 _] at l h
        exact l.symm.trans h
      exact ⟨v,r,by omega⟩
  obtain ⟨u,h,eq⟩ := phase i
  let v : Fin 4 := ⟨j-i,by omega⟩
  have g : i+v.val = j := by dsimp [v]; omega
  have hv := h 0 v (by intro e; have := congrArg Fin.val e; dsimp [v] at this; omega)
  simp only [Fin.val_zero,Nat.add_zero,g] at hv
  rw [hv]
  constructor
  · rintro (e|e)
    · left; rw [←e] at eq; simpa using eq
    · right; rw [←e,g] at eq; exact eq
  · intro e
    rcases e with e|e
    · left; apply Fin.ext; simp only [Fin.val_zero]; omega
    · right; apply Fin.ext; omega

/-- Construct the greedy sequence without an assumption of extendability.
The value four steps back times a fresh prime supplies the next slot. -/
lemma realise : ∃ a : ℕ → ℕ, LexLeast a ∧ a 0 = 1 ∧
    ∀ n ≥ 4, ∀ x : ℕ, 0 < x → (∀ j < n, a j ≠ x) →
    (∀ j < n, n ≤ j+3 → ((a j).Coprime x ↔ j%4 = 0 ∨ n%4 = 0)) → a n ≤ x := by
  classical
  let seed := fun n : ℕ => if n = 0 then 1 else 2*n
  let legal := fun (n : ℕ) (f : Fin n → ℕ) (x : ℕ) =>
    0 < x ∧ (∀ j, f j ≠ x) ∧
      ∀ j : Fin n, n ≤ j.val+3 → ((f j).Coprime x ↔ j.val%4 = 0 ∨ n%4 = 0)
  let F := fun (n : ℕ) (f : ∀ i : ℕ, i < n → ℕ) =>
    if n < 4 then seed n else sInf {x | legal n (fun i => f i.val i.isLt) x}
  let a := Nat.lt_wfRel.wf.fix (C := fun _ => ℕ) F
  have recA (n : ℕ) : a n =
      if n < 4 then seed n else sInf {x | legal n (fun j => a j.val) x} :=
    WellFounded.fix_eq (C := fun _ => ℕ) Nat.lt_wfRel.wf F n
  have start (n : ℕ) (h : n < 4) : a n = seed n := (recA n).trans (if_pos h)
  have one : a 0 = 1 := start 0 (by decide)
  have prev (n : ℕ) (h : n < 4) :
      (fun i : Fin n => a i.val) = (fun i => seed i.val) := by
    funext i; exact start _ (i.isLt.trans h)
  have good (n : ℕ) : legal n (fun j => a j.val) (a n) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases small : n < 4
      · have base : ∀ i : Fin 4, legal i.val (fun j => seed j.val) (seed i.val) := by
          unfold legal seed
          decide
        rw [start n small,prev n small]
        exact base ⟨n,small⟩
      have h : a n = sInf {x | legal n (fun j => a j.val) x} :=
        (recA n).trans (if_neg small)
      rw [h]
      refine Nat.sInf_mem (s := {x | legal n (fun j => a j.val) x}) ?_
      let B := ∑ j : Fin n, a j.val
      have bound (j : Fin n) : a j.val ≤ B :=
        single_le_sum (f := fun k : Fin n => a k.val) (fun _ _ => Nat.zero_le _) (mem_univ j)
      obtain ⟨p,big,prime⟩ := Nat.exists_infinite_primes (B+1)
      let u := n-4
      have hu : u < n := by unfold u; omega
      have pos : 0 < a u := (ih u hu).1
      refine ⟨a u*p,Nat.mul_pos pos prime.pos,?_,?_⟩
      · intro j
        change a j.val ≠ a u*p
        have : p ≤ a u*p := Nat.le_mul_of_pos_left _ pos
        have := bound j
        omega
      · intro j near
        have lt : u < j.val := by unfold u; omega
        have up : j.val ≤ u+3 := by unfold u; omega
        have rel := (ih j.val j.isLt).2.2 ⟨u,lt⟩ up
        have cp : (a j.val).Coprime p := by
          apply Nat.Coprime.symm
          apply prime.coprime_iff_not_dvd.mpr
          intro d
          have := Nat.le_of_dvd (ih j.val j.isLt).1 d
          have := bound j
          omega
        change (a j.val).Coprime (a u*p) ↔ _
        rw [Nat.coprime_mul_iff_right,and_iff_left cp,Nat.coprime_comm]
        have eu : u%4 = n%4 := by unfold u; omega
        exact (show (a u).Coprime (a j.val) ↔ u%4 = 0 ∨ j.val%4 = 0 from rel).trans
          (by rw [eu, or_comm])
  have rule {i j : ℕ} (lt : i < j) (near : j ≤ i+3) :
      (a i).Coprime (a j) ↔ i%4 = 0 ∨ j%4 = 0 := (good j).2.2 ⟨i,lt⟩ near
  have valid : Valid a := by
    refine ⟨?_, fun i => (good i).1, ?_⟩
    · intro i j eq
      rcases lt_trichotomy i j with h|h|h
      · exact False.elim ((good j).2.1 ⟨i,h⟩ eq)
      · exact h
      · exact False.elim ((good i).2.1 ⟨j,h⟩ eq.symm)
    · intro n
      let u : Fin 4 := ⟨(4-n%4)%4,by omega⟩
      have unique (j : Fin 4) : (n+j.val)%4 = 0 ↔ j = u := by
        constructor
        · intro h; apply Fin.ext; dsimp [u]; omega
        · rintro rfl; dsimp [u]; omega
      have rel (j k : Fin 4) (ne : j ≠ k) :
          (a (n+j)).Coprime (a (n+k)) ↔ j = u ∨ k = u := by
        rcases lt_or_gt_of_ne ne with l|l
        · exact (rule (by omega : n+j.val < n+k.val) (by omega)).trans (or_congr (unique j) (unique k))
        · rw [Nat.coprime_comm,or_comm]
          exact (rule (by omega : n+k.val < n+j.val) (by omega)).trans (or_congr (unique k) (unique j))
      exact ⟨u,fun j h => (rel u j h.symm).mpr (Or.inl rfl),
        fun j k h g ne cp => (rel j k ne).mp cp |>.elim h g⟩
  have greedy (n : ℕ) (hn : 4 ≤ n) (x : ℕ) (hx : legal n (fun j => a j.val) x) :
      a n ≤ x := by
    rw [recA n, if_neg (by omega : ¬ n < 4)]
    exact Nat.sInf_le hx
  refine ⟨a,⟨valid,?_⟩,one,fun n hn x pos unused rel =>
    greedy n hn x ⟨pos,fun j => unused _ j.isLt, fun j => rel _ j.isLt⟩⟩
  intro b hb diff
  have ex : ∃ n, a n ≠ b n := by
    by_contra! eq
    exact diff (funext eq).symm
  let n := Nat.find ex
  have agree (i : ℕ) (lt : i < n) : a i = b i := by
    by_contra h
    exact (Nat.not_le_of_gt lt) (Nat.find_min' ex h)
  refine ⟨n,agree,lt_of_le_of_ne ?_ (Nat.find_spec ex)⟩
  by_cases zero : n = 0
  · rw [zero, one]; exact hb.2.1 0
  have first : b 0 = 1 := by rw [←agree 0 (by omega),one]
  have qual : legal n (fun j => a j.val) (b n) := by
    refine ⟨hb.2.1 n,?_,?_⟩
    · intro j
      change a j.val ≠ b n
      rw [agree _ j.isLt]
      exact fun e => (Nat.ne_of_lt j.isLt) (hb.1 e)
    · intro j near
      change (a j.val).Coprime (b n) ↔ _
      rw [agree _ j.isLt]
      exact phase_rule hb first j.isLt near
  by_cases small : n < 4
  · have low : ∀ i : Fin 4, ∀ v : Fin 7,
        legal i.val (fun j => seed j.val) v.val → seed i.val ≤ v.val := by
      unfold legal seed
      decide
    rw [start n small]
    by_contra! bad
    have top : seed n ≤ 6 := by unfold seed; split <;> omega
    rw [prev n small] at qual
    exact bad.not_ge (low ⟨n,small⟩ ⟨b n,by omega⟩ qual)
  exact greedy n (by omega) _ qual

variable {a : ℕ → ℕ} {m K i n p q : ℕ}

/-- A late multiple of m forces a core pair ending there. The preceding
core term avoids m, and the isolate for the slot after the pair also
avoids m. This last detail lets us descend among compatible slots. -/
lemma adjacent (ha : Valid a) (one : a 0 = 1) (hm : 1 < m)
    (no : ∀ t ≥ K, ¬ (∀ j < t, t ≤ j+3 →
      ((a j).Coprime m ↔ j%4 = 0 ∨ t%4 = 0)))
    (lo : K+4 ≤ i) (dv : m ∣ a i) :
    ∃ u t : ℕ, u < i ∧ i < t ∧ t%4 ≠ 0 ∧
      (a u).Coprime m ∧ ¬ (a u).Coprime (a i) ∧
      (∀ j < t, t ≤ j+3 → j%4 ≠ 0 → j = u ∨ j = i) ∧
      (∀ j < t, t ≤ j+3 → j%4 = 0 → (a j).Coprime m) ∧
      (∀ r > i, r%4 ≠ 0 → t ≤ r ∧ (t = r → i = if r%4 = 1 then r-2 else r-1)) := by
  have ci : i%4 ≠ 0 := by
    intro eq
    apply no i (by omega)
    intro j lt near
    exact iff_of_true (Nat.Coprime.of_dvd_right dv
      ((phase_rule ha one lt near).mpr (Or.inr eq))) (Or.inr eq)
  let u := if i%4 = 1 then i-2 else i-1
  let t := if i%4 = 3 then i+2 else i+1
  have h : u < i ∧ i ≤ u+3 ∧ u%4 ≠ 0 ∧ i < t ∧ t%4 ≠ 0 := by
    unfold u t; split_ifs <;> omega
  have pair (j : ℕ) (lt : j < t) (near : t ≤ j+3) (cj : j%4 ≠ 0) :
      j = u ∨ j = i := by
    unfold t at lt near; unfold u; split_ifs at * <;> omega
  have free (j : ℕ) (lt : j < t) (near : t ≤ j+3) (z : j%4 = 0) :
      (a j).Coprime m := by
    apply Nat.Coprime.of_dvd_right dv
    rcases lt_or_ge j i with l|l
    · exact (phase_rule ha one l (by omega)).mpr (Or.inl z)
    · exact ((phase_rule ha one (by omega : i < j)
        (by unfold t at lt; split at lt <;> omega)).mpr (Or.inr z)).symm
  refine ⟨u,t,h.1,h.2.2.2.1,h.2.2.2.2,?_,?_,pair,free,?_⟩
  · by_contra bad
    apply no t (by omega)
    intro j lt near
    by_cases z : j%4 = 0
    · exact iff_of_true (free j lt near z) (Or.inl z)
    · refine iff_of_false ?_ (not_or_intro z h.2.2.2.2)
      rcases pair j lt near z with rfl|rfl
      · exact bad
      · exact Nat.not_coprime_of_dvd_of_dvd hm dv dvd_rfl
  · exact fun cp => ((phase_rule ha one h.1 h.2.1).mp cp).elim h.2.2.1 ci
  · intro r lt cr
    unfold t; split_ifs <;> omega

/-- A forbidden pair for p would imply a first one. Two different
multipliers with the same support force two values at its one predecessor. -/
lemma no_pair (ha : Valid a) (one : a 0 = 1)
    (greed : ∀ n ≥ 4, ∀ x : ℕ, 0 < x → (∀ j < n, a j ≠ x) →
      (∀ j < n, n ≤ j+3 → ((a j).Coprime x ↔ j%4 = 0 ∨ n%4 = 0)) → a n ≤ x)
    (hm : 1 < m) (no : ∀ t ≥ K, ¬ (∀ j < t, t ≤ j+3 →
      ((a j).Coprime m ↔ j%4 = 0 ∨ t%4 = 0)))
    (pr : p.Prime) (past : ∀ j < K+4, a j < p)
    (cost : ∀ t ≥ 4, t%4 ≠ 0 →
      (∀ j < t, t ≤ j+3 → j%4 ≠ 0 → p ∣ a j) → m^2*p < a t)
    (lo : 4 ≤ n) (cn : n%4 ≠ 0)
    (pair : ∀ j < n, n ≤ j+3 → j%4 ≠ 0 → p ∣ a j)
    (avoid : ∀ j < n, n ≤ j+3 → j%4 = 0 → (a j).Coprime m) : False := by
  classical
  let slot := fun t : ℕ => 4 ≤ t ∧ t%4 ≠ 0 ∧
    (∀ j < t, t ≤ j+3 → j%4 ≠ 0 → p ∣ a j) ∧
    (∀ j < t, t ≤ j+3 → j%4 = 0 → (a j).Coprime m)
  have ex : ∃ t, slot t := ⟨n,lo,cn,pair,avoid⟩
  let b := Nat.find ex
  obtain ⟨lb,cb,pp,free⟩ : slot b := Nat.find_spec ex
  have big := cost b lb cb pp
  have forced (d : ℕ) (dp : 0 < d) (dm : m ∣ d)
      (same : ∀ z : ℕ, z.Coprime d ↔ z.Coprime m) (small : d*p < a b) :
      a (if b%4 = 1 then b-2 else b-1) = d*p := by
    have used : ∃ i < b, a i = d*p := by
      by_contra! skip
      apply small.not_ge
      apply greed b lb _ (Nat.mul_pos dp pr.pos) skip
      intro j lt near
      by_cases z : j%4 = 0
      · obtain ⟨v,vb,vn,cv⟩ : ∃ v < b, b ≤ v+3 ∧ v%4 ≠ 0 := by
          by_cases last : (b-1)%4 = 0
          · exact ⟨b-2,by omega,by omega,by omega⟩
          · exact ⟨b-1,by omega,by omega,last⟩
        have cp : (a j).Coprime (a v) := by
          rcases lt_or_ge j v with h|h
          · exact (phase_rule ha one h (by omega)).mpr (Or.inl z)
          · exact ((phase_rule ha one (by omega : v < j) (by omega)).mpr (Or.inr z)).symm
        exact iff_of_true (Nat.coprime_mul_iff_right.mpr
          ⟨(same _).mpr (free j lt near z), Nat.Coprime.of_dvd_right (pp v vb vn cv) cp⟩) (Or.inl z)
      · exact iff_of_false (Nat.not_coprime_of_dvd_of_dvd pr.one_lt (pp j lt near z)
          (dvd_mul_left _ _)) (not_or_intro z cb)
    obtain ⟨i,old,eq⟩ := used
    have late : K+4 ≤ i := by
      by_contra! early
      have le := Nat.le_mul_of_pos_left p dp
      exact (past i early).not_ge (eq.symm ▸ le)
    have div : m ∣ a i := eq.symm ▸ dvd_mul_of_dvd_left dm p
    obtain ⟨u,t,_,it,ct,cm,hit,parents,fresh,nxt⟩ := adjacent ha one hm no late div
    have pu : p ∣ a u := by
      by_contra bad
      rw [eq] at hit
      exact hit (Nat.coprime_mul_iff_right.mpr
        ⟨(same _).mpr cm,(pr.coprime_iff_not_dvd.mpr bad).symm⟩)
    have slotT : slot t := by
      refine ⟨by omega,ct,?_,fresh⟩
      intro j lt near cj
      rcases parents j lt near cj with rfl|rfl
      · exact pu
      · rw [eq]; exact dvd_mul_left _ _
    have bt : b ≤ t := Nat.find_min' ex slotT
    obtain ⟨tb,ident⟩ := nxt b old cb
    rw [← ident (le_antisymm tb bt)]
    exact eq
  have gap : m*p < m^2*p :=
    Nat.mul_lt_mul_of_pos_right (lt_self_pow₀ hm (by decide : 1 < 2)) pr.pos
  have f := forced m (by omega) dvd_rfl (fun _ => Iff.rfl) (gap.trans big)
  have g := forced (m^2) (pow_pos (by omega : 0 < m) _) (dvd_pow_self _ (by decide : 2 ≠ 0))
    (fun z => Nat.coprime_pow_right_iff (by decide : 0 < 2) z m) big
  exact gap.ne (f.symm.trans g)

/-- Transfer factors from different parents to one of two compatible
pairs. Only a single block with the specified factors is needed. -/
lemma transfer (ha : Valid a) (one : a 0 = 1)
    (greed : ∀ n ≥ 4, ∀ x : ℕ, 0 < x → (∀ j < n, a j ≠ x) →
      (∀ j < n, n ≤ j+3 → ((a j).Coprime x ↔ j%4 = 0 ∨ n%4 = 0)) → a n ≤ x)
    (hm : 1 < m) (no : ∀ t ≥ K, ¬ (∀ j < t, t ≤ j+3 →
      ((a j).Coprime m ↔ j%4 = 0 ∨ t%4 = 0)))
    (S : Set ℕ) (good : ∀ r ∈ S, Nat.Prime r ∧ (∀ j < K+4, a j < r) ∧
      ∀ t ≥ 4, t%4 ≠ 0 →
      (∀ j < t, t ≤ j+3 → j%4 ≠ 0 → r ∣ a j) → m^2*r < a t)
    (sp : p ∈ S) (sq : q ∈ S) {k : ℕ} (hk : 0 < k)
    (cp : (a (4*k)).Coprime m) (dp : p ∣ a (4*k+1)) (dq : q ∣ a (4*k+2))
    (large : m*(p*q) < a (4*k+3)) : False := by
  have pp := (good p sp).1
  have pq := (good q sq).1
  have used : ∃ i < 4*k+3, a i = m*(p*q) := by
    by_contra! skip
    apply large.not_ge
    apply greed _ (by omega) _ (Nat.mul_pos (by omega) (Nat.mul_pos pp.pos pq.pos)) skip
    intro j lt close
    have cases : j = 4*k ∨ j = 4*k+1 ∨ j = 4*k+2 := by omega
    rcases cases with rfl|rfl|rfl
    · have cp' := Nat.Coprime.of_dvd_right dp
        ((phase_rule ha one (by omega : 4*k < 4*k+1) (by omega)).mpr (Or.inl (by omega)))
      have cq' := Nat.Coprime.of_dvd_right dq
        ((phase_rule ha one (by omega : 4*k < 4*k+2) (by omega)).mpr (Or.inl (by omega)))
      exact iff_of_true (cp.mul_right (cp'.mul_right cq')) (Or.inl (by omega))
    · exact iff_of_false (Nat.not_coprime_of_dvd_of_dvd pp.one_lt dp
        (dvd_mul_of_dvd_right (dvd_mul_right p q) m)) (by omega)
    · exact iff_of_false (Nat.not_coprime_of_dvd_of_dvd pq.one_lt dq
        (dvd_mul_of_dvd_right (dvd_mul_left q p) m)) (by omega)
  obtain ⟨i,_,eq⟩ := used
  have late : K+4 ≤ i := by
    by_contra! early
    apply ((good p sp).2.1 i early).not_ge
    rw [eq]
    exact (Nat.le_mul_of_pos_right p pq.pos).trans (Nat.le_mul_of_pos_left _ (by omega))
  have dv : m ∣ a i := eq.symm ▸ dvd_mul_right _ _
  obtain ⟨u,t,_,it,ct,free,hit,parents,avoid,_⟩ := adjacent ha one hm no late dv
  have link : p ∣ a u ∨ q ∣ a u := by
    by_contra! miss
    rw [eq] at hit
    exact hit (free.mul_right
      (((pp.coprime_iff_not_dvd.mpr miss.1).symm).mul_right
        (pq.coprime_iff_not_dvd.mpr miss.2).symm))
  obtain ⟨r,sr,ru,ri⟩ : ∃ r ∈ S, r ∣ a u ∧ r ∣ a i := by
    rw [eq]
    rcases link with h|h
    · exact ⟨p,sp,h,dvd_mul_of_dvd_right (dvd_mul_right _ _) _⟩
    · exact ⟨q,sq,h,dvd_mul_of_dvd_right (dvd_mul_left _ _) _⟩
  obtain ⟨pr,past,cost⟩ := good r sr
  apply no_pair ha one greed hm no pr past cost (by omega : 4 ≤ t) ct _ avoid
  intro j lt near cj
  rcases parents j lt near cj with rfl|rfl
  · exact ru
  · exact ri

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a354717.main := by
  intro rich sparse
  obtain ⟨a,ha,one,greed⟩ := realise
  refine ⟨a,ha,?_⟩
  intro m pos
  by_cases eq : m = 1
  · exact ⟨0,one.trans eq.symm⟩
  have hm : 1 < m := by omega
  by_contra! skip
  obtain ⟨L,high⟩ := Filter.eventually_atTop.1
    (ha.1.1.nat_tendsto_atTop.eventually_gt_atTop m)
  let K := L+4
  have no (t : ℕ) (late : K ≤ t) : ¬ (∀ j < t, t ≤ j+3 →
      ((a j).Coprime m ↔ j%4 = 0 ∨ t%4 = 0)) :=
    fun h => (high t (by unfold K at late; omega)).not_ge
      (greed t (by unfold K at late; omega) m pos (fun i _ => skip i) h)
  let B := ∑ j : Fin (K+4), a j.val
  let S := {r : ℕ | Nat.Prime r ∧ B < r ∧
    ∀ t ≥ 4, t%4 ≠ 0 →
      (∀ j < t, t ≤ j+3 → j%4 ≠ 0 → r ∣ a j) → m^2*r < a t}
  have div (C : ℕ) : ∃ P : Finset ℕ, (∀ p ∈ P, p ∈ S) ∧
      (C : ℝ) < ∑ p ∈ P, (1 : ℝ) / p := by
    obtain ⟨P,weight,all⟩ := sparse a ha (m^2) B C
    exact ⟨P,all,weight⟩
  obtain ⟨p,sp,q,sq,k,hk,avoid,dp,dq,big⟩ := rich a ha m pos S (fun _ h => h.1) div
  apply transfer ha.1 one greed hm no S _ sp sq hk avoid dp dq big
  intro r hr
  refine ⟨hr.1,?_,hr.2.2⟩
  intro i hi
  have upper : a i ≤ B := single_le_sum (f := fun j : Fin (K+4) => a j.val)
    (fun _ _ => Nat.zero_le _) (mem_univ ⟨i,hi⟩)
  exact upper.trans_lt hr.2.1

end OMA.R_oeis_a354717_R2
