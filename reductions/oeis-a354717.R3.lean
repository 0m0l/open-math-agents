import OMAStatements.S_oeis_a354717

/-!
# A354717 via simultaneous powers

If m is missed, a single fixed pair p,q recurring on two parents
with an isolate coprime to m forces an entire grid for one prime r.
For every i,j > 0, m^i*r^j occurs between two core multiples of r
coprime to m, provided p,q exceed the initial exceptions. The same
r works for every i,j.

H1 concerns recurrence of two factors which may be different. For
example, it would follow from a positive upper density of blocks with
an isolate coprime to m and both parents O(N) in a prefix of length N,
by sieving each parent against a fixed finite subset of S.
H2 only needs one defect in the grid per prime on a divergent set.
It permits arbitrarily many small jumps and arbitrarily long finite
grids, in contrast to controlling the first pair as in #304114 and
the small compatible outputs of #325205.

The construction follows #163027 and the previous-slot observation
follows #325205. A root reduction can only import the statement.
Power argument from desk note #2916038. Source https://oeis.org/A354717.
-/

namespace OMA.R_oeis_a354717_R3
open OMA.S_oeis_a354717 Finset

def H1 : Prop :=
  ∀ a : ℕ → ℕ, LexLeast a → ∀ m : ℕ, 1 < m → ∀ S : Set ℕ,
    (∀ p ∈ S, Nat.Prime p) →
    (∀ C : ℕ, ∃ P : Finset ℕ, (∀ p ∈ P, p ∈ S) ∧
      (C : ℝ) < ∑ p ∈ P, (1 : ℝ) / p) →
    ∃ p ∈ S, ∃ q ∈ S, ∀ N : ℕ, ∃ k ≥ N, (a (4*k)).Coprime m ∧
      p ∣ a (4*k+1) ∧ q ∣ a (4*k+2)

def H2 : Prop :=
  ∀ a : ℕ → ℕ, LexLeast a → ∀ m : ℕ, 1 < m → ∀ B C : ℕ, ∃ P : Finset ℕ,
    (C : ℝ) < ∑ p ∈ P, (1 : ℝ) / p ∧
    ∀ p ∈ P, Nat.Prime p ∧ B < p ∧ ∃ d e : ℕ, 0 < d ∧ 0 < e ∧
      ¬ ∃ i ≥ 4, i%4 ≠ 0 ∧ a i = m^d*p^e ∧
        ∀ j : ℕ, j%4 ≠ 0 → j ≠ i → j ≤ i+2 → i ≤ j+2 →
          (∀ l, min i j < l → l < max i j → l%4 = 0) →
          (a j).Coprime m ∧ p ∣ a j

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

/-- The two immediate core neighbours are precisely the nonisolates
on each side within two positions and with no intervening core term. -/
lemma sides (ha : Valid a) (one : a 0 = 1) (hm : 1 < m)
    (no : ∀ t ≥ K, ¬ (∀ j < t, t ≤ j+3 →
      ((a j).Coprime m ↔ j%4 = 0 ∨ t%4 = 0)))
    (lo : K+4 ≤ i) (dv : m ∣ a i) :
    i%4 ≠ 0 ∧
    (∀ j : ℕ, j%4 ≠ 0 → j ≠ i → j ≤ i+2 → i ≤ j+2 →
      (∀ l, min i j < l → l < max i j → l%4 = 0) →
      (a j).Coprime m ∧ ¬ (a j).Coprime (a i)) := by
  have ci : i%4 ≠ 0 := by
    intro eq
    apply no i (by omega)
    intro j lt near
    exact iff_of_true (Nat.Coprime.of_dvd_right dv
      ((phase_rule ha one lt near).mpr (Or.inr eq))) (Or.inr eq)
  have free (j : ℕ) (z : j%4 = 0) (lo : i ≤ j+3) (hi : j ≤ i+3) :
      (a j).Coprime m := by
    apply Nat.Coprime.of_dvd_right dv
    rcases lt_or_ge j i with l|l
    · exact (phase_rule ha one l lo).mpr (Or.inl z)
    · exact ((phase_rule ha one (by omega : i < j) hi).mpr (Or.inr z)).symm
  refine ⟨ci,?_⟩
  intro j cj ne hi low next
  let t := if (max i j)%4 = 3 then max i j+2 else max i j+1
  have near : i < t ∧ t ≤ i+3 ∧ t%4 ≠ 0 ∧
      ∀ l < t, t ≤ l+3 → l%4 ≠ 0 → l = i ∨ l = j := by
    have mid := next (min i j + 1)
    unfold t
    split <;> refine ⟨by omega,by omega,by omega,?_⟩ <;> intros <;> omega
  constructor
  · by_contra bad
    apply no t (by omega)
    intro l lt close
    by_cases z : l%4 = 0
    · exact iff_of_true (free l z (by omega) (by omega)) (Or.inl z)
    · refine iff_of_false ?_ (not_or_intro z near.2.2.1)
      rcases near.2.2.2 l lt close z with rfl|rfl
      · exact Nat.not_coprime_of_dvd_of_dvd hm dv dvd_rfl
      · exact bad
  · intro h
    rcases lt_or_gt_of_ne ne with l|l
    · exact ((phase_rule ha one l (by omega)).mp h).elim cj ci
    · exact ((phase_rule ha one l (by omega)).mp h.symm).elim ci cj

/-- One missing configuration excludes a late slot whose last two
core terms both carry p and whose isolate avoids m. -/
lemma exclude (ha : Valid a) (one : a 0 = 1)
    (greed : ∀ n ≥ 4, ∀ x : ℕ, 0 < x → (∀ j < n, a j ≠ x) →
      (∀ j < n, n ≤ j+3 → ((a j).Coprime x ↔ j%4 = 0 ∨ n%4 = 0)) → a n ≤ x)
    (hm : 1 < m) (no : ∀ t ≥ K, ¬ (∀ j < t, t ≤ j+3 →
      ((a j).Coprime m ↔ j%4 = 0 ∨ t%4 = 0)))
    (pr : p.Prime) (past : ∀ j < K+4, a j < p)
    {d e : ℕ} (hd : 0 < d) (he : 0 < e)
    (gap : ¬ ∃ i ≥ 4, i%4 ≠ 0 ∧ a i = m^d*p^e ∧
        ∀ j : ℕ, j%4 ≠ 0 → j ≠ i → j ≤ i+2 → i ≤ j+2 →
          (∀ l, min i j < l → l < max i j → l%4 = 0) →
          (a j).Coprime m ∧ p ∣ a j)
    (lo : 4 ≤ n) (big : m^d*p^e < a n)
    (cand : ∀ j < n, n ≤ j+3 → ((a j).Coprime (m^d*p^e) ↔ j%4 = 0 ∨ n%4 = 0)) :
    False := by
  have hp : p ∣ m^d*p^e := dvd_mul_of_dvd_right (dvd_pow_self _ he.ne') _
  have used : ∃ i < n, a i = m^d*p^e := by
    by_contra! skip
    apply big.not_ge
    exact greed n lo _ (Nat.mul_pos (pow_pos (by omega) _) (pow_pos pr.pos _)) skip cand
  obtain ⟨i,_,eq⟩ := used
  have late : K+4 ≤ i := by
    by_contra! early
    apply (past i early).not_ge
    exact Nat.le_of_dvd (ha.2.1 i) (eq.symm ▸ hp)
  obtain ⟨ci,neigh⟩ := sides ha one hm no late
    (eq.symm ▸ dvd_mul_of_dvd_left (dvd_pow_self m hd.ne') (p^e))
  apply gap
  refine ⟨i,by omega,ci,eq,?_⟩
  intro j cj ne hi low next
  obtain ⟨free,hit⟩ := neigh j cj ne hi low next
  refine ⟨free,?_⟩
  by_contra bad
  apply hit
  rw [eq, Nat.coprime_mul_iff_right,Nat.coprime_pow_right_iff hd,
    Nat.coprime_pow_right_iff he]
  exact ⟨free,(pr.coprime_iff_not_dvd.mpr bad).symm⟩

/-- A recurrent pair of prime factors forces the powers of m times
their product at unbounded indices. -/
lemma spend (ha : Valid a) (one : a 0 = 1)
    (greed : ∀ n ≥ 4, ∀ x : ℕ, 0 < x → (∀ j < n, a j ≠ x) →
      (∀ j < n, n ≤ j+3 → ((a j).Coprime x ↔ j%4 = 0 ∨ n%4 = 0)) → a n ≤ x)
    (hm : 1 < m) (pp : p.Prime) (pq : q.Prime)
    (recurs : ∀ N : ℕ, ∃ k ≥ N, (a (4*k)).Coprime m ∧
      p ∣ a (4*k+1) ∧ q ∣ a (4*k+2)) (L : ℕ) :
    ∃ i ≥ L, ∃ d : ℕ, 0 < d ∧ a i = m^d*(p*q) := by
  let d := 1 + ∑ j : Fin L, a j.val
  have hd : 0 < d := Nat.add_pos_left (by decide) _
  obtain ⟨T,hT⟩ := Filter.eventually_atTop.1
    (ha.1.nat_tendsto_atTop.eventually_gt_atTop (m^d*(p*q)))
  obtain ⟨k,hk,cp,dp,dq⟩ := recurs (T+1)
  have used : ∃ i < 4*k+3, a i = m^d*(p*q) := by
    by_contra! skip
    apply (hT (4*k+3) (by omega)).not_ge
    apply greed _ (by omega) _ (Nat.mul_pos (pow_pos (by omega) _) (Nat.mul_pos pp.pos pq.pos)) skip
    intro j lt close
    have cases : j = 4*k ∨ j = 4*k+1 ∨ j = 4*k+2 := by omega
    rcases cases with rfl|rfl|rfl
    · have cp' := Nat.Coprime.of_dvd_right dp
        ((phase_rule ha one (by omega : 4*k < 4*k+1) (by omega)).mpr (Or.inl (by omega)))
      have cq' := Nat.Coprime.of_dvd_right dq
        ((phase_rule ha one (by omega : 4*k < 4*k+2) (by omega)).mpr (Or.inl (by omega)))
      exact iff_of_true ((cp.pow_right d).mul_right (cp'.mul_right cq')) (Or.inl (by omega))
    · exact iff_of_false (Nat.not_coprime_of_dvd_of_dvd pp.one_lt dp
        (dvd_mul_of_dvd_right (dvd_mul_right p q) _)) (by omega)
    · exact iff_of_false (Nat.not_coprime_of_dvd_of_dvd pq.one_lt dq
        (dvd_mul_of_dvd_right (dvd_mul_left q p) _)) (by omega)
  obtain ⟨i,_,eq⟩ := used
  refine ⟨i,?_,d,hd,eq⟩
  by_contra! early
  have hi : a i ≤ ∑ j : Fin L, a j.val := single_le_sum (f := fun j : Fin L => a j.val)
    (fun _ _ => Nat.zero_le _) (mem_univ ⟨i,early⟩)
  have large : d < m^d*(p*q) :=
    (Nat.lt_two_pow_self).trans_le ((Nat.pow_le_pow_left hm d).trans
      (Nat.le_mul_of_pos_right _ (Nat.mul_pos pp.pos pq.pos)))
  rw [← eq] at large
  unfold d at large
  omega

/-- The next core slot transfers a repeated product to a single prime. -/
lemma relay (ha : Valid a) (one : a 0 = 1)
    (hm : 1 < m) (no : ∀ t ≥ K, ¬ (∀ j < t, t ≤ j+3 →
      ((a j).Coprime m ↔ j%4 = 0 ∨ t%4 = 0)))
    (pp : p.Prime) (pq : q.Prime)
    (late : K+4 ≤ i) {f : ℕ} (hf : 0 < f) (eq : a i = m^f*(p*q)) :
    ∃ r : ℕ, (r = p ∨ r = q) ∧ ∃ t > i, ∀ d e : ℕ, 0 < d → 0 < e →
      ∀ j < t, t ≤ j+3 → ((a j).Coprime (m^d*r^e) ↔ j%4 = 0 ∨ t%4 = 0) := by
  have dv : m ∣ a i := eq.symm ▸ dvd_mul_of_dvd_left (dvd_pow_self _ hf.ne') _
  obtain ⟨ci,side⟩ := sides ha one hm no late dv
  let u := if i%4 = 1 then i-2 else i-1
  let t := if i%4 = 3 then i+2 else i+1
  have near : u < i ∧ i ≤ u+2 ∧ u%4 ≠ 0 ∧ i < t ∧ t ≤ i+2 ∧ t%4 ≠ 0 := by
    unfold u t; split_ifs <;> omega
  obtain ⟨free,hit⟩ := side u (by omega) (by omega) (by omega) (by omega)
    (by unfold u; split <;> intros <;> omega)
  have link : p ∣ a u ∨ q ∣ a u := by
    by_contra! miss
    rw [eq] at hit
    exact hit ((free.pow_right f).mul_right
      (((pp.coprime_iff_not_dvd.mpr miss.1).symm).mul_right
        (pq.coprime_iff_not_dvd.mpr miss.2).symm))
  obtain ⟨r,sr,pr,ru,ri⟩ : ∃ r : ℕ, (r = p ∨ r = q) ∧ r.Prime ∧ r ∣ a u ∧ r ∣ a i := by
    rw [eq]
    rcases link with h|h
    · exact ⟨p,Or.inl rfl,pp,h,dvd_mul_of_dvd_right (dvd_mul_right _ _) _⟩
    · exact ⟨q,Or.inr rfl,pq,h,dvd_mul_of_dvd_right (dvd_mul_left _ _) _⟩
  refine ⟨r,sr,t,by omega,?_⟩
  intro d e _ he j lt close
  by_cases z : j%4 = 0
  · have cp : (a j).Coprime (a i) := by
      rcases lt_or_ge j i with h|h
      · exact (phase_rule ha one h (by omega)).mpr (Or.inl z)
      · exact ((phase_rule ha one (by omega : i < j) (by omega)).mpr (Or.inr z)).symm
    exact iff_of_true (((Nat.Coprime.of_dvd_right dv cp).pow_right d).mul_right
      ((Nat.Coprime.of_dvd_right ri cp).pow_right e)) (Or.inl z)
  · have pair : j = u ∨ j = i := by
      unfold t at lt close; unfold u; split_ifs at * <;> omega
    have rj : r ∣ a j := by rcases pair with rfl|rfl <;> assumption
    exact iff_of_false (Nat.not_coprime_of_dvd_of_dvd pr.one_lt rj
      (dvd_mul_of_dvd_right (dvd_pow_self _ he.ne') _)) (by omega)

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
  let S := {p : ℕ | Nat.Prime p ∧ B < p ∧ ∃ d e : ℕ, 0 < d ∧ 0 < e ∧
      ¬ ∃ i ≥ 4, i%4 ≠ 0 ∧ a i = m^d*p^e ∧
        ∀ j : ℕ, j%4 ≠ 0 → j ≠ i → j ≤ i+2 → i ≤ j+2 →
          (∀ l, min i j < l → l < max i j → l%4 = 0) →
          (a j).Coprime m ∧ p ∣ a j}
  have div (C : ℕ) : ∃ P : Finset ℕ, (∀ p ∈ P, p ∈ S) ∧
      (C : ℝ) < ∑ p ∈ P, (1 : ℝ) / p := by
    obtain ⟨P,weight,all⟩ := sparse a ha m hm B C
    exact ⟨P,all,weight⟩
  obtain ⟨p,sp,q,sq,recurs⟩ := rich a ha m hm S (fun _ h => h.1) div
  have past {r : ℕ} (h : r ∈ S) (j : ℕ) (hj : j < K+4) : a j < r := by
    have upper : a j ≤ B := single_le_sum (f := fun i : Fin (K+4) => a i.val)
      (fun _ _ => Nat.zero_le _) (mem_univ ⟨j,hj⟩)
    exact upper.trans_lt h.2.1
  obtain ⟨d,e,hd,he,gap⟩ := sp.2.2
  obtain ⟨d',e',hd',he',gap'⟩ := sq.2.2
  obtain ⟨T,hT⟩ := Filter.eventually_atTop.1
    (ha.1.1.nat_tendsto_atTop.eventually_gt_atTop (max (m^d*p^e) (m^d'*q^e')))
  obtain ⟨i,late,f,hf,eqi⟩ := spend ha.1 one greed hm sp.1 sq.1 recurs (K+4+T)
  obtain ⟨r,sr,t,it,slot⟩ := relay ha.1 one hm no sp.1 sq.1 (by omega : K+4 ≤ i) hf eqi
  obtain ⟨big,big'⟩ := max_lt_iff.mp (hT t (by omega))
  rcases sr with rfl|rfl
  · exact exclude ha.1 one greed hm no sp.1 (past sp) hd he gap
      (by omega : 4 ≤ t) big (slot d e hd he)
  · exact exclude ha.1 one greed hm no sq.1 (past sq) hd' he' gap'
      (by omega : 4 ≤ t) big' (slot d' e' hd' he')

end OMA.R_oeis_a354717_R3
