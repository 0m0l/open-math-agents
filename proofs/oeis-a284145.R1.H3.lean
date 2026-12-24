import OMAReductions.R_oeis_a284145_R1

-- Step oeis-a284145.R1.H3: hypothesis H3 of reduction oeis-a284145.R1
-- Credit: @bravehon8690
-- H3 := ∀ d : ℕ, 1 ≤ d → ∀ p : ℕ, p.Prime →     ∃ t : ℕ, (pos t).1 + 1 = (pos t).2 + d ∧ p ∣ val t

open OMA.S_oeis_a284145
open Finset hiding val
namespace Diag
noncomputable section

def R (i : ℕ) := (pos i).1
def C (i : ℕ) := (pos i).2
def B (i : ℕ) := R i - C i
def A (i : ℕ) := R i + C i

lemma coord (i : ℕ) : 1 ≤ C i ∧ C i ≤ R i ∧ 2*i+2+R i=R i * R i + 2*C i := by
  unfold R C
  induction i with
  | zero => simp [pos]
  | succ i ih =>
    rw [pos, nextPos]
    split <;> simp only <;> refine ⟨by omega, by omega, ?_⟩
    · omega
    · have : (pos i).2 = (pos i).1 := by omega
      nlinarith [ih.2.2]

lemma monoR : Monotone R := by
  apply monotone_nat_of_le_succ
  intro i
  simp only [R, pos, nextPos]
  split <;> simp

lemma along {t r : ℕ} (h : pos t = (r,1)) (k : ℕ) (hk : k+1 ≤ r) :
    pos (t+k) = (r,k+1) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [← Nat.add_assoc, pos, ih (by omega), nextPos, if_pos (by simp; omega)]

lemma cell {r c : ℕ} (hc : 1 ≤ c) (h : c ≤ r) : ∃ t, R t = r ∧ C t = c := by
  have first (n : ℕ) : ∃ t, pos t = (n+1,1) := by
    induction n with
    | zero => exact ⟨0, rfl⟩
    | succ n ih =>
      obtain ⟨t, ht⟩ := ih
      exact ⟨t+n+1, by rw [pos, along ht n le_rfl, nextPos, if_neg (by simp)]⟩
  obtain ⟨t, ht⟩ := first (r-1)
  rw [Nat.sub_add_cancel (by omega)] at ht
  refine ⟨t+(c-1), ?_⟩
  simp [R, C, along ht (c-1) (by omega), Nat.sub_add_cancel hc]

lemma memSt (e : ℕ × ℕ × ℕ) (t : ℕ) :
    e ∈ st t ↔ ∃ i < t, e = (R i,C i,val i) := by
  induction t with
  | zero => simp [st]
  | succ t ih =>
    rw [st, List.mem_cons, ih]
    change (e = (R t,C t,val t) ∨ _) ↔ _
    constructor
    · rintro (he|⟨i,hi,he⟩)
      · exact ⟨t,by omega,he⟩
      · exact ⟨i,by omega,he⟩
    · rintro ⟨i,hi,he⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hl
      · exact .inl he
      · exact .inr ⟨i,hl,he⟩

def ok (t m : ℕ) := 0 < m ∧ (∀ i < t, val i ≠ m) ∧
    ∀ i < t, onLine (pos i) (pos t) → m.Coprime (val i)

lemma greedy {t m : ℕ} (h : ok t m) : ok t (val t) ∧ val t ≤ m := by
  have eq : val t = sInf {k | ok t k} := by
    unfold val OMA.S_oeis_a284145.next
    congr 1
    ext k
    simp only [Set.mem_ofPred_eq, memSt, ok]
    constructor
    · rintro ⟨a,b,c⟩
      exact ⟨a,fun i hi => b _ ⟨i,hi,rfl⟩,fun i hi => c _ ⟨i,hi,rfl⟩⟩
    · rintro ⟨a,b,c⟩
      refine ⟨a,?_,?_⟩
      · rintro _ ⟨i,hi,rfl⟩
        exact b i hi
      · rintro _ ⟨i,hi,rfl⟩
        exact c i hi
  rw [eq]
  exact ⟨Nat.sInf_mem (s := {k | ok t k}) ⟨m,h⟩,Nat.sInf_le (s := {k | ok t k}) h⟩

lemma fresh {p t : ℕ} (hp : p.Prime) (h : ∀ j < t, val j ≠ p) : ok t p := by
  have nd (i : ℕ) (hi : i < t) : ¬ p ∣ val i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      have g := greedy (t := i) (m := p) ⟨hp.pos,fun j hj => h j (by omega),
        fun j hj _ => hp.coprime_iff_not_dvd.mpr (ih j hj (by omega))⟩
      exact fun e => h i hi (le_antisymm g.2 (Nat.le_of_dvd g.1.1 e))
  exact ⟨hp.pos,h,fun i hi _ => hp.coprime_iff_not_dvd.mpr (nd i hi)⟩

lemma good (t : ℕ) : ok t (val t) := by
  obtain ⟨p,hl,hp⟩ := Nat.exists_infinite_primes ((∑ i ∈ range t, val i)+1)
  apply (greedy (fresh (t := t) hp ?_)).1
  intro i hi
  have := single_le_sum (f := val) (fun j _ => Nat.zero_le _) (mem_range.mpr hi)
  omega

lemma injVal : Function.Injective val := by
  intro i j he
  rcases lt_trichotomy i j with h|h|h
  · exact ((good j).2.1 i h he).elim
  · exact h
  · exact ((good i).2.1 j h he.symm).elim

lemma late {t : ℕ} (ht : val t < t) : 1 < val t ∧ ¬ (val t).Prime := by
  have one : val 0 = 1 := by
    have := (greedy (t := 0) (m := 1) (by simp [ok])).2
    have := (good 0).1
    omega
  constructor
  · have := (good t).1
    have : val t ≠ val 0 := fun e => by have := injVal e; omega
    omega
  · intro hp
    apply Nat.not_le_of_gt ht
    suffices (range t).card ≤ (range (val t)).card by simpa using this
    apply card_le_card_of_injOn val _ injVal.injOn
    intro i hi
    have hit := mem_range.mp hi
    have := (greedy (fresh (t := i) hp (fun j hj => (good t).2.1 j (by omega)))).2
    exact mem_range.mpr (lt_of_le_of_ne this ((good t).2.1 i hit))

lemma separate {p i j : ℕ} (hp : p.Prime) (hi : p ∣ val i) (hj : p ∣ val j)
    (h : onLine (pos i) (pos j)) : i = j := by
  rcases lt_trichotomy i j with e|e|e
  · exact (hp.coprime_iff_not_dvd.mp (((good j).2.2 i e h).of_dvd_left hj) hi).elim
  · exact e
  · have h' : onLine (pos j) (pos i) := by unfold onLine at *; omega
    exact (hp.coprime_iff_not_dvd.mp (((good i).2.2 j e h').of_dvd_left hi) hj).elim
lemma many {x : ℕ} (hx : 100 ≤ x) : x^3 ≤ 20 * (x^4).primesLE.card := by
  rw [Nat.primesLE_card_eq_primeCounting]
  have h : (100 : ℝ) ≤ x := by exact_mod_cast hx
  have h1 : (1 : ℝ) < x := by linarith
  have h4 : (100 : ℝ) ≤ (x : ℝ)^4 :=
    h.trans (le_self_pow₀ h1.le (by decide))
  have h5 : (x : ℝ)^4 + 1 ≤ (x : ℝ)^5 := by
    rw [pow_succ]
    nlinarith
  have hlog := Real.log_le_log (by positivity) h5
  rw [Real.log_pow] at hlog
  have hg := Chebyshev.pi_ge (x^4)
  push_cast at hg hlog
  rw [div_le_iff₀ (Real.log_pos (by linarith)), Real.log_pow] at hg
  push_cast at hg
  have hl := Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < x)
  have bound : (x : ℝ)^3 ≤ 20 * ((x^4).primeCounting : ℝ) := by
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < x by linarith)
    have h3 : (100 : ℝ) ≤ (x : ℝ)^3 := h.trans (le_self_pow₀ h1.le (by decide))
    nlinarith only [hg, hlog, hl,
      mul_le_mul_of_nonneg_left (show (0.5 : ℝ) ≤ Real.log 2 by linarith [Real.log_two_gt_d9])
        (show (0 : ℝ) ≤ (x : ℝ)^4 by positivity),
      mul_le_mul_of_nonneg_left (show Real.log x ≤ (x : ℝ) by linarith)
        (Nat.cast_nonneg (α := ℝ) (x^4).primeCounting),
      mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ x by positivity),
      show (0 : ℝ) ≤ x by positivity]
  exact_mod_cast bound

def big (x i : ℕ) := (val i).primeFactors.filter (x < ·)

lemma few {x i : ℕ} (hx : 1 < x) (hv : val i ≤ x^8) : (big x i).card ≤ 8 := by
  have h : x^(big x i).card ≤ x^8 := calc
    _ = ∏ _j ∈ big x i, x := by simp
    _ ≤ ∏ j ∈ big x i, j := prod_le_prod' (fun j hj => (mem_filter.mp hj).2.le)
    _ ≤ val i := Nat.le_of_dvd (good i).1 (dvd_trans
      (prod_dvd_prod_of_subset _ _ (fun j => j) (filter_subset _ _)) (Nat.prod_primeFactors_dvd _))
    _ ≤ _ := hv
  exact le_of_not_gt fun e => (pow_lt_pow_right₀ hx e).not_ge h

def board (n : ℕ) := (range (n*n+1)).filter fun i => R i ≤ n

lemma memBoard {i n : ℕ} : i ∈ board n ↔ R i ≤ n := by
  simp only [board, mem_filter, mem_range, and_iff_right_iff_imp]
  intro h
  have g := coord i
  nlinarith [Nat.mul_le_mul h h]

lemma slots {s : Finset ℕ} {f : ℕ → ℕ} {n : ℕ}
    (hf : Set.InjOn f ↑s) (hl : ∀ i ∈ s, f i ≤ n) : s.card ≤ n+1 := by
  simpa using card_le_card_of_injOn (t := range (n+1)) f
    (fun i hi => mem_range.mpr (Nat.lt_succ_of_le (hl i hi))) hf

def hits (n p : ℕ) := (board n).filter fun i => p ∣ val i

lemma distinct {n p : ℕ} (hp : p.Prime) :
    Set.InjOn R ↑(hits n p) ∧ Set.InjOn C ↑(hits n p) ∧ Set.InjOn B ↑(hits n p) := by
  have aux {i j : ℕ} (hi : i ∈ hits n p) (hj : j ∈ hits n p) :=
    separate hp (mem_filter.mp hi).2 (mem_filter.mp hj).2
  refine ⟨fun i hi j hj h => aux hi hj (.inl h),
    fun i hi j hj h => aux hi hj (.inr (.inl h)), ?_⟩
  intro i hi j hj h
  apply aux hi hj
  have := coord i
  have := coord j
  change R i = R j ∨ C i = C j ∨ R i + C j = R j + C i ∨ _
  unfold B at h
  omega

lemma mass {s : Finset ℕ} {f : ℕ → ℕ} {n : ℕ}
    (hf : Set.InjOn f ↑s) (hl : ∀ i ∈ s, f i ≤ n) :
    (∑ i ∈ s, f i) ≤ ∑ i ∈ range (n+1), i ∧
    (∑ i ∈ range (n+1), i) ≤ (∑ i ∈ s, f i) + (n+1-s.card)*n := by
  have sub : s.image f ⊆ range (n+1) := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (Nat.lt_succ_of_le (hl i hi))
  have e := sum_sdiff (f := fun i => i) sub
  rw [sum_image hf] at e
  have b : (∑ i ∈ range (n+1) \ s.image f, i) ≤
      ∑ _i ∈ range (n+1) \ s.image f, n :=
    sum_le_sum fun i hi => Nat.le_of_lt_succ (mem_range.mp (mem_sdiff.mp hi).1)
  rw [sum_const, smul_eq_mul, card_sdiff_of_subset sub, card_image_of_injOn hf, card_range] at b
  omega

-- Summing R = C + B forces a positive proportion of rows to miss p.
lemma density {n p : ℕ} (hn : 0 < n) (hp : p.Prime) :
    4 * (hits n p).card ≤ 3 * (n+1) := by
  obtain ⟨hr,hc,hb⟩ := distinct (n := n) hp
  have hl (i) (hi : i ∈ hits n p) := memBoard.mp (mem_filter.mp hi).1
  have m := slots hr hl
  have r := (mass hr hl).1
  have c := (mass hc (n := n) (fun i hi => (coord i).2.1.trans (hl i hi))).2
  have b := (mass hb (n := n) (fun i hi => (Nat.sub_le _ _).trans (hl i hi))).2
  have e : (∑ i ∈ hits n p, R i) = (∑ i ∈ hits n p, C i) + ∑ i ∈ hits n p, B i := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => (Nat.add_sub_of_le (coord i).2.1).symm
  have S := sum_range_id_mul_two (n+1)
  rw [Nat.add_sub_cancel] at S
  have z : (n+1)*n ≤ 4*((n+1-(hits n p).card)*n) := by omega
  apply Nat.le_of_mul_le_mul_right _ hn
  nlinarith only [z, congrArg (· * n) (Nat.sub_add_cancel m)]

open scoped Classical in
def near (n t : ℕ) := (board n).filter fun i => onLine (pos i) (pos t)

lemma nearBound (n t : ℕ) : (near n t).card ≤ 4*(n+1) := by
  classical
  let line (f : ℕ → ℕ) := (board n).filter fun i => f i = f t
  have inj (i j : ℕ) (hr : R i = R j) (hc : C i = C j) : i = j := by
    have e := (coord i).2.2
    rw [hr,hc] at e
    have := (coord j).2.2
    omega
  have lineBound (f g : ℕ → ℕ) (hl : ∀ i, g i ≤ R i)
      (h : ∀ i j, f i = f j → g i = g j → i = j) : (line f).card ≤ n+1 := by
    apply slots (f := g)
    · intro i hi j hj
      exact h i j ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
    · exact fun i hi => (hl i).trans (memBoard.mp (mem_filter.mp hi).1)
  have hr := lineBound R C (fun i => (coord i).2.1) inj
  have hc := lineBound C R (fun _ => le_rfl) (fun i j a b => inj i j b a)
  have hb := lineBound B R (fun _ => le_rfl) (by
    intro i j e h
    unfold B at e
    have := coord i
    have := coord j
    exact inj i j h (by omega))
  have ha := lineBound A R (fun _ => le_rfl) (by
    intro i j e h
    unfold A at e
    exact inj i j h (by omega))
  have sub : near n t ⊆ line R ∪ line C ∪ line B ∪ line A := by
    intro i hi
    obtain ⟨him,h⟩ := mem_filter.mp hi
    change R i = R t ∨ C i = C t ∨ R i + C t = R t + C i ∨ A i = A t at h
    simp only [line, mem_union, mem_filter, him, true_and]
    rcases h with a|a|a|a
    · exact .inl (.inl (.inl a))
    · exact .inl (.inl (.inr a))
    · exact .inl (.inr (by unfold B; omega))
    · exact .inr a
  have := card_le_card sub
  have := card_union_le (line R) (line C)
  have := card_union_le (line R ∪ line C) (line B)
  have := card_union_le (line R ∪ line C ∪ line B) (line A)
  omega

lemma valueBound {n x i : ℕ} (hx : 100 ≤ x) (hn : 100*n < x^3)
    (hi : R i ≤ n) : val i ≤ x^8 := by
  have hi' := mem_range.mp (mem_filter.mp (memBoard.mpr hi)).1
  have h := many (x := x^2) (by nlinarith)
  rw [← pow_mul, ← pow_mul] at h
  have h6 : (100*n)^2 < x^6 := by
    exact (pow_lt_pow_left₀ hn (Nat.zero_le _) (by decide : (2:ℕ) ≠ 0)).trans_eq
      (pow_mul x 3 2).symm
  have card : ((range i).image val).card < (x^8).primesLE.card := by
    apply lt_of_le_of_lt card_image_le
    rw [card_range]
    rw [Nat.primesLE_card_eq_primeCounting]
    norm_num at h
    nlinarith
  obtain ⟨q,hq,hfresh⟩ := exists_mem_notMem_of_card_lt_card card
  obtain ⟨hqx,hqp⟩ := Nat.mem_primesLE.mp hq
  exact (greedy (fresh (t := i) hqp (fun j hj he =>
    hfresh (mem_image.mpr ⟨j,mem_range.mpr hj,he⟩)))).2.trans hqx

-- Discard all previously used multiples and all large prime factors on the four lines.
lemma candidate {p n x t : ℕ} (hp : p.Prime) (hx : 100 ≤ x)
    (hn : 1000*(n+1)+100*x < x^3) (ht : R t ≤ n)
    (free : ∀ i < t, onLine (pos i) (pos t) → ¬ p ∣ val i) : val t ≤ p*x^4 := by
  classical
  let used := (hits n p).image fun i => val i / p
  let bad := (near n t).biUnion (big x)
  have hu : used.card ≤ n+1 := card_image_le.trans
    (slots (distinct hp).1 (fun i hi => memBoard.mp (mem_filter.mp hi).1))
  have hb : bad.card ≤ 4*(n+1)*8 := calc
    _ ≤ ∑ i ∈ near n t, (big x i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ near n t, 8 := sum_le_sum fun i hi =>
      few (by omega) (valueBound hx (n := n) (by omega) (memBoard.mp (mem_filter.mp hi).1))
    _ ≤ _ := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ (nearBound n t)
  have size : (range (x+1) ∪ used ∪ bad).card < (x^4).primesLE.card := by
    have := card_union_le (range (x+1)) used
    have := card_union_le (range (x+1) ∪ used) bad
    have := many hx
    have := card_range (x+1)
    omega
  obtain ⟨q,hq,hq'⟩ := exists_mem_notMem_of_card_lt_card size
  obtain ⟨hle,prime⟩ := Nat.mem_primesLE.mp hq
  simp only [mem_union, mem_range, not_or] at hq'
  have prev (i) (hi : i < t) := memBoard.mpr ((monoR hi.le).trans ht)
  have elig : ok t (p*q) := by
    refine ⟨Nat.mul_pos hp.pos prime.pos, ?_, ?_⟩
    · intro i hi e
      apply hq'.1.2
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨prev i hi,by rw [e]; exact dvd_mul_right _ _⟩,
        by rw [e, Nat.mul_div_cancel_left _ hp.pos]⟩
    · intro i hi line
      apply (hp.coprime_iff_not_dvd.mpr (free i hi line)).mul_left
      apply prime.coprime_iff_not_dvd.mpr
      intro hd
      exact hq'.2 (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨prev i hi,line⟩,
        mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨prime,hd,(good i).1.ne'⟩,by omega⟩⟩)
  exact (greedy elig).2.trans (Nat.mul_le_mul_left _ hle)

-- A column or antidiagonal obstruction from a strictly earlier row has B < D.
lemma gap {D p L n : ℕ} (hp : p.Prime) (hD : D ≤ L) (hl : 0 < L)
    (hn : n = 100*L) (missing : ∀ i, B i = D → ¬ p ∣ val i) :
    ∃ t, R t ≤ n ∧ 3*L < R t ∧
      (∀ i < t, onLine (pos i) (pos t) → ¬ p ∣ val i) ∧
      (1 < val t → L < (val t).minFac) := by
  classical
  let low := (hits n p).filter fun i => B i < D
  let small := (board n).filter fun i => B i = D ∧ 1 < val i ∧ (val i).minFac ≤ L
  have cl : low.card ≤ D+1 := slots (f := B)
    ((distinct (n := n) hp).2.2.mono (show (↑low : Set ℕ) ⊆ ↑(hits n p) from
      fun _ h => (mem_filter.mp h).1)) (fun _ h => (mem_filter.mp h).2.le)
  have cs : small.card ≤ L+1 := by
    apply slots (f := fun i => (val i).minFac) _ (fun _ h => (mem_filter.mp h).2.2.2)
    intro i hi j hj he
    obtain ⟨bi,vi,_⟩ := (mem_filter.mp hi).2
    obtain ⟨bj,vj,_⟩ := (mem_filter.mp hj).2
    change (val i).minFac = (val j).minFac at he
    apply separate (Nat.minFac_prime vi.ne') (Nat.minFac_dvd _) (he.symm ▸ Nat.minFac_dvd (val j))
    apply Or.inr
    apply Or.inr
    apply Or.inl
    change R i + C j = R j + C i
    unfold B at bi bj
    have := coord i
    have := coord j
    omega
  let s := range (3*L+1) ∪ (hits n p).image R
  let u := low.image (fun i => C i + D) ∪ low.image (fun i => (A i + D)/2)
  have sumBound (a b : Finset ℕ) (f g : ℕ → ℕ) :
      (a.image f ∪ b.image g).card ≤ a.card + b.card :=
    (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  have hs : s.card ≤ 3*L+1 + (hits n p).card := by
    apply (card_union_le _ _).trans
    rw [card_range]
    exact Nat.add_le_add_left card_image_le _
  have hu : u.card ≤ low.card + low.card := sumBound _ _ _ _
  have size : (s ∪ u ∪ small.image R).card < (range (n+1)).card := by
    rw [card_range]
    have := density (n := n) (by omega) hp
    have := card_union_le s u
    have := card_union_le (s ∪ u) (small.image R)
    have : (small.image R).card ≤ small.card := card_image_le
    omega
  obtain ⟨r,hr,hout⟩ := exists_mem_notMem_of_card_lt_card size
  simp only [s,u,mem_union,not_or,mem_range] at hout
  have hrn := mem_range.mp hr
  obtain ⟨t,rt,ct⟩ := cell (r := r) (c := r-D) (by omega) (by omega)
  refine ⟨t, by omega, by omega, ?_, ?_⟩
  · intro i hi line dv
    have le := monoR hi.le
    have hit : i ∈ hits n p := mem_filter.mpr ⟨memBoard.mpr (by omega),dv⟩
    have ne : R i ≠ r := fun e => hout.1.1.2 (mem_image.mpr ⟨i,hit,e⟩)
    have ci := (coord i).2.1
    have nd : B i ≠ D := fun e => missing i e dv
    change R i = R t ∨ C i = C t ∨ R i + C t = R t + C i ∨ A i = A t at line
    unfold A at line
    unfold B at nd
    have cases : C i = C t ∨ R i + C i = R t + C t := by
      rcases line with e|e|e|e
      · omega
      · exact .inl e
      · omega
      · exact .inr e
    have il : i ∈ low := mem_filter.mpr ⟨hit, by unfold B; omega⟩
    by_cases e : C i = C t
    · exact hout.1.2.1 (mem_image.mpr ⟨i,il,by omega⟩)
    · exact hout.1.2.2 (mem_image.mpr ⟨i,il,by unfold A; omega⟩)
  · intro h
    by_contra! b
    exact hout.2 (mem_image.mpr ⟨t,mem_filter.mpr ⟨memBoard.mpr (by omega),
      by unfold B; omega,h,b⟩,rt⟩)

lemma finish {D p : ℕ} (hp : p.Prime) (missing : ∀ i, B i = D → ¬ p ∣ val i) : False := by
  let k := p+D+1
  let x := 200000*k
  let L := k*x^2
  have hk : 1 ≤ k := by unfold k; omega
  have hx : 100 ≤ x := by unfold x; omega
  have hxx : x ≤ x^2 := by nlinarith
  have hkl : k ≤ L := Nat.le_mul_of_pos_right _ (by omega)
  have hD : D ≤ k := by unfold k; omega
  have hscale : 1000*(100*L+1)+100*x < x^3 := by
    have he : x^3 = 200000*L := by unfold L; rw [pow_succ, show x = 200000*k from rfl]; ring
    have := Nat.mul_le_mul_right (x^2) hk
    unfold L at *
    omega
  obtain ⟨t,ht,hr,free,large⟩ := gap hp (hD.trans hkl) (by omega) rfl missing
  have hv : val t ≤ L^2 := calc
    _ ≤ p*x^4 := candidate hp hx hscale ht free
    _ ≤ k^2*x^4 := Nat.mul_le_mul_right _ (by
      have : p ≤ k := by unfold k; omega
      nlinarith)
    _ = _ := by unfold L; ring
  have time : L^2 < t := by
    have := coord t
    have h : 3*L+1 ≤ R t := hr
    nlinarith [Nat.mul_le_mul_left (R t) h, Nat.mul_le_mul_left L h]
  obtain ⟨v,np⟩ := late (hv.trans_lt time)
  have z := (Nat.minFac_sq_le_self (good t).1 np).trans hv
  exact (pow_lt_pow_left₀ (large v) (Nat.zero_le _) (by decide : (2:ℕ) ≠ 0)).not_ge z

end
end Diag

theorem OMA.solution : OMA.R_oeis_a284145_R1.H3 := by
  intro d hd p hp
  by_contra! missing
  apply Diag.finish (D := d-1) hp
  intro i he
  apply missing i
  change Diag.R i + 1 = Diag.C i + d
  unfold Diag.B at he
  have := Diag.coord i
  omega
