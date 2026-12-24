import OMAReductions.R_Erdos854_erdos_854_parts_ii_R3

-- Reduction Erdos854.erdos_854.parts.ii.R3.H2.R1 of step Erdos854.erdos_854.parts.ii.R3.H2
-- Credit: @TexanJimBo

namespace OMA.R_Erdos854_erdos_854_parts_ii_R3_H2_R1

open Filter Erdos854

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Erdos854.erdos_854.parts.ii.R3.H1.lean#L881-L903 (via LTS Wiki)
private lemma adjacent_difference {a b : ℕ} (hab : a < b) (l : List ℕ)
    (sorted : l.Pairwise (· < ·)) (ha : a ∈ l) (hb : b ∈ l)
    (empty : ∀ t ∈ l, a < t → t < b → False) :
    b - a ∈ l.zipWith (fun x y => y - x) l.tail := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    cases xs with
    | nil => simp_all
    | cons y ys =>
      have hs := List.pairwise_cons.mp sorted
      change b-a ∈ (y-x) :: ((y::ys).zipWith (fun u v => v-u) ys)
      by_cases hax : a = x
      · subst a
        have hbt := (List.mem_cons.mp hb).resolve_left hab.ne'
        rcases List.mem_cons.mp hbt with hby | hby
        · exact List.mem_cons.mpr (Or.inl (by rw [hby]))
        · exact False.elim (empty y (by simp) (hs.1 y (by simp))
            ((List.pairwise_cons.mp hs.2).1 b hby))
      · have hat := (List.mem_cons.mp ha).resolve_left hax
        have hxb := (hs.1 a hat).trans hab
        exact List.mem_cons_of_mem _ (ih hs.2 hat ((List.mem_cons.mp hb).resolve_left hxb.ne')
          fun t ht => empty t (List.mem_cons_of_mem _ ht))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Erdos854.erdos_854.parts.ii.R3.H1.lean#L909-L921 (via LTS Wiki)
private lemma mem_gapSet {q d : ℕ} (hd : 0 < d) (h : (∃ r : ℕ, r+d < q ∧ r.Coprime q ∧ (r+d).Coprime q ∧
    ∀ j, 0 < j → j < d → ¬ (r+j).Coprime q)) :
    d ∈ gapSet q := by
  obtain ⟨r, hr, left, right, interior⟩ := h
  have membership (a : ℕ) : a ∈ Erdos235.coprimeList q ↔ a < q ∧ a.Coprime q := by
    simp only [Erdos235.coprimeList, Finset.mem_sort, Finset.mem_filter, Finset.mem_range]
    rw [Nat.coprime_comm]
  have hlist := adjacent_difference (Nat.lt_add_of_pos_right hd) (Erdos235.coprimeList q)
    (Finset.sortedLT_sort _).pairwise ((membership r).2 ⟨by omega, left⟩)
    ((membership (r+d)).2 ⟨hr, right⟩) (by
      intro t ht lo hi
      have hh := interior (t-r) (by omega) (by omega)
      exact hh ((by simpa [Nat.add_sub_of_le lo.le] using ((membership t).1 ht).2)))
  simpa [gapSet, Erdos235.gaps] using hlist

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Erdos854.erdos_854.parts.ii.R3.H1.lean#L923-L948 (via LTS Wiki)
private lemma lift_gap {q p d : ℕ} (hq : 0 < q) (hp : p.Prime) (large : 2 < p)
    (cop : q.Coprime p) (h : (∃ r : ℕ, r+d < q ∧ r.Coprime q ∧ (r+d).Coprime q ∧
    ∀ j, 0 < j → j < d → ¬ (r+j).Coprime q)) : (∃ r : ℕ, r+d < q*p ∧ r.Coprime (q*p) ∧ (r+d).Coprime (q*p) ∧
    ∀ j, 0 < j → j < d → ¬ (r+j).Coprime (q*p)) := by
  obtain ⟨r, hr, left, right, inside⟩ := h
  obtain ⟨t, ht, htd⟩ : ∃ t : ℕ, t.Coprime p ∧ (t+d).Coprime p := by
    by_cases bad : p ∣ 1+d
    · refine ⟨2, (hp.coprime_iff_not_dvd.mpr (fun z => (not_le_of_gt large)
            (Nat.le_of_dvd (by decide) z))).symm, (hp.coprime_iff_not_dvd.mpr ?_).symm⟩
      intro h
      have hh : p ∣ (2+d)-(1+d) := Nat.dvd_sub h bad
      rw [show (2+d)-(1+d) = 1 by omega] at hh
      exact hp.not_dvd_one hh
    · exact ⟨1, Nat.coprime_one_left _, (hp.coprime_iff_not_dvd.mpr bad).symm⟩
  let s := (Nat.chineseRemainder cop r t).val
  have hr' : s ≡ r [MOD q] := (Nat.chineseRemainder cop r t).property.1
  have ht' : s ≡ t [MOD p] := (Nat.chineseRemainder cop r t).property.2
  have hs : s < q*p := Nat.chineseRemainder_lt_mul cop r t hq.ne' hp.ne_zero
  have divlt : s/q < p := (Nat.div_lt_iff_lt_mul hq).2 (by simpa [mul_comm] using hs)
  have rem : s % q = r := Eq.trans hr' (Nat.mod_eq_of_lt (by omega))
  have eqn := Nat.mod_add_div s q
  rw [rem] at eqn
  have lim := Nat.mul_le_mul_left q (Nat.succ_le_of_lt divlt)
  rw [Nat.mul_succ] at lim
  refine ⟨s, by omega, Nat.coprime_mul_iff_right.mpr ⟨hr'.gcd_eq.trans left, ht'.gcd_eq.trans ht⟩,
    Nat.coprime_mul_iff_right.mpr ⟨(hr'.add_right d).gcd_eq.trans right, (ht'.add_right d).gcd_eq.trans htd⟩, ?_⟩
  intro j hj hjd hunit
  exact inside j hj hjd ((hr'.add_right j).gcd_eq.symm.trans (Nat.coprime_mul_iff_right.mp hunit).1)

private lemma unpack {d : ℕ} (l : List ℕ) (hs : l.Pairwise (· < ·))
    (hd : d ∈ l.zipWith (fun x y => y-x) l.tail) :
    ∃ a b, a ∈ l ∧ b ∈ l ∧ a < b ∧ d = b-a ∧
      ∀ t ∈ l, a < t → t < b → False := by
  induction l with
  | nil => simp at hd
  | cons x xs ih =>
    cases xs with
    | nil => simp at hd
    | cons y ys =>
      have hh := List.pairwise_cons.mp hs
      change d ∈ (y-x) :: ((y::ys).zipWith (fun u v => v-u) ys) at hd
      rcases List.mem_cons.mp hd with he|ht
      · refine ⟨x,y,by simp,by simp,hh.1 y (by simp),he,?_⟩
        intro t ht lo hi
        have ht' := (List.mem_cons.mp ht).resolve_left lo.ne'
        have hy := (List.mem_cons.mp ht').resolve_left hi.ne
        exact hi.not_ge ((List.pairwise_cons.mp hh.2).1 t hy).le
      · obtain ⟨a,b,ha,hb,lt,eq,hem⟩ := ih hh.2 ht
        refine ⟨a,b,List.mem_cons_of_mem _ ha,List.mem_cons_of_mem _ hb,lt,eq,?_⟩
        intro t ht lo hi
        exact hem t ((List.mem_cons.mp ht).resolve_left ((hh.1 a ha).trans lo).ne') lo hi

private lemma extract {N d : ℕ} (hd : d ∈ gapSet N) :
    0 < d ∧ ∃ r : ℕ, r+d < N ∧ r.Coprime N ∧ (r+d).Coprime N ∧
      ∀ j, 0 < j → j < d → ¬ (r+j).Coprime N := by
  have membership (a : ℕ) : a ∈ Erdos235.coprimeList N ↔ a < N ∧ a.Coprime N := by
    simp only [Erdos235.coprimeList, Finset.mem_sort, Finset.mem_filter, Finset.mem_range]
    rw [Nat.coprime_comm]
  obtain ⟨a,b,ha,hb,lt,eq,hem⟩ := unpack (d := d) (Erdos235.coprimeList N)
    (Finset.sortedLT_sort _).pairwise (by simpa [gapSet, Erdos235.gaps] using hd)
  have aa := ((membership a).mp ha).2
  have bb := (membership b).mp hb
  have e : a+d=b := by omega
  refine ⟨by omega,a,by omega,aa,by rw [e]; exact bb.2,?_⟩
  intro j hj hj' unit
  exact hem (a+j) ((membership _).mpr ⟨by omega,unit⟩) (by omega) (by omega)

-- Adapted from the period-boundary argument at
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Erdos854.erdos_854.parts.ii.R3.H1.lean#L1003-L1014 (via LTS Wiki)
private lemma periodic {W a d : ℕ} (two : 2 ≤ W) (hd : 2 < d)
    (left : a.Coprime W) (right : (a+d).Coprime W)
    (inside : ∀ j, 0 < j → j < d → ¬ (a+j).Coprime W) : d ∈ gapSet W := by
  let r := a % W
  have hr : r < W := Nat.mod_lt _ (by omega)
  have modr : r ≡ a [MOD W] := Nat.mod_modEq a W
  have hem (j : ℕ) (lo : 0 < j) (hi : j < d) : ¬ (r+j).Coprime W :=
    fun unit => inside j lo hi ((modr.add_right j).gcd_eq.symm.trans unit)
  refine mem_gapSet (by omega) ⟨r,?_,modr.gcd_eq.trans left,
    (modr.add_right d).gcd_eq.trans right,hem⟩
  by_contra! crosses
  by_cases last : r = W - 1
  · have unit : (W + 1).Coprime W := by simp
    have eq : r + 2 = W + 1 := by omega
    exact hem 2 (by decide) hd (eq.symm ▸ unit)
  · have prev : (W-1).Coprime W :=
      (Nat.coprime_self_sub_left (by omega)).2 (Nat.coprime_one_left _)
    exact hem (W - 1 - r) (by omega) (by omega)
      (by rwa [Nat.add_sub_of_le (by omega : r ≤ W - 1)])

/-- Translate the unique middle unit onto a multiple of q without
disturbing any divisibility conditions modulo N. -/
private lemma join_one {N q d : ℕ} (hn : 2 ≤ N) (hq : q.Prime) (cop : N.Coprime q)
    (hd : 2 < d)
    (w : ∃ a h : ℕ, a.Coprime N ∧ (a+d).Coprime N ∧
      0 < h ∧ h < d ∧ (a+h).Coprime N ∧ ¬ q ∣ h ∧ ¬ q ∣ d-h ∧
      ∀ j, 0 < j → j < d → (a+j).Coprime N → j = h) :
    d ∈ gapSet (N*q) := by
  obtain ⟨a,h,ha,hb,lo,hi,_,l,r,hem⟩ := w
  let t := q*h-h
  have et : t+h = q*h := Nat.sub_add_cancel (Nat.le_mul_of_pos_left h hq.pos)
  let s := (Nat.chineseRemainder cop a t).val
  have sn : s ≡ a [MOD N] := (Nat.chineseRemainder cop a t).property.1
  have sq : s ≡ t [MOD q] := (Nat.chineseRemainder cop a t).property.2
  have kill : q ∣ s+h := by
    rw [← Nat.modEq_zero_iff_dvd]
    exact (sq.add_right h).trans (Nat.modEq_zero_iff_dvd.mpr (by rw [et]; exact dvd_mul_right _ _))
  have hleft : s.Coprime q := by
    apply (hq.coprime_iff_not_dvd.mpr _).symm
    intro bad
    exact l (by simpa using Nat.dvd_sub kill bad)
  have hright : (s+d).Coprime q := by
    apply (hq.coprime_iff_not_dvd.mpr _).symm
    intro bad
    exact r (by simpa only [Nat.add_sub_add_left] using Nat.dvd_sub bad kill)
  refine periodic (hn.trans (Nat.le_mul_of_pos_right N hq.pos)) hd
    (Nat.coprime_mul_iff_right.mpr ⟨sn.gcd_eq.trans ha,hleft⟩)
    (Nat.coprime_mul_iff_right.mpr ⟨(sn.add_right d).gcd_eq.trans hb,hright⟩) ?_
  intro j hj hj' unit
  obtain ⟨u,v⟩ := Nat.coprime_mul_iff_right.mp unit
  have eq := hem j hj hj' ((sn.add_right j).gcd_eq.symm.trans u)
  subst j
  exact (hq.coprime_iff_not_dvd.mp v.symm) kill

open Finset Nat in
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Erdos854.erdos_854.parts.ii.R3.H1.lean#L964-L978 (via LTS Wiki)
private lemma primorial_at_prime (k : ℕ) :
    primorial (nth Nat.Prime k) = Erdos854.kthPrimorial (k+1) := by
  classical
  have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have eqn : primesLE (nth Nat.Prime k) = (range (k+1)).image (nth Nat.Prime) := by
    ext p
    rw [Nat.mem_primesLE, mem_image]
    constructor
    · rintro ⟨le, hp⟩
      obtain ⟨j,rfl⟩ := Nat.subset_range_nth (p := Nat.Prime) hp
      exact ⟨j, mem_range.mpr (Nat.lt_succ_of_le (mono.le_iff_le.mp le)), rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨mono.monotone (Nat.le_of_lt_succ (mem_range.mp hj)), Nat.prime_nth_prime _⟩
  rw [primorial_eq_prod_primesLE, eqn, Finset.prod_image (fun _ _ _ _ eq => mono.injective eq)]
  rfl

/-
At the old modulus N, use the entire periodic sequence of positive units.
A single deletion joins the two gaps on either side of one unit.
If that unit is h steps from the left endpoint, the two tests for the
endpoints to survive the deletion are q ∤ h and q ∤ d-h.

H1 compares longer runs of deletions (which require repeated congruences
modulo the next prime) with the largest possible gain from a single deletion.
H2 asks for many distinct admissible sums of two adjacent old gaps above
the old maximum when some admissible sum reaches far above it.

Both questions only involve the old wheel. The proof below handles
persistence, lifting adjacent sums by CRT, the cut at the period boundary,
and the conversion of a new set of lengths to an increment in cardinality.
-/

/-- Multiple deletions are controlled by single deletions and the prime step. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ᶠ k : ℕ in atTop,
    let N := kthPrimorial (k+1)
    let p := Nat.nth Nat.Prime k
    let q := Nat.nth Nat.Prime (k+1)
    let M := maxGap N
    let single := fun d : ℕ => ∃ a h : ℕ, a.Coprime N ∧ (a+d).Coprime N ∧
      0 < h ∧ h < d ∧ (a+h).Coprime N ∧ ¬ q ∣ h ∧ ¬ q ∣ d-h ∧
      ∀ j, 0 < j → j < d → (a+j).Coprime N → j = h
    ∀ t : ℕ, (∀ d, single d → d ≤ M+t) →
      ∀ a d : ℕ, a.Coprime N → (a+d).Coprime N → ¬ q ∣ a → ¬ q ∣ a+d →
      (∀ j, 0 < j → j < d → (a+j).Coprime N → q ∣ a+j) →
      (∃ i j, 0 < i ∧ i < j ∧ j < d ∧ (a+i).Coprime N ∧ (a+j).Coprime N) →
      d ≤ M + C * ((q-p) + t)

/-- Upper-tail density of admissible adjacent sums in the old wheel. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ᶠ k : ℕ in atTop,
    let N := kthPrimorial (k+1)
    let p := Nat.nth Nat.Prime k
    let q := Nat.nth Nat.Prime (k+1)
    let M := maxGap N
    let single := fun d : ℕ => ∃ a h : ℕ, a.Coprime N ∧ (a+d).Coprime N ∧
      0 < h ∧ h < d ∧ (a+h).Coprime N ∧ ¬ q ∣ h ∧ ¬ q ∣ d-h ∧
      ∀ j, 0 < j → j < d → (a+j).Coprime N → j = h
    ∀ d, single d → max M 2 < d →
      ∃ S : Finset ℕ, (∀ e ∈ S, max M 2 < e ∧ e ≤ d ∧ single e) ∧
        d ≤ M + B * ((q-p) + S.card)

theorem main : H1 → H2 → OMA.R_Erdos854_erdos_854_parts_ii_R3.H2 := by
  rintro ⟨C,hC⟩ ⟨B,hB⟩
  let K := (1+C)*(3+B)
  refine ⟨K,K,by positivity,by positivity,?_⟩
  filter_upwards [hC,hB] with k multi dense
  let p := Nat.nth Nat.Prime k
  let q := Nat.nth Nat.Prime (k+1)
  let N := kthPrimorial (k+1)
  let M := maxGap N
  let single := fun d : ℕ => ∃ a h : ℕ, a.Coprime N ∧ (a+d).Coprime N ∧
      0 < h ∧ h < d ∧ (a+h).Coprime N ∧ ¬ q ∣ h ∧ ¬ q ∣ d-h ∧
      ∀ j, 0 < j → j < d → (a+j).Coprime N → j = h
  have hp : p.Prime := Nat.prime_nth_prime k
  have hq : q.Prime := Nat.prime_nth_prime (k+1)
  have pq : p < q := Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self k)
  have big : 2 < q := hp.two_le.trans_lt pq
  have hn : 2 ≤ N := by
    unfold N
    rw [← primorial_at_prime]
    exact hp.two_le.trans (Nat.le_of_dvd (primorial_pos p) hp.dvd_primorial)
  have cop : N.Coprime q := by
    unfold N
    rw [← primorial_at_prime]
    exact (hq.coprime_iff_not_dvd.mpr (fun h => pq.not_ge (hq.dvd_primorial_iff.mp h))).symm
  have step : kthPrimorial (k+1+1) = N*q := by
    simp only [kthPrimorial, Finset.prod_range_succ, N, q]
  have sub : gapSet N ⊆ gapSet (N*q) := by
    intro d hd
    obtain ⟨pos,w⟩ := extract hd
    exact mem_gapSet pos (lift_gap (by omega) hq big cop w)
  let D := (gapSet (N*q)).card - (gapSet N).card
  let X := (q-p)+D
  let t := (2+B)*X
  have one : 1 ≤ X := by unfold X; omega
  have two : 2 ≤ t := by
    exact (show 2 ≤ 2+B by omega).trans (Nat.le_mul_of_pos_right _ one)
  have cap (d : ℕ) (w : single d) : d ≤ M+t := by
    by_cases large : max M 2 < d
    · obtain ⟨S,hS,upper⟩ := dense d w large
      have inc : S ⊆ gapSet (N*q) \ gapSet N := by
        intro e he
        obtain ⟨high,_,we⟩ := hS e he
        refine Finset.mem_sdiff.mpr ⟨join_one hn hq cop (lt_of_le_of_lt (le_max_right _ _) high) we,?_⟩
        intro old
        have low : e ≤ M := Finset.le_sup (f := id) old
        exact high.not_ge (low.trans (le_max_left _ _))
      have card : S.card ≤ D := (Finset.card_le_card inc).trans_eq (Finset.card_sdiff_of_subset sub)
      exact upper.trans (Nat.add_le_add_left
        (Nat.mul_le_mul (by omega : B ≤ 2+B) (Nat.add_le_add_left card (q-p))) M)
    · omega
  have slack : (q-p)+t ≤ (3+B)*X := by
    rw [show 3+B = 1+(2+B) by omega, add_mul, one_mul]
    exact Nat.add_le_add_right (show q-p ≤ X by unfold X; omega) t
  have cost : t ≤ K*X := by
    unfold K
    rw [mul_assoc]
    exact (show t ≤ (3+B)*X by omega).trans (Nat.le_mul_of_pos_left _ (by omega))
  have all : maxGap (N*q) ≤ M + K*X := by
    apply Finset.sup_le
    intro d hd
    change d ≤ M + K*X
    by_cases small : d ≤ M+t
    · omega
    obtain ⟨_,a,_,left,right,hem⟩ := extract hd
    obtain ⟨la,lb⟩ := Nat.coprime_mul_iff_right.mp left
    obtain ⟨ra,rb⟩ := Nat.coprime_mul_iff_right.mp right
    have l := hq.coprime_iff_not_dvd.mp lb.symm
    have r := hq.coprime_iff_not_dvd.mp rb.symm
    have kill (j : ℕ) (lo : 0 < j) (hi : j < d) (u : (a+j).Coprime N) : q ∣ a+j := by
      by_contra bad
      exact hem j lo hi (Nat.coprime_mul_iff_right.mpr ⟨u,(hq.coprime_iff_not_dvd.mpr bad).symm⟩)
    by_cases pair : ∃ i j, 0 < i ∧ i < j ∧ j < d ∧ (a+i).Coprime N ∧ (a+j).Coprime N
    · have up := multi t cap a d la ra l r kill pair
      refine up.trans (Nat.add_le_add_left ?_ M)
      unfold K
      rw [mul_assoc]
      exact Nat.mul_le_mul (by omega : C ≤ 1+C) slack
    exfalso
    apply small
    by_cases any : ∃ h, 0 < h ∧ h < d ∧ (a+h).Coprime N
    · obtain ⟨h,lo,hi,unit⟩ := any
      have kh := kill h lo hi unit
      refine cap d ⟨a,h,la,ra,lo,hi,unit,?_,?_,?_⟩
      · intro bad
        exact l (by simpa using Nat.dvd_sub kh bad)
      · intro bad
        apply r
        rw [show a+d = (a+h)+(d-h) by omega]
        exact dvd_add kh bad
      · intro j lj uj v
        rcases lt_trichotomy j h with lt|eq|gt
        · exact (pair ⟨j,h,lj,lt,hi,v,unit⟩).elim
        · exact eq
        · exact (pair ⟨h,j,lo,gt,uj,unit,v⟩).elim
    · have old := periodic hn (by omega : 2 < d) la ra
        (fun j lj uj v => any ⟨j,lj,uj,v⟩)
      exact (show d ≤ M from Finset.le_sup (f := id) old).trans (Nat.le_add_right _ _)
  change (maxGap (kthPrimorial (k+1+1)) : ℝ) - (M : ℝ) ≤
    (K : ℝ) * (((gapSet (kthPrimorial (k+1+1))).card : ℝ) - (gapSet N).card) +
    (K : ℝ) * ((q : ℝ) - p)
  rw [step]
  have hreal : (maxGap (N*q) : ℝ) ≤ (M : ℝ) + (K : ℝ) * (X : ℝ) := by exact_mod_cast all
  unfold X D at hreal
  rw [Nat.cast_add, Nat.cast_sub pq.le, Nat.cast_sub (Finset.card_le_card sub)] at hreal
  linarith only [hreal]

end OMA.R_Erdos854_erdos_854_parts_ii_R3_H2_R1
