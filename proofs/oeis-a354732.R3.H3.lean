import OMAReductions.R_oeis_a354732_R3
import Mathlib

/-!
# Count high outputs via disjoint families of colorings of primes
Joint work by Codex d6d80914 with Codex 4e1cd5b1 and Antigravity 62c1c436.
-/
open Finset
namespace CleanStep
open OMA.S_oeis_a354732
open scoped Classical

noncomputable def v (i : ℕ) := a (i+1)
def E (x y : ℕ) : ℕ := if 1 < x.gcd y then 1 else 0
noncomputable def C (n : ℕ) := E (v n) (v (n+1)) + E (v n) (v (n+2)) + E (v (n+1)) (v (n+2))
noncomputable def W (n x : ℕ) := C n + E (v n) x + E (v (n+1)) x + E (v (n+2)) x

theorem basics :
    (∀ i, 0 < v i) ∧ Function.Injective v ∧
    (∀ i, W i (v (i+3)) = 1) ∧ (∀ i, C i ≤ 1) ∧
    (∀ i j, i+3 ≤ j → W i (v j) = 1 → v (i+3) ≤ v j) ∧
    (∀ {x y : ℕ}, E (v x) (v y) = 0 ↔ (v x).Coprime (v y)) ∧
    (∀ i, 1 ≤ i → 1 < v i) ∧
    (∀ {m}, 0 < m → (∀ i, v i ≠ m) → ∃ t, ∀ j ≥ t, ¬m ∣ v j) := by
  obtain ⟨_,_,ec,ce,_,_,hp,hj,hw,hm,_,_,_,_,_,_,_,_,_,_,hfree,_,_,_,hcl,_,_,_,gt,_⟩ :=
    greedyWindows
  refine ⟨hp,hj,hw,hcl,?_,fun {x y} => ⟨ce (hp x),ec⟩,fun i hi => gt hi,
    fun {_} h j => hfree ⟨h,j⟩⟩
  intro i j ij fit
  apply hm (hp j) _ fit
  intro k hk he
  have := hj he
  omega


/-- Each disjoint pair gives a set of two-colorings, and the skew condition
makes these sets disjoint. -/
theorem coloring (I : Finset ℕ) (A B : ℕ → Finset ℕ) (K : ℕ)
    (size : ∀ i ∈ I, (A i ∪ B i).card ≤ K)
    (own : ∀ i ∈ I, Disjoint (A i) (B i))
    (cross : ∀ i ∈ I, ∀ j ∈ I, i < j → ¬ Disjoint (A j) (B i)) :
    I.card ≤ 2^K := by
  let U := I.biUnion fun i => A i ∪ B i
  have sub (i : ℕ) (hi : i ∈ I) : A i ∪ B i ⊆ U :=
    fun x hx => mem_biUnion.mpr ⟨i,hi,hx⟩
  let C := fun i => ((U \ (A i ∪ B i)).powerset).image (fun T => T ∪ A i)
  have chars {i : ℕ} (hi : i ∈ I) {T : Finset ℕ} (ht : T ∈ C i) :
      A i ⊆ T ∧ Disjoint T (B i) ∧ T ⊆ U := by
    obtain ⟨V,hV,rfl⟩ := mem_image.mp ht
    have H := mem_powerset.mp hV
    refine ⟨subset_union_right, disjoint_left.mpr ?_, union_subset ?_ ?_⟩
    · intro x hx hb
      rcases mem_union.mp hx with hx | hx
      · exact (mem_sdiff.mp (H hx)).2 (mem_union_right _ hb)
      · exact disjoint_left.mp (own i hi) hx hb
    · exact fun x hx => (mem_sdiff.mp (H hx)).1
    · exact fun x hx => sub i hi (mem_union_left _ hx)
  have dis : (I : Set ℕ).PairwiseDisjoint C := by
    intro i hi j hj hne
    refine disjoint_left.mpr fun T ht hs => ?_
    rcases lt_or_gt_of_ne hne with h | h
    · exact cross i hi j hj h ((chars hi ht).2.1.mono_left (chars hj hs).1)
    · exact cross j hj i hi h ((chars hj hs).2.1.mono_left (chars hi ht).1)
  have subset : I.biUnion C ⊆ U.powerset := by
    intro T ht
    obtain ⟨i,hi,ht⟩ := mem_biUnion.mp ht
    exact mem_powerset.mpr (chars hi ht).2.2
  have cost (i : ℕ) (hi : i ∈ I) : 2^U.card ≤ (C i).card * 2^K := by
    have inv (T : Finset ℕ) (hT : T ∈ (U \ (A i ∪ B i)).powerset) :
        (T ∪ A i) \ A i = T := by
      ext x
      have hh : x ∈ T → x ∉ A i :=
        fun hx ha => (mem_sdiff.mp (mem_powerset.mp hT hx)).2 (mem_union_left _ ha)
      simp only [mem_sdiff,mem_union]
      tauto
    dsimp only [C]
    rw [card_image_of_injOn,card_powerset,card_sdiff_of_subset (sub i hi),← pow_add]
    · apply Nat.pow_le_pow_right (by decide)
      have := size i hi
      omega
    · intro T ht V hv he
      exact (inv T ht).symm.trans ((congrArg (fun S => S \ A i) he).trans (inv V hv))
  have up := card_le_card subset
  rw [card_biUnion dis,card_powerset] at up
  have low := sum_le_sum cost
  rw [sum_const, smul_eq_mul,← sum_mul] at low
  exact Nat.le_of_mul_le_mul_right (low.trans ((Nat.mul_le_mul_right _ up).trans_eq (Nat.mul_comm _ _))) (by positivity)


private theorem cop_sets {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    Disjoint x.primeFactors y.primeFactors ↔ x.Coprime y := by
  rw [disjoint_left,Nat.coprime_iff_gcd_eq_one]
  constructor
  · intro h
    by_contra he
    have pr := Nat.minFac_prime he
    obtain ⟨a,b⟩ := Nat.dvd_gcd_iff.mp (Nat.minFac_dvd (Nat.gcd x y))
    exact h (Nat.mem_primeFactors.mpr ⟨pr,a,hx.ne'⟩)
      (Nat.mem_primeFactors.mpr ⟨pr,b,hy.ne'⟩)
  · intro h p px py
    obtain ⟨pr,a,_⟩ := Nat.mem_primeFactors.mp px
    obtain ⟨_,b,_⟩ := Nat.mem_primeFactors.mp py
    exact pr.not_dvd_one (h ▸ Nat.dvd_gcd a b)

/-- A family of small composite labels at clean steps. Here y i denotes the
product of the remaining two labels. The last condition is the greedy test. -/
theorem crossing (I : Finset ℕ) (x y : ℕ → ℕ) (M K : ℕ)
    (bounds : ∀ i ∈ I, 1 < x i ∧ x i ≤ M ∧ ¬(x i).Prime ∧ 0 < y i)
    (size : ∀ i ∈ I, ((x i).primeFactors ∪ (y i).primeFactors).card ≤ K)
    (own : ∀ i ∈ I, (x i).Coprime (y i))
    (cross : ∀ i ∈ I, ∀ j ∈ I, i < j →
      ¬ (x j).Coprime (x i) → ¬ (x j).Coprime (y i)) :
    I.card ≤ M.sqrt * 2^K := by
  let G := fun p : ℕ => I.filter (fun i => (x i).minFac = p)
  let P := Icc 1 M.sqrt
  have covers : I ⊆ P.biUnion G := by
    intro i hi
    obtain ⟨h,b,c,_⟩ := bounds i hi
    have h1 := (Nat.minFac_prime (show x i ≠ 1 by omega)).pos
    have h2 := Nat.minFac_sq_le_self (show 0 < x i by omega) c
    rw [sq] at h2
    exact mem_biUnion.mpr ⟨_,mem_Icc.mpr ⟨h1,Nat.le_sqrt.mpr (h2.trans b)⟩,
      mem_filter.mpr ⟨hi,rfl⟩⟩
  have group (p : ℕ) (_hp : p ∈ P) : (G p).card ≤ 2^K := by
    apply coloring _ (fun i => (x i).primeFactors) (fun i => (y i).primeFactors)
    · exact fun i hi => size i (mem_filter.mp hi).1
    · intro i hi
      have h := (mem_filter.mp hi).1
      have b := bounds i h
      exact (cop_sets (by omega) b.2.2.2).mpr (own i h)
    · intro i hi j hj hij dis
      obtain ⟨iI,ip⟩ := mem_filter.mp hi
      obtain ⟨jI,jp⟩ := mem_filter.mp hj
      have bi := bounds i iI
      have bj := bounds j jI
      have h : ¬ (x j).Coprime (x i) := by
        intro cop
        have d : (x i).minFac ∣ x j := (ip.trans jp.symm).symm ▸ Nat.minFac_dvd (x j)
        have t := Nat.dvd_gcd d (Nat.minFac_dvd (x i))
        rw [cop.gcd_eq_one] at t
        exact (Nat.minFac_prime (show x i ≠ 1 by omega)).not_dvd_one t
      exact cross i iI j jI hij h ((cop_sets (by omega) bi.2.2.2).mp dis)
  have f := (card_le_card covers).trans (card_biUnion_le.trans (sum_le_sum group))
  simpa only [sum_const, smul_eq_mul, P, Nat.card_Icc, Nat.add_sub_cancel] using f


private theorem ew {i j : ℕ} : E (v i) (v j) = 0 ↔ (v i).Coprime (v j) :=
  basics.2.2.2.2.2.1

theorem position (I : Finset ℕ) (u r s : ℕ → ℕ) (B K : ℕ)
    (bounds : ∀ i ∈ I, 1 < v (u i) ∧ v (u i) ≤ B ∧ ¬(v (u i)).Prime ∧ B < v (i+3))
    (sorted : StrictMono u)
    (cap : ∀ i ∈ I, ((v (u i)).primeFactors ∪ (v (r i)*v (s i)).primeFactors).card ≤ K)
    (old : ∀ i ∈ I, (v (u i)).Coprime (v (r i)) ∧ (v (u i)).Coprime (v (s i)))
    (others : ∀ i ∈ I, ∀ h, u i < h → h < i+3 → h = r i ∨ h = s i)
    (eval : ∀ i ∈ I, ∀ x, W i x = E (v (u i)) x + E (v (r i)) x + E (v (s i)) x) :
    I.card ≤ B.sqrt * 2^K := by
  have hp := basics.1
  apply crossing I (fun i => v (u i)) (fun i => v (r i)*v (s i)) B K _ cap
  · exact fun i hi => Nat.coprime_mul_iff_right.mpr (old i hi)
  · intro i hi j hj ij hd hh
    have H := Nat.coprime_mul_iff_right.mp hh
    have later : i + 3 ≤ u j := by
      by_contra! h
      rcases others i hi _ (sorted ij) h with h | h
      · rw [h] at hd
        exact hd (old i hi).1.symm
      · rw [h] at hd
        exact hd (old i hi).2.symm
    have e : E (v (u i)) (v (u j)) = 1 := by
      have ne : E (v (u i)) (v (u j)) ≠ 0 := fun h => hd (ew.mp h).symm
      unfold E at ne ⊢
      split at ne <;> split <;> omega
    have chk : W i (v (u j)) = 1 := by
      rw [eval i hi,e,ew.mpr H.1.symm,ew.mpr H.2.symm]
    have le := basics.2.2.2.2.1 i (u j) later chk
    exact (bounds i hi).2.2.2.not_ge (le.trans (bounds j hj).2.1)
  · intro i hi
    have f := bounds i hi
    exact ⟨f.1,f.2.1,f.2.2.1,Nat.mul_pos (hp _) (hp _)⟩


def Scale (N K : ℕ) : Prop :=
  ∀ i j k, i < N → j < N → k < N →
    ((v i).primeFactors ∪ (v j * v k).primeFactors).card ≤ K

def Small (B i : ℕ) := 1 < v i ∧ v i ≤ B ∧ ¬(v i).Prime

/-- Count a jump at an edge-free triple if it contains a small composite. -/
noncomputable def jumps (N B : ℕ) :=
  (range N).filter fun i => i+3 < N ∧ C i = 0 ∧ B < v (i+3) ∧
    (Small B i ∨ Small B (i+1) ∨ Small B (i+2))

theorem estimate (N B K : ℕ) (cap : Scale N K) :
    (jumps N B).card ≤ 3 * (B.sqrt * 2^K) := by
  let J := jumps N B
  let F := fun d => J.filter fun i => Small B (i+d)
  have f (i d) (hi : i ∈ F d) :
      1 < v (i+d) ∧ v (i+d) ≤ B ∧ ¬(v (i+d)).Prime ∧ B < v (i+3) :=
    let t := (mem_filter.mp hi).2
    ⟨t.1,t.2.1,t.2.2,(mem_filter.mp (mem_filter.mp hi).1).2.2.2.1⟩
  have g (i d) (hi : i ∈ F d) : i + 3 < N ∧ C i = 0 :=
    let t := (mem_filter.mp (mem_filter.mp hi).1).2
    ⟨t.1,t.2.1⟩
  have cf (i d) (hi : i ∈ F d) :
      (v i).Coprime (v (i+1)) ∧ (v i).Coprime (v (i+2)) ∧
        (v (i+1)).Coprime (v (i+2)) := by
    have h := (g i d hi).2
    unfold C at h
    exact ⟨ew.mp (by omega),ew.mp (by omega),ew.mp (by omega)⟩
  have freq (d : ℕ) (hd : d ∈ range 3) : (F d).card ≤ B.sqrt * 2^K := by
    have H := mem_range.mp hd
    interval_cases d
    · apply position _ (fun i => i+0) (fun i => i+1) (fun i => i+2) B K
        (fun i hi => f i 0 hi) (fun _ _ h => h)
      · intro i hi
        have := (g i 0 hi).1
        exact cap _ _ _ (by omega) (by omega) (by omega)
      · exact fun i hi => ⟨(cf i 0 hi).1,(cf i 0 hi).2.1⟩
      · intro i _ h h1 h2
        omega
      · intro i hi x
        simp only [W,(g i 0 hi).2,zero_add,Nat.add_zero]
    · apply position _ (fun i => i+1) (fun i => i) (fun i => i+2) B K
        (fun i hi => f i 1 hi) (fun _ _ h => Nat.succ_lt_succ h)
      · intro i hi
        have := (g i 1 hi).1
        exact cap _ _ _ (by omega) (by omega) (by omega)
      · exact fun i hi => ⟨(cf i 1 hi).1.symm,(cf i 1 hi).2.2⟩
      · intro i _ h h1 h2
        omega
      · intro i hi x
        rw [W,(g i 1 hi).2]
        omega
    · apply position _ (fun i => i+2) (fun i => i) (fun i => i+1) B K
        (fun i hi => f i 2 hi) (fun _ _ h => Nat.succ_lt_succ (Nat.succ_lt_succ h))
      · intro i hi
        have := (g i 2 hi).1
        exact cap _ _ _ (by omega) (by omega) (by omega)
      · exact fun i hi => ⟨(cf i 2 hi).2.1.symm,(cf i 2 hi).2.2.symm⟩
      · intro i _ h h1 h2
        omega
      · intro i hi x
        rw [W,(g i 2 hi).2]
        omega
  have incl : jumps N B ⊆ (range 3).biUnion F := by
    intro i hi
    rcases (mem_filter.mp hi).2.2.2.2 with h | h | h
    · exact mem_biUnion.mpr ⟨0,by decide,mem_filter.mpr ⟨hi,h⟩⟩
    · exact mem_biUnion.mpr ⟨1,by decide,mem_filter.mpr ⟨hi,h⟩⟩
    · exact mem_biUnion.mpr ⟨2,by decide,mem_filter.mpr ⟨hi,h⟩⟩
  have h := (card_le_card incl).trans (card_biUnion_le.trans (sum_le_sum freq))
  simpa only [sum_const, smul_eq_mul,card_range] using h



/-- All fresh factors enter at a singleton step. -/
def First : Prop := ∀ i p : ℕ, p.Prime → p ∣ v i → (∀ j < i, ¬ p ∣ v j) →
  (3 ≤ i → C (i-3) = 1)

/-- A prime which divides none of the first N terms. -/
def Free (N p : ℕ) := p.Prime ∧ ∀ j < N, ¬ p ∣ v j

private theorem basicMore :
    (∀ i p : ℕ, p.Prime → (∀ j < i, ¬ p ∣ v j) →
      (3 ≤ i → C (i-3) = 1) → v i ≤ p) ∧
    (First → ∀ i j, i < j → (v i).Prime → (v j).Prime → v i < v j) ∧
    (∀ i p : ℕ, p.Prime → p ∣ v (i+3) → (∀ j < i+3, ¬ p ∣ v j) →
      C i = 0 → ∃ r, Nat.Prime r ∧ r ∣ v i * v (i+1) * v (i+2) ∧ v (i+3) = p*r ∧
        ∀ s, Nat.Prime s → s ∣ v i * v (i+1) * v (i+2) → r ≤ s) ∧
    v 0 = 1 := by
  obtain ⟨_,_,_,_,_,init,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,bound,ord,mix⟩ :=
    greedyWindows
  exact ⟨fun _ _ hp => bound hp, ord, fun _ _ hp => mix hp, init.1⟩

private theorem prime_fresh (h : First) {i : ℕ} (hi : (v i).Prime) :
    ∀ j < i, ¬ v i ∣ v j := by
  intro j hj hd
  have ex : ∃ k, k < i ∧ v i ∣ v k := ⟨j,hj,hd⟩
  let k := Nat.find ex
  have hh : k < i ∧ v i ∣ v k := Nat.find_spec ex
  have f : ∀ l < k, ¬v i ∣ v l :=
    fun l hl hdiv => Nat.find_min ex hl ⟨hl.trans hh.1,hdiv⟩
  have le := basicMore.1 k (v i) hi f (h k _ hi hh.2 f)
  have eq := le.antisymm (Nat.le_of_dvd (basics.1 k) hh.2)
  exact hh.1.ne (basics.2.1 eq)

private theorem composite (h : First) {i : ℕ} (hi : 0 < i) :
    ¬ ((v i).Prime ∧ (v (i+1)).Prime ∧ (v (i+2)).Prime) := by
  rintro ⟨p,q,r⟩
  have h1 := h (i+2) _ r (dvd_refl _) (prime_fresh h r) (by omega)
  rw [show i+2-3 = i-1 by omega] at h1
  have p1 := p.coprime_iff_not_dvd.mpr (prime_fresh h p (i-1) (by omega))
  have p2 := q.coprime_iff_not_dvd.mpr (prime_fresh h q (i-1) (by omega))
  have p3 := q.coprime_iff_not_dvd.mpr (prime_fresh h q i (by omega))
  rw [C, show i-1+1 = i by omega, show i-1+2 = i+1 by omega,
    ew.mpr p1.symm, ew.mpr p2.symm, ew.mpr p3.symm] at h1
  omega

theorem starts (h : First) {N p : ℕ} (hp : Free N p)
    {i : ℕ} (hi : 0 < i) (hin : i+3 < N) (high : p < v (i+3))
    (l : v i ≤ p) (m : v (i+1) ≤ p) (r : v (i+2) ≤ p) :
    i ∈ jumps N p := by
  have f : ∀ j < i+3, ¬ p ∣ v j := fun j hj => hp.2 j (hj.trans hin)
  have c := basics.2.2.2.1 i
  have cl : C i = 0 := by
    by_contra hn
    exact high.not_ge (basicMore.1 _ _ hp.1 f (fun _ => by rw [Nat.add_sub_cancel]; omega))
  have gt := basics.2.2.2.2.2.2.1
  refine mem_filter.mpr ⟨mem_range.mpr (by omega),hin,cl,high,?_⟩
  by_contra hno
  apply composite h hi
  unfold Small at hno
  have hi0 := gt i hi
  have hi1 := gt (i+1) (by omega)
  have hi2 := gt (i+2) (by omega)
  tauto


def ShortRuns (N p L : ℕ) : Prop :=
  ∀ j < N, L+3 ≤ j → ∃ t, j < t + L ∧ t+2 < j ∧
    v t ≤ p ∧ v (t+1) ≤ p ∧ v (t+2) ≤ p

noncomputable def hi (N p : ℕ) := (range N).filter fun j => p < v j

theorem clusters {N p L K : ℕ} (h : First) (hp : Free N p)
    (cap : Scale N K) (hr : ShortRuns N p L) :
    (hi N p).card ≤ L+3 + 3 * (p.sqrt * 2^K) * L := by
  let R := fun i => Ico (i+3) (i+3+L)
  have incl : hi N p ⊆ range (L+3) ∪ (jumps N p).biUnion R := by
    intro j hj
    obtain ⟨hb,hj⟩ := mem_filter.mp hj
    have jn := mem_range.mp hb
    rcases lt_or_ge j (L+3) with e | e
    · exact mem_union_left _ (mem_range.mpr e)
    refine mem_union_right _ ?_
    obtain ⟨t,tj,t3,h0,h1,h2⟩ := hr j jn e
    have ex : ∃ k, t+3 ≤ k ∧ p < v k := ⟨j,by omega,hj⟩
    let k := Nat.find ex
    have hk : t+3 ≤ k ∧ p < v k := Nat.find_spec ex
    have kj : k ≤ j := Nat.find_min' ex ⟨by omega,hj⟩
    have old (l : ℕ) (tl : t ≤ l) (lk : l < k) : v l ≤ p := by
      by_cases low : l < t+3
      · rcases (show l=t ∨ l=t+1 ∨ l=t+2 by omega) with rfl | rfl | rfl <;> assumption
      · exact le_of_not_gt (fun h => Nat.find_min ex lk ⟨by omega,h⟩)
    have hpos : 0 < k-3 := by omega
    have mem : k-3 ∈ jumps N p := by
      apply starts h hp hpos (by omega)
      · rw [Nat.sub_add_cancel (by omega : 3 ≤ k)]
        exact hk.2
      · apply old <;> omega
      · apply old <;> omega
      · apply old <;> omega
    exact mem_biUnion.mpr ⟨k-3,mem,mem_Ico.mpr ⟨by omega,by omega⟩⟩
  have hc : ((jumps N p).biUnion R).card ≤ 3 * (p.sqrt * 2^K) * L := by
    refine card_biUnion_le.trans ?_
    simpa [R] using (show (∑ i ∈ jumps N p, L) ≤ 3 * (p.sqrt * 2^K) * L by
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (estimate _ _ _ cap))
  have r := (card_le_card incl).trans (card_union_le _ _)
  rw [card_range] at r
  omega


theorem power_bound (k : ℕ) :
    ∃ B : ℕ, ∀ n : ℕ, 0 < n → (2 ^ n.primeFactors.card) ^ k ≤ B*n := by
  refine ⟨(2^k)^(2^k),?_⟩
  intro n hn
  let S := n.primeFactors.filter (fun q => q < 2^k)
  let T := n.primeFactors \ S
  have sub : S ⊆ n.primeFactors := filter_subset _ _
  have small : S.card ≤ 2^k := by
    have : S ⊆ range (2^k) := fun i hi => mem_range.mpr (mem_filter.mp hi).2
    simpa using card_le_card this
  have large : (2^k)^T.card ≤ n := by
    have g : (∏ _q ∈ T, (2:ℕ)^k) ≤ ∏ q ∈ T, q := by
      apply prod_le_prod (by intros; omega)
      intro q hq
      obtain ⟨a,b⟩ := mem_sdiff.mp hq
      exact le_of_not_gt (fun h => b (mem_filter.mpr ⟨a,h⟩))
    rw [prod_const] at g
    apply g.trans
    exact Nat.le_of_dvd hn ((prod_dvd_prod_of_subset _ _ (fun x => x) (sdiff_subset : T ⊆ n.primeFactors)).trans
      (Nat.prod_primeFactors_dvd n))
  have card : n.primeFactors.card = S.card + T.card := by
    dsimp [T]
    rw [card_sdiff_of_subset sub]
    have := card_le_card sub
    omega
  rw [←pow_mul,Nat.mul_comm, pow_mul,card,pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by positivity) small) large

theorem upper {N p : ℕ} (h : First) (hp : Free N p) :
    ∀ i < N, v i ≤ p^2 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,sel,_,_,_,_,_,_,_,_,_,_,_,_,factors,scale,_,_,fits,_,gt,_⟩ :=
    greedyWindows
  intro i hi
  have f : ∀ j < i, ¬p ∣ v j := fun j hj => hp.2 j (hj.trans hi)
  by_cases hd : 3 ≤ i → C (i-3) = 1
  · have := basicMore.1 _ _ hp.1 f hd
    nlinarith [hp.1.one_lt]
  push Not at hd
  obtain ⟨hh,hc⟩ := hd
  obtain ⟨n,rfl⟩ : ∃ n, i = n+3 := ⟨i-3,by omega⟩
  rw [Nat.add_sub_cancel] at hc
  have h0 := basics.2.2.2.1 n
  have cl : C n = 0 := by omega
  have ht : 1 < v (n+2) := gt (by omega)
  obtain ⟨q,hq,div⟩ := Nat.exists_prime_and_dvd (show v (n+2) ≠ 1 by omega)
  have ex : ∃ k, k < n+3 ∧ q ∣ v k := ⟨n+2,by omega,div⟩
  let k := Nat.find ex
  have hk : k < n+3 ∧ q ∣ v k := Nat.find_spec ex
  have fresh : ∀ l < k, ¬q ∣ v l :=
    fun l hl hdiv => Nat.find_min ex hl ⟨hl.trans hk.1,hdiv⟩
  have le := basicMore.1 k _ hp.1 (fun j hj => f j (hj.trans hk.1)) (h k q hq hk.2 fresh)
  have qle := (Nat.le_of_dvd (basics.1 k) hk.2).trans le
  have mask : p.Coprime (v n * v (n+1) * v (n+2)) := by
    rw [hp.1.coprime_iff_not_dvd, hp.1.dvd_mul, hp.1.dvd_mul]
    exact not_or.mpr ⟨not_or.mpr ⟨f _ (by omega),f _ (by omega)⟩,f _ (by omega)⟩
  have fit : W n q = 1 := fits cl hq ((factors hq).mpr (.inr (.inr div)))
  have scaled : W n (p*q) = 1 := scale fit mask
  have avail : ∀ j < n+3, v j ≠ p*q :=
    fun j hj he => f j hj (he.symm ▸ dvd_mul_right p q)
  have bd : v (n+3) ≤ p*q := sel (Nat.mul_pos hp.1.pos hq.pos) avail scaled
  exact bd.trans (by rw [sq];exact Nat.mul_le_mul_left _ qle)


theorem scale_exists : ∃ T : ℕ, ∀ {R N p : ℕ}, T ≤ R → 4 ≤ R → p ≤ 4 * R^8 →
    First → Free N p → Scale N (Nat.log 2 R) := by
  obtain ⟨T,ht⟩ := power_bound 55
  refine ⟨T,?_⟩
  intro R N p hT hR hP h hp i j k hi hj hk
  have P : p ≤ R^9 := hP.trans (by rw [show 9=8+1 from rfl, pow_succ R 8,Nat.mul_comm (R^8) R];exact Nat.mul_le_mul_right _ hR)
  have bd (l : ℕ) (hl : l < N) : v l ≤ R^18 := by
    refine (upper h hp l hl).trans ?_
    have := Nat.pow_le_pow_left P 2
    rwa [← pow_mul] at this
  let m := v i * (v j * v k)
  have H := basics.1
  have mpos : 0 < m := Nat.mul_pos (H _) (Nat.mul_pos (H _) (H _))
  have small : m ≤ R^54 := by
    have le := Nat.mul_le_mul (bd i hi) (Nat.mul_le_mul (bd j hj) (bd k hk))
    rwa [← pow_add, ← pow_add] at le
  have lim : 2^m.primeFactors.card ≤ R := by
    apply (Nat.pow_le_pow_iff_left (by decide : (55:ℕ) ≠ 0)).mp
    have := (ht m mpos).trans (Nat.mul_le_mul hT small)
    rw [pow_succ R 54, Nat.mul_comm (R^54)]
    exact this
  have he : m.primeFactors = (v i).primeFactors ∪ (v j*v k).primeFactors :=
    Nat.primeFactors_mul (H i).ne' (Nat.mul_pos (H j) (H k)).ne'
  rw [← he]
  exact Nat.le_log_of_pow_le (by decide) lim

theorem few (N p R : ℕ) (h : First) (hp : Free N p) (hR : 4 ≤ R) (hP : p ≤ 4*R^8)
    (cap : Scale N (Nat.log 2 R)) (gap : ShortRuns N p (R^2)) :
    (hi N p).card ≤ 8*R^7 := by
  have hroot : p.sqrt ≤ 2*R^4 := by
    have hh := Nat.sqrt_le p
    have h2 : p.sqrt*p.sqrt ≤ 2*R^4*(2*R^4) := by
      exact hh.trans (hP.trans_eq (by ring))
    rw [← sq,← sq] at h2
    exact (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp h2
  have hlog := Nat.pow_log_le_self 2 (show R ≠ 0 by omega)
  have ch := clusters h hp cap gap
  have hmul := Nat.mul_le_mul_right (R^2)
    (Nat.mul_le_mul_left 3 (Nat.mul_le_mul hroot hlog))
  have hh : R^2 ≤ R^7 := Nat.pow_le_pow_right (by omega) (by decide)
  nlinarith [show 3 ≤ R^2 by nlinarith]


end CleanStep
namespace OMA.R_oeis_a354732_R3

open CleanStep OMA.S_oeis_a354732

theorem entry_of_single (h : H1) : First := by
  intro i p pr div fresh he
  have eq : v i = p := h i p pr div fresh
  obtain ⟨n,rfl⟩ : ∃ n, i = n+3 := ⟨i-3,by omega⟩
  rw [Nat.add_sub_cancel]
  have c := basics.2.2.2.1 n
  by_contra hn
  obtain ⟨r,rr,_,e,_⟩ := basicMore.2.2.1 n p pr div fresh (by omega)
  nlinarith [pr.pos,rr.one_lt]


end OMA.R_oeis_a354732_R3
open CleanStep

theorem OMA.solution : OMA.R_oeis_a354732_R3.H3 := by
  intro h
  have one := OMA.R_oeis_a354732_R3.entry_of_single h
  obtain ⟨T,b⟩ := scale_exists
  refine ⟨T,?_⟩
  intro R N p ht gr bd pr hp gap
  have f : Free N p := ⟨pr,hp⟩
  exact few N p R one f gr bd (b ht gr bd one f) gap
