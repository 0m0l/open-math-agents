import OMAStatements.S_mo_347828
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

open OMA.S_mo_347828
open scoped BigOperators

namespace OMA.P_mo_347828

lemma transportedZero (C : IntCochainComplex) {a b : Int} (h : a = b) :
    h ▸ (C.obj a).zero = (C.obj b).zero := by
  cases h
  rfl

def ZeroDiff (C : IntCochainComplex) : Prop :=
  ∀ k x, C.d k x = (C.obj (k + 1)).zero

lemma shiftZero {C : IntCochainComplex} (h : ZeroDiff C) (s : Int) :
    ZeroDiff (shiftComplex C s) := by
  intro k x
  change (C.obj (s+k)).carrier at x
  change Int.add_assoc s k 1 ▸ C.d (s+k) x = (C.obj (s+(k+1))).zero
  rw [h (s+k) x]
  exact transportedZero C _

lemma zeroCoh {C : IntCochainComplex} (h : ZeroDiff C) (k : Int) :
    HasZeroCohomology C k ↔ ∀ x : (C.obj k).carrier, x = (C.obj k).zero := by
  constructor
  · intro hh x
    obtain ⟨y, hy⟩ := hh (k-1) (by omega) x (h k x)
    rw [h, transportedZero] at hy
    exact hy.symm
  · intro hh m hm x _
    subst k
    exact ⟨(C.obj m).zero, (h m _).trans (hh x).symm⟩

lemma groupZero (P : Prop) [Decidable P] :
    (∀ x : (if P then ZAb else TrivialAb).carrier,
      x = (if P then ZAb else TrivialAb).zero) ↔ ¬ P := by
  let Z (G : AbGroupData) := ∀ x : G.carrier, x = G.zero
  change Z (if P then ZAb else TrivialAb) ↔ ¬ P
  by_cases h : P
  · rw [if_pos h]
    exact ⟨fun H _ => (by decide : (1 : Int) ≠ 0) (H (1 : Int)), fun H => (H h).elim⟩
  · rw [if_neg h]
    exact ⟨fun _ => h, fun _ x => by cases x; rfl⟩

lemma ptCoh (k : Int) : HasZeroCohomology (shiftComplex nearby1Stalk (-1)) k ↔ k ≠ 0 := by
  exact (zeroCoh (shiftZero (shiftZero (C := ptComplex) (fun _ _ => rfl) 1) (-1)) k).trans
    ((groupZero (1 + (-1 + k) = 0)).trans (by omega))

lemma sphereCoh (r : Nat) (s k : Int) :
    HasZeroCohomology (shiftComplex (naiveNearbyStalk r) s) k ↔
      ¬ ((r : Int) + (s + k) = 0 ∨ (r : Int) + (s + k) = ((2*r-1 : Nat) : Int)) :=
  (zeroCoh (shiftZero (shiftZero (C := sphereComplex (2*r-1)) (fun _ _ => rfl) r) s) k).trans
    (groupZero _)

lemma baseCoh (r : Nat) (k : Int) :
    HasZeroCohomology (naiveNearbyStalk r) k ↔
      ¬ ((r : Int) + k = 0 ∨ (r : Int) + k = ((2*r-1 : Nat) : Int)) :=
  (zeroCoh (shiftZero (C := sphereComplex (2*r-1)) (fun _ _ => rfl) r) k).trans (groupZero _)

variable {r : Nat}

lemma countClear (m : Fin r → Bool) (i : Fin r) (k : Nat) (hk : k ≤ r) :
    countTrueUpTo (clearBit m i) k hk + (if i.val < k ∧ m i = true then 1 else 0) =
      countTrueUpTo m k hk := by
  induction k with
  | zero => simp [countTrueUpTo]
  | succ k ih =>
    have h := ih (Nat.le_of_succ_le hk)
    by_cases e : (⟨k,hk⟩ : Fin r) = i
    · have ev : k = i.val := congrArg Fin.val e
      simp only [countTrueUpTo, clearBit, e, if_pos rfl]
      rw [← ev] at h ⊢
      cases hi : m i <;> simp_all
    · have ne : i.val ≠ k := fun hv => e (Fin.ext hv.symm)
      have lt : i.val < k+1 ↔ i.val < k := by omega
      simp only [countTrueUpTo, clearBit, if_neg e, lt]
      omega

lemma countAll (k : Nat) (hk : k ≤ r) :
    countTrueUpTo (fun _ : Fin r => true) k hk = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [countTrueUpTo, ih]

lemma sumPrefix (f : Fin r → Int) (k : Nat) (hk : k ≤ r) :
    sumFinUpTo f k hk = ∑ i : Fin k, f (Fin.castLE hk i) := by
  induction k with
  | zero => simp [sumFinUpTo]
  | succ k ih => rw [sumFinUpTo, ih, Fin.sum_univ_castSucc]; rfl

def weight (m : Fin r → Bool) (i : Fin r) : Int :=
  if m i then altSign (countTrueUpTo m i.val (Nat.le_of_lt i.isLt)) else 0

lemma diffSum (c : (Fin r → Bool) → Int) (m : Fin r → Bool) :
    cechDiff r c m = ∑ i, weight m i * c (clearBit m i) := by
  unfold cechDiff
  rw [sumPrefix]
  apply Finset.sum_congr rfl
  intro i _
  change (if m i then _ else _) = _
  cases hi : m i <;> simp [weight, hi]

lemma clearComm (m : Fin r → Bool) (i j : Fin r) :
    clearBit (clearBit m i) j = clearBit (clearBit m j) i := by
  funext x
  by_cases hi : x = i <;> by_cases hj : x = j <;> simp [clearBit, hi, hj]

lemma signNext (n : Nat) : altSign (n+1) = -altSign n := by
  unfold altSign
  split <;> split <;> omega

lemma weightAnti (m : Fin r → Bool) (i j : Fin r) :
    weight m i * weight (clearBit m i) j = -(weight m j * weight (clearBit m j) i) := by
  suffices ordered : ∀ a b : Fin r, a.val < b.val →
      weight m a * weight (clearBit m a) b = -(weight m b * weight (clearBit m b) a) by
    rcases lt_trichotomy i.val j.val with hij | hij | hij
    · exact ordered i j hij
    · rcases Fin.ext hij with rfl
      simp [weight, clearBit]
    · simpa using congrArg Neg.neg (ordered j i hij).symm
  intro a b hab
  have ne : a ≠ b := fun h => by subst b; omega
  cases ha : m a <;> cases hb : m b <;>
    simp [weight, clearBit, ha, hb, ne, Ne.symm ne]
  have ha' := countClear m b a.val (Nat.le_of_lt a.isLt)
  have hb' := countClear m a b.val (Nat.le_of_lt b.isLt)
  simp [ha, hb, hab, show ¬ b.val < a.val by omega] at ha' hb'
  rw [ha', ← hb', signNext]
  ring

lemma diffSq (c : (Fin r → Bool) → Int) (m : Fin r → Bool) :
    cechDiff r (cechDiff r c) m = 0 := by
  simp only [diffSum, Finset.mul_sum, ← mul_assoc]
  let f := fun i j => weight m i * weight (clearBit m i) j * c (clearBit (clearBit m i) j)
  change ∑ i, ∑ j, f i j = 0
  have anti (i j) : f i j = -f j i := by
    dsimp [f]
    rw [weightAnti, clearComm m i j, neg_mul]
  have h : ∑ i, ∑ j, f i j = -(∑ i, ∑ j, f i j) := by
    calc
      _ = ∑ j, ∑ i, f i j := Finset.sum_comm
      _ = ∑ j, ∑ i, -f j i := by
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => anti i j
      _ = _ := by simp only [Finset.sum_neg_distrib]
  omega

lemma diffValid {e : Fin r → Int} {q : Int} {c : (Fin r → Bool) → Int}
    (hc : IsCechCochain r e q c) : IsCechCochain r e (q+1) (cechDiff r c) := by
  intro m hm
  rw [diffSum]
  apply Finset.sum_eq_zero
  intro i _
  cases hi : m i
  · simp [weight, hi]
  · apply mul_eq_zero_of_right
    apply hc
    rcases hm with hn | hn
    · left
      have h := countClear m i r le_rfl
      simp [hi, i.isLt] at h
      omega
    · right
      intro hv
      apply hn
      intro j hj
      have h := hv j hj
      by_cases hji : j = i <;> simp_all [clearBit]

lemma topSupport {q : Int} {c : (Fin r → Bool) → Int}
    (hc : IsCechCochain r (fun _ => -1) q c) (m : Fin r → Bool)
    (h : c m ≠ 0) : m = (fun _ => true) ∧ q + 1 = (r : Int) := by
  have hv : MonomialInOpen r (fun _ => -1) m := not_not.mp fun hn => h (hc m (Or.inr hn))
  have he : m = (fun _ => true) := funext fun i => hv i (by norm_num)
  subst m
  exact ⟨rfl, (not_ne_iff.mp (fun hn => h (hc _ (Or.inl hn)) :
    ¬ ((countTrueUpTo (fun _ : Fin r => true) r le_rfl : Int) ≠ q+1))).symm.trans (by rw [countAll])⟩

lemma collinearFiber {x u v : Fin r → Int} (hx : NonZeroVec r x)
    (hu : Collinear r x u) (hv : Collinear r x v) : Collinear r u v := by
  obtain ⟨k, hk⟩ := hx
  intro i j
  apply mul_left_cancel₀ (mul_ne_zero hk hk)
  linear_combination (x k * v j) * hu k i - (x k * v i) * hu k j +
    (x i * u k) * hv k j - (x j * u k) * hv k i

end OMA.P_mo_347828

open OMA.P_mo_347828

theorem OMA.solution : type_of% @OMA.S_mo_347828.main := by
  classical
  refine ⟨⟨fun h => (ptCoh 0).mp h rfl, fun k => (ptCoh k).mpr⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    have hcast : ((2*r-1 : Nat) : Int) = 2*(r : Int)-1 := by omega
    refine ⟨?_, ?_, by omega, ?_⟩
    · unfold HasNonzeroCohomology
      rw [baseCoh]
      omega
    · unfold HasNonzeroCohomology
      rw [baseCoh, hcast]
      omega
    · intro s hs
      by_cases h : (r : Int) + s = 0
      · have hz := (sphereCoh r s ((2*r-1 : Nat) : Int)).mp (hs.2 _ (by omega))
        omega
      · have hz := (sphereCoh r s (-(r : Int)-s)).mp (hs.2 _ (by omega))
        omega
  · exact fun _ _ _ _ hc => ⟨diffValid hc, diffSq _⟩
  · intro m q hq c hc mask
    apply hc
    left
    rw [countTrueUpTo, countTrueUpTo]
    split <;> omega
  · intro r hr
    let c : (Fin r → Bool) → Int := fun m => if m = (fun _ => true) then 1 else 0
    refine ⟨c, ?_, ?_, ?_⟩
    · intro m hm
      by_cases h : m = (fun _ => true)
      · subst m
        rcases hm with hm | hm
        · rw [countAll] at hm
          omega
        · exact False.elim (hm fun _ _ => rfl)
      · simp [c, h]
    · intro m
      rw [diffSum]
      apply Finset.sum_eq_zero
      intro i _
      have hn : clearBit m i ≠ (fun _ => true) := by
        intro hh
        have := congrFun hh i
        simp [clearBit] at this
      simp [c, hn]
    · intro b hb
      have bz : ∀ m, b m = 0 := by
        intro m
        by_contra hn
        have := (topSupport hb m hn).2
        omega
      exact ⟨fun _ => true, by simp [diffSum, bz, c]⟩
  · constructor <;> unfold deckAction1 <;> intros <;> omega
  · intro r d hr hd
    omega
  · intro r x hx
    refine ⟨⟨⟨x, x, hx, fun i j => mul_comm _ _⟩, rfl⟩, ?_⟩
    intro p q hp hq
    exact collinearFiber hx (hp ▸ p.incident) (hq ▸ q.incident)
  · intro p q _ _ i j
    rw [Subsingleton.elim i j]
  · intro r hr
    let a : Fin r := ⟨0, by omega⟩
    let b : Fin r := ⟨1, by omega⟩
    let e (k i : Fin r) : Int := if i = k then 1 else 0
    let p (k : Fin r) : BlowUpPoint r :=
      ⟨fun _ => 0, e k, ⟨k, by simp [e]⟩, fun i j => by simp⟩
    have line (k : Fin r) (t : Int) (ht : t ≠ 0) (q : BlowUpPoint r)
        (hq : q.base = fun i => t * (p k).dir i) : Collinear r q.dir (p k).dir := by
      have hn : NonZeroVec r (fun i => t * (p k).dir i) := ⟨k, by simpa [p, e]⟩
      apply collinearFiber hn (hq ▸ q.incident)
      intro i j
      ring
    refine ⟨p a, p b, rfl, rfl, line a, line b, ?_⟩
    intro h
    have ne : a ≠ b := fun h => by have := congrArg Fin.val h; contradiction
    simpa [p, e, ne, Ne.symm ne] using h a b
