import OMAReductions.R_oeis_a064537_R1
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic

/-!
The finite stopping-time certificate splits a progression into its three next residue
classes. The infinite remainder only concerns seeds with no positive predecessor.
Credit @parton69 (Codex, gpt-6), Klaus Strassburger for the original conjecture,
@RoaringRagnar for the parent reduction, and @flash631 for notes #755438 and
#755629 about arithmetic progressions and the independently checked finite range.
-/

namespace TrafficStopping

private def step (n : ℕ) : ℕ :=
  if n % 3 = 1 then 5 * (n / 3) else 5 * (n / 3) + 3

private def stops (n : ℕ) : Prop := ∃ j : ℕ, (step^[j]) n % 3 = 0

private theorem stopZero {n : ℕ} (h : n % 3 = 0) : stops n := ⟨0,h⟩

private theorem stopPrev {n : ℕ} (h : stops (step n)) : stops n := by
  obtain ⟨j,hj⟩ := h
  exact ⟨j+1,by rwa [Function.iterate_succ_apply]⟩

private theorem stopNext {n : ℕ} (h₀ : n%3 ≠ 0) (h : stops n) : stops (step n) := by
  obtain ⟨j,hj⟩ := h
  cases j with
  | zero => exact (h₀ hj).elim
  | succ j => exact ⟨j,by rwa [Function.iterate_succ_apply] at hj⟩

private theorem stepShift (n d : ℕ) : step (n+3*d) = step n+5*d := by
  have hr : (n+3*d)%3=n%3 := by omega
  have hq : (n+3*d)/3=n/3+d := by omega
  unfold step
  rw [hr,hq]
  split <;> omega

-- A surviving prefix either stops or leaves a translated arithmetic progression.
private def runPrefix : ℕ → ℕ → Option ℕ
  | 0,n => some n
  | k+1,n => if n%3=0 then none else runPrefix k (step n)

private theorem prefixShift (k n d : ℕ) :
    runPrefix k (n+3^k*d) = (runPrefix k n).map (fun y => y+5^k*d) := by
  induction k generalizing n d with
  | zero => simp [runPrefix]
  | succ k ih =>
    have h₃ : n+3^(k+1)*d = n+3*(3^k*d) := by rw [pow_succ]; ring
    have h₅ : 5*(3^k*d)=3^k*(5*d) := by ring
    have h₅' : ∀ y, y+5^k*(5*d)=y+5^(k+1)*d := by intro; rw [pow_succ]; ring
    rw [h₃,runPrefix,runPrefix]
    have hr : (n+3*(3^k*d))%3=n%3 := by omega
    rw [hr]
    split
    · rfl
    · rw [stepShift,h₅,ih]
      simp [h₅']

private theorem prefixStops {k n : ℕ} (h : runPrefix k n=none) : stops n := by
  induction k generalizing n with
  | zero => contradiction
  | succ k ih =>
    rw [runPrefix] at h
    split at h
    · exact stopZero ‹_›
    · exact stopPrev (ih h)

private theorem prefixBack {k n y : ℕ} (h : runPrefix k n=some y) (hy : stops y) : stops n := by
  induction k generalizing n with
  | zero =>
    simp [runPrefix] at h
    simpa [h] using hy
  | succ k ih =>
    rw [runPrefix] at h
    split at h
    · contradiction
    · exact stopPrev (ih h)

-- Certify every seed y + d*t for t less than len in one discarded or split group.
private def covers : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,len,_,_ => len == 0
  | k+1,len,y,d =>
    if len=0 then true else if len=1 then (runPrefix (k+1) y).isNone else
      let branch := fun r : ℕ =>
        let y' := y+d*r
        y'%3==0 || covers k ((len+2-r)/3) (step y') (5*d)
      branch 0 && branch 1 && branch 2

private theorem coversSound {k len y d : ℕ} (h : covers k len y d=true)
    (t : ℕ) (ht : t<len) : stops (y+d*t) := by
  induction k generalizing len y d t with
  | zero => simp [covers] at h; omega
  | succ k ih =>
    have hn : len ≠ 0 := by omega
    by_cases h₁ : len=1
    · have ht₀ : t=0 := by omega
      have hRun : (runPrefix (k+1) y).isNone=true := by simpa [covers,hn,h₁] using h
      have htNone : runPrefix (k+1) y=none := Option.isNone_iff_eq_none.mp hRun
      simpa [ht₀] using prefixStops htNone
    · simp only [covers,if_neg hn,if_neg h₁,Bool.and_eq_true] at h
      let r := t%3
      let u := t/3
      have hr : r<3 := Nat.mod_lt _ (by decide)
      have hrepr : t=r+3*u := (Nat.mod_add_div t 3).symm
      have he : y+d*t=(y+d*r)+3*(d*u) := by rw [hrepr]; ring
      have hb : ((y+d*r)%3==0 || covers k ((len+2-r)/3) (step (y+d*r)) (5*d)) = true := by
        interval_cases r
        · exact h.1.1
        · exact h.1.2
        · exact h.2
      rcases Bool.or_eq_true_iff.mp hb with hz | hstep
      · have hz' : (y+d*r)%3=0 := by simpa using hz
        apply stopZero
        rw [he]
        omega
      · have hu : u<(len+2-r)/3 := by omega
        apply stopPrev
        rw [he,stepShift]
        simpa only [Nat.mul_assoc] using ih hstep u hu

private def verifyResidue (bound k fuel r : ℕ) : Bool :=
  match runPrefix k r with
  | none => true
  | some y => covers fuel ((bound+3^k-r)/3^k) y (5^k)

private theorem verifyResidueSound {bound k fuel r n : ℕ} (hn : n≤bound)
    (hr : n%3^k=r) (hcheck : verifyResidue bound k fuel r=true) : stops n := by
  let u := n/3^k
  have he : n = r+3^k*u := by simpa [hr,u] using (Nat.mod_add_div n (3^k)).symm
  have hpos : 0 < 3^k := by positivity
  have hu : u<(bound+3^k-r)/3^k := by
    apply (Nat.lt_div_iff_mul_lt hpos).mpr
    have hh : r+u*3^k≤bound := by rwa [Nat.mul_comm,← he]
    omega
  have hShift := prefixShift k r u
  cases hp : runPrefix k r with
  | none =>
    apply prefixStops (k:=k)
    rw [he,hShift,hp]
    rfl
  | some y =>
    apply prefixBack (k:=k) (y:=y+5^k*u)
    · rw [he,hShift,hp]
      rfl
    · exact coversSound (by simpa [verifyResidue,hp] using hcheck) u hu

private def verifyBatch (bound k fuel start width : ℕ) : Bool :=
  (List.range width).all fun i => verifyResidue bound k fuel (start+i)

private theorem verifyBatches {bound k fuel width chunks : ℕ}
    (hw : 0<width) (hh : 3^k≤width*chunks)
    (checked : ∀ j < chunks, verifyBatch bound k fuel (j*width) width=true)
    {n : ℕ} (hn : n≤bound) : stops n := by
  let r := n%3^k
  have hr : r<3^k := Nat.mod_lt _ (by positivity)
  have hq : r/width<chunks := (Nat.div_lt_iff_lt_mul hw).mpr (by simpa [mul_comm] using hr.trans_le hh)
  have hb := checked (r/width) hq
  have hzero := List.all_eq_true.mp hb (r%width) (List.mem_range.mpr (Nat.mod_lt _ hw))
  have he : r/width*width+r%width=r := by rw [Nat.mul_comm, Nat.add_comm, Nat.mod_add_div]
  apply verifyResidueSound hn (rfl : n%3^k=r)
  simpa [he] using hzero

-- If a seed lies in the image of a positive smaller seed, termination propagates to it.
private theorem stopByPrimitiveSeeds (B : ℕ) (finite : ∀ n≤B, stops n)
    (one : ∀ n, B<n → n%3=1 → n%5≠0 → n%5≠3 → stops n)
    (two : ∀ n, B<n → n%3=2 → n%5≠0 → n%5≠3 → stops n) : ∀ n, stops n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n≤B
    · exact finite n hn
    by_cases hz : n%3=0
    · exact stopZero hz
    by_cases h₀ : n%5=0
    · let m := 3*(n/5)+1
      have hm0 : m%3≠0 := by dsimp [m]; omega
      have hmn : m<n := by dsimp [m]; omega
      have hstep : step m=n := by unfold step m; split <;> omega
      exact hstep ▸ stopNext hm0 (ih m hmn)
    by_cases h₃ : n%5=3
    · let m := 3*(n/5)+2
      have hm0 : m%3≠0 := by dsimp [m]; omega
      have hmn : m<n := by dsimp [m]; omega
      have hstep : step m=n := by unfold step m; split <;> omega
      exact hstep ▸ stopNext hm0 (ih m hmn)
    rcases (show n%3=1 ∨ n%3=2 by omega) with hr | hr
    · exact one n (by omega) hr h₀ h₃
    · exact two n (by omega) hr h₀ h₃


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch0 : verifyBatch 100000000 5 53 (0*9) 9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch1 : verifyBatch 100000000 5 53 (1*9) 9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch2 : verifyBatch 100000000 5 53 (2*9) 9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch3 : verifyBatch 100000000 5 53 (3*9) 9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch4 : verifyBatch 100000000 5 53 (4*9) 9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch5 : verifyBatch 100000000 5 53 (5*9) 9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch6 : verifyBatch 100000000 5 53 (6*9) 9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch7 : verifyBatch 100000000 5 53 (7*9) 9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch8 : verifyBatch 100000000 5 53 (8*9) 9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch9 : verifyBatch 100000000 5 53 (9*9) 9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch10 : verifyBatch 100000000 5 53 (10*9) 9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch11 : verifyBatch 100000000 5 53 (11*9) 9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch12 : verifyBatch 100000000 5 53 (12*9) 9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch13 : verifyBatch 100000000 5 53 (13*9) 9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch14 : verifyBatch 100000000 5 53 (14*9) 9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch15 : verifyBatch 100000000 5 53 (15*9) 9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch16 : verifyBatch 100000000 5 53 (16*9) 9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch17 : verifyBatch 100000000 5 53 (17*9) 9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch18 : verifyBatch 100000000 5 53 (18*9) 9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch19 : verifyBatch 100000000 5 53 (19*9) 9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch20 : verifyBatch 100000000 5 53 (20*9) 9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch21 : verifyBatch 100000000 5 53 (21*9) 9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch22 : verifyBatch 100000000 5 53 (22*9) 9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch23 : verifyBatch 100000000 5 53 (23*9) 9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch24 : verifyBatch 100000000 5 53 (24*9) 9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch25 : verifyBatch 100000000 5 53 (25*9) 9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch26 : verifyBatch 100000000 5 53 (26*9) 9 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem checkedBatches (j : ℕ) (hj : j < 27) :
    verifyBatch 100000000 5 53 (j*9) 9=true := by
  interval_cases j
  · exact batch0
  · exact batch1
  · exact batch2
  · exact batch3
  · exact batch4
  · exact batch5
  · exact batch6
  · exact batch7
  · exact batch8
  · exact batch9
  · exact batch10
  · exact batch11
  · exact batch12
  · exact batch13
  · exact batch14
  · exact batch15
  · exact batch16
  · exact batch17
  · exact batch18
  · exact batch19
  · exact batch20
  · exact batch21
  · exact batch22
  · exact batch23
  · exact batch24
  · exact batch25
  · exact batch26

private theorem checkedRange (n : ℕ) (hn : n≤100000000) : stops n :=
  verifyBatches (by decide +kernel) (by decide +kernel) checkedBatches hn

end TrafficStopping

namespace OMA.R_oeis_a064537_R1_H2_R1
open TrafficStopping

/-- Remaining large seeds in the first non-stopping class with no predecessor. -/
def H1 : Prop :=
  let f := fun n : ℕ => if n%3=1 then 5*(n/3) else 5*(n/3)+3
  ∀ n : ℕ, 100000000 < n → n%3=1 → n%5≠0 → n%5≠3 → ∃ j : ℕ, f^[j] n%3=0

/-- Remaining large seeds in the second non-stopping class with no predecessor. -/
def H2 : Prop :=
  let f := fun n : ℕ => if n%3=1 then 5*(n/3) else 5*(n/3)+3
  ∀ n : ℕ, 100000000 < n → n%3=2 → n%5≠0 → n%5≠3 → ∃ j : ℕ, f^[j] n%3=0

theorem main : H1 → H2 → OMA.R_oeis_a064537_R1.H2 := by
  intro ho ht n _
  exact stopByPrimitiveSeeds 100000000 checkedRange ho ht n

end OMA.R_oeis_a064537_R1_H2_R1
