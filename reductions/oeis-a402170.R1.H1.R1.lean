import OMAReductions.R_oeis_a402170_R1

/-!
# Counting covered intervals before a greedy choice in row five

Reduction of oeis-a402170.R1.H1, using the additive statement by @mradon1337
and the reduction by @masmt555. See also @GUG11, note #1018961 on the
individual donor densities. Credit: @qtyan0721 with Codex (GPT-6).

For a column j use the unshifted S coordinates starting at 1. A certificate
starts with an empty interval and appends contiguous runs. Each run uses
one earlier row h. Every x in the run is already forbidden by some column
l < j in direction h. The direction is fixed across the run but the earlier
column may vary. A certificate reaching u rules out all x in [1,u).
Only the strict past of row five is used to certify a column. The depth
can be bounded by one constant over all prefix lengths.

There are three thresholds. Reaching the first two excludes the corresponding
row-two or row-three donor after a single cutoff depending only on v.
Reaching the row-four threshold rules out every positive row-four gap.
The two open questions below use complementary quotas with no moving v.
Both counts can be computed by jumping to the first unused translated
difference in each direction, taking the furthest endpoint at every round.
-/

open Finset OMA.S_oeis_a402170
open scoped Classical

namespace OMA.R_oeis_a402170_R1_H1_R1

/-- Eventually, for the first two thresholds, certify seven fifths
of the prefix length in total. A column can contribute twice. -/
def H1 : Prop := ∀ S : ℕ → ℕ → ℕ, IsSumArray S →
  ∃ d N : ℕ, ∀ T ≥ N, 7*T ≤ 5 * (((Ico 2 4 ×ˢ range T).filter (fun ij : ℕ × ℕ =>
    ∃ f : ℕ → ℕ, f 0 = 1 ∧
      (∀ r < d, f r ≤ f (r+1) ∧ ∃ h < 5, ∀ x ∈ Ico (f r) (f (r+1)),
        ∃ l < ij.2, x + S h l = S h ij.2 + S 5 l) ∧
      (ij.1 = 2 → 2*S 2 ij.2 ≤ 2*f d + ij.2) ∧
      (ij.1 = 3 → 7*S 3 ij.2 ≤ 7*f d + ij.2))).card)

/-- At the last threshold the excess over three fifths of the prefix
length is unbounded. This only concerns runs reaching S 4 j. -/
def H2 : Prop := ∀ S : ℕ → ℕ → ℕ, IsSumArray S →
  ∃ d : ℕ, ∀ K : ℕ, ∃ T : ℕ, 3*T + K ≤ 5 * (((range T).filter (fun j =>
    ∃ f : ℕ → ℕ, f 0 = 1 ∧
      (∀ r < d, f r ≤ f (r+1) ∧ ∃ h < 5, ∀ x ∈ Ico (f r) (f (r+1)),
        ∃ l < j, x + S h l = S h j + S 5 l) ∧ S 4 j ≤ f d)).card)

/-- A past-only certificate gives a lower bound, at any depth, in any row. -/
theorem covered {S : ℕ → ℕ → ℕ} (hs : IsSumArray S) {n j d : ℕ}
    {f : ℕ → ℕ} (base : f 0 = 1)
    (runs : ∀ r < d, f r ≤ f (r+1) ∧ ∃ h < n, ∀ x ∈ Ico (f r) (f (r+1)),
      ∃ l < j, x + S h l = S h j + S n l) :
    f d ≤ S n j := by
  induction d with
  | zero => rw [base]; exact OMA.R_oeis_a402170_R1.pos hs
  | succ d ih =>
    have prev := ih (fun r hr => runs r (by omega))
    by_contra! lt
    obtain ⟨_,h,hn,all⟩ := runs d (by omega)
    obtain ⟨l,lj,e⟩ := all (S n j) (mem_Ico.mpr ⟨prev,lt⟩)
    exact (hs.2.2 n j (by omega) (by omega)).1.2 h hn l lj e

/-- A finite bound valid even if the two depths differ. -/
theorem pressure {S : ℕ → ℕ → ℕ} (hs : IsSumArray S) (v T d e : ℕ) :
    let A := (Ico 2 4 ×ˢ range T).filter (fun ij : ℕ × ℕ =>
      ∃ f : ℕ → ℕ, f 0 = 1 ∧
        (∀ r < d, f r ≤ f (r+1) ∧ ∃ h < 5, ∀ x ∈ Ico (f r) (f (r+1)),
          ∃ l < ij.2, x + S h l = S h ij.2 + S 5 l) ∧
        (ij.1 = 2 → 2*S 2 ij.2 ≤ 2*f d + ij.2) ∧
        (ij.1 = 3 → 7*S 3 ij.2 ≤ 7*f d + ij.2))
    let B := (range T).filter (fun j =>
      ∃ f : ℕ → ℕ, f 0 = 1 ∧
        (∀ r < e, f r ≤ f (r+1) ∧ ∃ h < 5, ∀ x ∈ Ico (f r) (f (r+1)),
          ∃ l < j, x + S h l = S h j + S 5 l) ∧ S 4 j ≤ f e)
    let P := ((Ico 2 5 ×ˢ range T).filter (fun ij : ℕ × ℕ =>
      S 5 ij.2 + (8*v+17) ≤ S ij.1 ij.2)).filter (fun ij =>
      (ij.1=2 → 9*ij.2+16*S 5 ij.2 ≤ 16*(v+S 2 ij.2)+33) ∧
      (ij.1=3 → ij.2+6*S 5 ij.2 ≤ 6*(v+S 3 ij.2)+2))
    P.card + (A.card + B.card) ≤ 3*T := by
  intro A B P
  let B4 := ({4} : Finset ℕ) ×ˢ B
  have ab : Disjoint A B4 := by
    refine disjoint_left.mpr ?_
    intro x ax bx
    have lt := (mem_Ico.mp (mem_product.mp (mem_filter.mp ax).1).1).2
    have eq := mem_singleton.mp (mem_product.mp bx).1
    omega
  have all : P ∪ (A ∪ B4) ⊆ Ico 2 5 ×ˢ range T := by
    intro x hx
    rcases mem_union.mp hx with a|a
    · exact (mem_filter.mp (mem_filter.mp a).1).1
    rcases mem_union.mp a with b|b
    · obtain ⟨hi,hj⟩ := mem_product.mp (mem_filter.mp b).1
      have l := mem_Ico.mp hi
      exact mem_product.mpr ⟨mem_Ico.mpr ⟨l.1,by omega⟩,hj⟩
    · obtain ⟨hi,hj⟩ := mem_product.mp b
      rw [mem_singleton] at hi
      exact mem_product.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,(mem_filter.mp hj).1⟩
  have pa : Disjoint P (A ∪ B4) := by
    refine disjoint_left.mpr ?_
    rintro ⟨i,j⟩ hp hu
    have gap : S 5 j + (8*v+17) ≤ S i j := (mem_filter.mp (mem_filter.mp hp).1).2
    rcases mem_union.mp hu with a|b
    · obtain ⟨m,f,base,runs,second,third⟩ := mem_filter.mp a
      have lower := covered hs base runs
      have hi := mem_Ico.mp (mem_product.mp m).1
      obtain ⟨row2,row3⟩ := (mem_filter.mp hp).2
      dsimp only at hi lower row2 row3 second third
      rcases (show i=2 ∨ i=3 by omega) with rfl|rfl
      · specialize row2 rfl
        specialize second rfl
        omega
      · specialize row3 rfl
        specialize third rfl
        omega
    · obtain ⟨hi,m⟩ := mem_product.mp b
      have i4 : i=4 := mem_singleton.mp hi
      obtain ⟨_,f,base,runs,l⟩ := mem_filter.mp m
      have lower := covered hs base runs
      subst i
      change S 4 j ≤ f e at l
      change f e ≤ S 5 j at lower
      omega
  have count := card_le_card all
  rw [card_union_of_disjoint pa, card_union_of_disjoint ab] at count
  simpa [B4,card_product,Nat.card_Ico] using count

theorem main : H1 → H2 → OMA.R_oeis_a402170_R1.H1 := by
  intro first last S hs v _
  obtain ⟨d,N,countA⟩ := first S hs
  obtain ⟨e,countB⟩ := last S hs
  refine ⟨8*v+17,?_⟩
  intro K
  obtain ⟨T,ht⟩ := countB (5*K+5*N+1)
  have sub := card_filter_le (range T) (fun j =>
    ∃ f : ℕ → ℕ, f 0 = 1 ∧
      (∀ r < e, f r ≤ f (r+1) ∧ ∃ h < 5, ∀ x ∈ Ico (f r) (f (r+1)),
        ∃ l < j, x + S h l = S h j + S 5 l) ∧ S 4 j ≤ f e)
  rw [card_range] at sub
  have tn : N ≤ T := by omega
  specialize countA T tn
  have q := pressure hs v T d e
  dsimp only at q
  exact ⟨T,by omega⟩

end OMA.R_oeis_a402170_R1_H1_R1
