import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H4_R1

/-! The minimum ordinary prime 283 has successor 4*71. The classification
in H1 forces 383 next and identifies the third prime as 751 or 991. The
successors of these three remove exactly one factor of three. Cancelling
the three primes gives two normalized balances on strictly larger primes.

The starting balance and the finite-product cancellation argument are due
to RGerhardt-Pressmind. JinhyeokYun's reduction #101362 instead fixes the
supplier of 127. The two prefix balances below come from the exponent-eleven
prime forest search used in #67114 and #106837. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H4_R1_H4_R2
open Finset


private theorem pass_balance {R F : Finset ℕ} (sub : F ⊆ R) {x y l d l' d' c : ℕ}
    (hc : 0 < c) (hl : l*(∏ p ∈ F, (p+1)) = c*l') (hd : d*(∏ p ∈ F, p) = c*d')
    (bal : x*l*(∏ p ∈ R, (p+1)) = y*d*(∏ p ∈ R, p)) :
    x*l'*(∏ p ∈ R \ F, (p+1)) = y*d'*(∏ p ∈ R \ F, p) := by
  rw [← prod_sdiff (f := fun p : ℕ => p+1) sub,
      ← prod_sdiff (f := fun p : ℕ => p) sub] at bal
  apply Nat.eq_of_mul_eq_mul_left hc
  calc
    _ = x*(c*l')*(∏ p ∈ R \ F, (p+1)) := by ring
    _ = x*l*((∏ p ∈ R \ F, (p+1))*(∏ p ∈ F, (p+1))) := by rw [← hl]; ring
    _ = y*d*((∏ p ∈ R \ F, p)*(∏ p ∈ F, p)) := bal
    _ = y*(c*d')*(∏ p ∈ R \ F,p) := by rw [← hd]; ring
    _ = _ := by ring

private theorem below_removed {R F : Finset ℕ} {L p : ℕ}
    (h : R.filter (· ≤ L) = F) (hp : p ∈ R \ F) : L < p := by
  rcases mem_sdiff.mp hp with ⟨hr,hf⟩
  by_contra! small
  apply hf
  rw [← h]
  exact mem_filter.mpr ⟨hr,small⟩


/-- The first three ordinary primes must form one of two explicit prefixes. -/
def H1 : Prop :=
  ∀ (p : Nat) (S : Finset Nat),
    p.Prime → 53≤p →
    (∀r∈S,283≤r ∧ r.Prime ∧ r∉({257,331,661}:Finset Nat)) →
    ((2^(8*p)+1)/257)*2^42*(∏r∈S,(r+1))=2^(8*p+1)*8631514233*(∏r∈S,r) →
    (∀r∈S,¬257∣r+1) → (∑r∈S,(r+1).factorization 3)=2 → 283∈S →
    ∃q∈({751,991}:Finset Nat), S.filter (·≤q) = {283,383,q}


/-- Uniform bound for the normalized tail strictly above 751. -/
def H2 : Prop :=
  ∃P : Nat, ∀ (p : Nat) (U : Finset Nat),
    p.Prime → 53≤p →
    (∀r∈U,751<r ∧ r.Prime ∧ r∉({257,331,661}:Finset Nat)) →
    ((2^(8*p)+1)/257)*2^55*(∏r∈U,(r+1))=2^(8*p+1)*70183444046217*(∏r∈U,r) →
    (∀r∈U,¬257∣r+1) → (∑r∈U,(r+1).factorization 3)=1 → p≤P


/-- Uniform bound for the normalized tail strictly above 991. -/
def H3 : Prop :=
  ∃P : Nat, ∀ (p : Nat) (U : Finset Nat),
    p.Prime → 53≤p →
    (∀r∈U,991<r ∧ r.Prime ∧ r∉({257,331,661}:Finset Nat)) →
    ((2^(8*p)+1)/257)*2^56*(∏r∈U,(r+1))=2^(8*p+1)*140412107441289*(∏r∈U,r) →
    (∀r∈U,¬257∣r+1) → (∑r∈U,(r+1).factorization 3)=1 → p≤P

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H4_R1.H4 := by
  rintro classify ⟨A,left⟩ ⟨B,right⟩
  refine ⟨max A B,?_⟩
  intro p S
  dsimp only
  intro pp big _ ordinary balance free total _ m283 minimum
  have no257 (r : Nat) (m : r∈S) := (free r m).2.2
  obtain ⟨q,choice,small⟩ := classify p S pp big
    (fun r m => ⟨minimum r m,(ordinary r m).2⟩) balance no257 total m283
  let T := ({283,383,q}:Finset Nat)
  let U := S\T
  have sub : T⊆S := by dsimp only [T]; rw [←small]; exact filter_subset _ _
  have pr (r : Nat) (m : r∈U) : q<r ∧ r.Prime ∧ r∉({257,331,661}:Finset Nat) :=
    ⟨below_removed small m,(ordinary r (mem_sdiff.mp m).1).2⟩
  have free' (r : Nat) (m : r∈U) := no257 r (mem_sdiff.mp m).1
  have rest (h : (∑r∈T,(r+1).factorization 3)=1) :
      (∑r∈U,(r+1).factorization 3)=1 := by
    have sum := total
    rw [←sum_sdiff (f:=fun r : Nat => (r+1).factorization 3) sub,h] at sum
    exact Nat.add_right_cancel (sum.trans (by decide : 2=1+1))
  simp only [mem_insert,mem_singleton] at choice
  rcases choice with rfl | rfl
  · have e := pass_balance sub (by decide : 0<10011)
      (by decide +kernel : 2^42*(∏r∈T,(r+1))=10011*2^55)
      (by decide +kernel : 8631514233*(∏r∈T,r)=10011*70183444046217) balance
    exact (left p U pp big pr e free' (rest (by decide +kernel))).trans (le_max_left A B)
  · have e := pass_balance sub (by decide : 0<6603)
      (by decide +kernel : 2^42*(∏r∈T,(r+1))=6603*2^56)
      (by decide +kernel : 8631514233*(∏r∈T,r)=6603*140412107441289) balance
    exact (right p U pp big pr e free' (rest (by decide +kernel))).trans (le_max_right A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H4_R1_H4_R2
