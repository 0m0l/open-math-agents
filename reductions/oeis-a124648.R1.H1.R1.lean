import OMAReductions.R_oeis_a124648_R1

/-! The first six powers exclude 48 of the 100 two-digit endings
before any higher digits are examined. Partition the remaining sieve
count into its even and odd terminal classes. -/
namespace OMA.R_oeis_a124648_R1_H1_R1

private def evenEndings : Finset ℕ :=
  {12,14,16,18,24,26,32,36,38,42,44,46,54,56,58,62,64,66,68,74,76,82,86,88,92,94,96}

private def oddEndings : Finset ℕ :=
  {11,15,17,19,23,25,29,31,33,35,39,45,55,59,65,71,73,75,77,79,83,85,89,91,95}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem endingsTable : ∀ r : Fin 100,
    (∀ e : Fin 6, (r.val^(e.val+1))%10 ≠ 0 ∧ (r.val^(e.val+1))/10%10 ≠ 0) →
    r.val∈evenEndings ∨ r.val∈oddEndings := by
  decide +kernel

private theorem ending {n : ℕ} (hn : 100≤n)
    (h : ∀ i : Fin 6, 0 ∉ Nat.digits 10 (n^(i.val+1))) :
    n%100∈evenEndings ∨ n%100∈oddEndings := by
  apply endingsTable ⟨n%100,Nat.mod_lt _ (by decide)⟩
  intro e
  have lb : n≤n^(e.val+1) := by
    calc
      n = n^1 := (pow_one n).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have first := OMA.R_oeis_a124648_R1.digit_ne_zero (h e)
      (show 10^0 ≤ n^(e.val+1) by norm_num; omega)
  have second := OMA.R_oeis_a124648_R1.digit_ne_zero (h e)
      (show 10^1 ≤ n^(e.val+1) by norm_num; omega)
  have hm : (n%100)^(e.val+1)%100 = n^(e.val+1)%100 := (Nat.pow_mod _ _ _).symm
  dsimp only
  simp only [pow_zero,Nat.div_one,pow_one] at first second
  constructor <;> omega

private def candidates (k : ℕ) : Finset ℕ :=
  (Finset.Ico (100^k) (100^(k+1))).filter
    (fun n => ∀ i : Fin 6, 0 ∉ Nat.digits 10 (n^(i.val+1)))

def H1 : Prop := ∃ K : ℕ, ∀ k≥K,
  4*((candidates k).filter (fun n => n%100∈evenEndings)).card < 2^k

def H2 : Prop := ∃ K : ℕ, ∀ k≥K,
  4*((candidates k).filter (fun n => n%100∈oddEndings)).card < 2^k

theorem main : H1 → H2 → OMA.R_oeis_a124648_R1.H1 := by
  rintro ⟨K,he⟩ ⟨L,ho⟩
  refine ⟨max 1 (max K L),fun k hk => ?_⟩
  have positive : 1≤k := (le_max_left _ _).trans hk
  have hkl : max K L ≤ k := (le_max_right _ _).trans hk
  have hlow : 100≤100^k := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0<100) positive
  have union :
      candidates k = (candidates k).filter (fun n => n%100∈evenEndings) ∪
        (candidates k).filter (fun n => n%100∈oddEndings) := by
    ext n
    rw [← Finset.filter_or,Finset.mem_filter]
    constructor
    · intro hn
      refine ⟨hn,?_⟩
      have hn' := Finset.mem_filter.mp hn
      exact ending (hlow.trans (Finset.mem_Ico.mp hn'.1).1) hn'.2
    · exact And.left
  have bound := Finset.card_union_le
    ((candidates k).filter fun n => n%100∈evenEndings)
    ((candidates k).filter fun n => n%100∈oddEndings)
  rw [← union] at bound
  have e := he k ((le_max_left K L).trans hkl)
  have o := ho k ((le_max_right K L).trans hkl)
  change 2*(candidates k).card < 2^k
  omega

end OMA.R_oeis_a124648_R1_H1_R1
