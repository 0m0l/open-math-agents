import OMAReductions.R_opg_exact_colorings_of_graphs_R2_H2_R1
import Mathlib

-- Reduction opg-exact-colorings-of-graphs.R2.H2.R1.H3.R2
-- Credit: @treybeathard-jpg
-- Inspired by the sparse block construction in Žarko Ranđelović,
-- arXiv:2512.04233. We use four-sets, a finite first-moment bound
-- and two choices of matching multiplicity to get explicit constants.

namespace EricksonTail

lemma binom_ratio (D M l : ℕ) (h : D ≤ M) :
    D.choose l * M^l ≤ M.choose l * D^l := by
  induction l with
  | zero => simp
  | succ j ih =>
    have h' : (D-j)*M ≤ (M-j)*D := by
      by_cases hd : D ≤ j
      · simp [Nat.sub_eq_zero_of_le hd]
      · rw [Nat.sub_mul, Nat.sub_mul, mul_comm D M]
        exact Nat.sub_le_sub_left (Nat.mul_le_mul_left j h) _
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos j)
    calc
      D.choose (j+1)*M^(j+1)*(j+1)
        = D.choose j*M^j*((D-j)*M) := by
          rw [mul_right_comm _ _ (j+1), Nat.choose_succ_right_eq D j, pow_succ M]
          ring
      _ ≤ M.choose j*D^j*((M-j)*D) := Nat.mul_le_mul ih h'
      _ = M.choose (j+1)*D^(j+1)*(j+1) := by
          symm
          rw [mul_right_comm _ _ (j+1), Nat.choose_succ_right_eq M j, pow_succ D]
          ring

private theorem choose_le_eleven_fourths {n r : ℕ} (hr : 0 < r) :
    (n.choose r : ℝ) ≤ ((11/4) * n / r) ^ r := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hTaylor : (r : ℝ) ^ r / (r.factorial : ℝ) ≤ (11/4) ^ r := by
    calc
      _ ≤ Real.exp (r : ℝ) := Real.pow_div_factorial_le_exp (r : ℝ) hrR.le r
      _ = Real.exp 1 ^ r := by simp [← Real.exp_nat_mul]
      _ ≤ (11/4) ^ r := pow_le_pow_left₀ (Real.exp_pos _).le (show Real.exp 1 ≤ 11/4 from Real.exp_one_lt_d9.le.trans (by norm_num)) _
  calc
    _ ≤ (n : ℝ) ^ r / (r.factorial : ℝ) := Nat.choose_le_pow_div r n
    _ = ((n : ℝ) / r) ^ r * ((r : ℝ) ^ r / (r.factorial : ℝ)) := by
      rw [div_pow]
      field_simp
    _ ≤ ((n : ℝ) / r) ^ r * (11/4) ^ r := mul_le_mul_of_nonneg_left hTaylor (by positivity)
    _ = ((11/4) * n / r) ^ r := by rw [← mul_pow]; congr 1; ring

private theorem choose_four_le_scaled (s N : ℕ) (hSN : s ≤ N) (hN : 0 < N) :
    (s.choose 4 : ℝ) ≤ (s / (N : ℝ)) ^ 4 * (N.choose 4 : ℝ) := by
  have h : (s.choose 4 : ℝ) * (N : ℝ)^4 ≤ (N.choose 4 : ℝ) * (s : ℝ)^4 := by
    exact_mod_cast binom_ratio s N 4 hSN
  have hpos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [div_pow]
  calc
    _ ≤ ((N.choose 4 : ℝ) * (s : ℝ)^4) / (N : ℝ)^4 := (le_div_iff₀ (pow_pos hpos 4)).mpr h
    _ = _ := by ring

theorem union_arithmetic {k N : ℕ} (hk : 4 ≤ k) (hN : 112 * (k+1) ≤ N) :
    let l := (k+2)/2
    2 * N.choose (k+1) * (2*N).choose l * ((k+1).choose 4)^l < (N.choose 4)^l := by
  let s := k + 1
  let l := (k + 2) / 2
  change 2 * N.choose s * (2 * N).choose l * (s.choose 4)^l < (N.choose 4)^l
  have hs : 0 < s := by omega
  have hl : 0 < l := by omega
  have hl3 : 3 ≤ l := by omega
  have hs2l : s ≤ 2 * l := by omega
  have hSN : s ≤ N := by omega
  let x : ℝ := N / s
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hlR : (0 : ℝ) < l := by exact_mod_cast hl
  have hNR : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hx : (112 : ℝ) ≤ x := by
    apply (le_div_iff₀ hsR).mpr
    exact_mod_cast hN
  have hx0 : 0 < x := by linarith
  have hA : (N.choose s : ℝ) ≤ ((11/4)*x)^s := by
    simpa [x, mul_div_assoc] using (choose_le_eleven_fourths (n:=N) hs)
  have hB : ((2*N).choose l : ℝ) ≤ (11*x)^l := by
    refine (choose_le_eleven_fourths (n:=2*N) hl).trans (pow_le_pow_left₀ (by positivity) ?_ _)
    have hr : (s : ℝ) ≤ 2 * l := by exact_mod_cast hs2l
    push_cast
    change (11/4) * (2 * (N : ℝ)) / l ≤ 11 * ((N : ℝ) / s)
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hlR hsR).mpr
    exact (show (11/4) * (2 * (N : ℝ)) * (s : ℝ) ≤ (11 * (N : ℝ)) * l by
      nlinarith only [mul_le_mul_of_nonneg_right hr (show 0 ≤ (N : ℝ) from hNR.le)])
  have hC : (s.choose 4 : ℝ) ≤ (1/x)^4 * (N.choose 4 : ℝ) := by
    simpa [x, div_div_eq_mul_div] using choose_four_le_scaled s N hSN (by omega)
  have hpow : ((11/4)*x)^s ≤ ((11/4)*x)^(2*l) := by
    apply pow_le_pow_right₀ _ hs2l
    linarith
  have hconstant : ((1331/16) : ℝ) / x ≤ 3 / 4 := by
    apply (div_le_iff₀ hx0).mpr
    linarith
  have hquarter : (3/4 : ℝ)^l ≤ 27/64 := by
    calc
      _ ≤ (3/4 : ℝ)^3 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hl3
      _ = _ := by norm_num
  have hD : (0 : ℝ) < N.choose 4 := by
    exact_mod_cast Nat.choose_pos (by omega : 4 ≤ N)
  have hreal :
      2 * (N.choose s : ℝ) * ((2*N).choose l : ℝ) * (s.choose 4 : ℝ)^l
        < (N.choose 4 : ℝ)^l := by
    calc
      _ ≤ 2 * ((11/4)*x)^(2*l) * (11*x)^l * ((1/x)^4 * (N.choose 4 : ℝ))^l := by
        gcongr
        exact hA.trans hpow
      _ = 2 * (((11/4)*x)^2 * (11*x) * ((1/x)^4 * (N.choose 4 : ℝ)))^l := by
        rw [pow_mul, mul_pow (((11/4)*x)^2 * (11*x)), mul_pow (((11/4)*x)^2) (11*x)]
        ac_rfl
      _ = 2 * (((1331/16)/x) * (N.choose 4 : ℝ))^l := by
        congr 2
        field_simp
        ring
      _ = (2 * ((1331/16)/x)^l) * (N.choose 4 : ℝ)^l := by rw [mul_pow, mul_assoc]
      _ < _ := by
        apply (mul_lt_iff_lt_one_left (pow_pos hD _)).mpr
        have H := (pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (1331/16)/x) hconstant l).trans hquarter
        linarith
  exact_mod_cast hreal

end EricksonTail

open Finset
namespace EricksonTail

lemma cutoff_count {k N l : ℕ} (_hk : 4 ≤ k) (hN : k+1 ≤ N) (hl : l ≤ 2*N)
    (hM : 2*N ≤ N.choose 4)
    (bound : 2*N.choose (k+1)*(2*N).choose l*((k+1).choose 4)^l < (N.choose 4)^l) :
    2*(N.choose (k+1)*(((k+1).choose 4).choose l*((N.choose 4-l).choose (2*N-l))))
      < (N.choose 4).choose (2*N) := by
  let M := N.choose 4
  let D := (k+1).choose 4
  let R := (M-l).choose (2*N-l)
  let A := N.choose (k+1)
  have hR : 0 < R := Nat.choose_pos (Nat.sub_le_sub_right hM l)
  have hC : 0 < M.choose l := Nat.choose_pos (hl.trans hM)
  have hrat := binom_ratio D M l (Nat.choose_le_choose 4 hN)
  have hQ : 0 < (2*N).choose l := Nat.choose_pos hl
  change 2*A*(2*N).choose l*D^l < M^l at bound
  change 2*(A*(D.choose l*R)) < M.choose (2*N)
  apply Nat.lt_of_mul_lt_mul_right (a := (2*N).choose l*M^l)
  calc
    _ = 2*A*(2*N).choose l * (D.choose l * M^l) * R := by ring
    _ ≤ 2*A*(2*N).choose l * (M.choose l * D^l) * R :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hrat)
    _ = 2*A*(2*N).choose l * D^l * (M.choose l * R) := by ring
    _ < M^l * (M.choose l * R) :=
      Nat.mul_lt_mul_of_pos_right bound (Nat.mul_pos hC hR)
    _ = M.choose (2*N)*((2*N).choose l * M^l) := by
      rw [← mul_assoc (M.choose (2*N)), Nat.choose_mul hl, mul_comm (M^l)]

/-- Union bound. A bad sample contains an l-subset of the blocks inside some (k+1)-set. -/
theorem dense_count {k N : ℕ} (_hk : 4 ≤ k) (hN : k + 1 ≤ N)
    (hM : 2*N ≤ N.choose 4)
    (bound : let l := (k+2)/2
             2*N.choose (k+1)*(2*N).choose l*((k+1).choose 4)^l < (N.choose 4)^l) :
    let U := (univ : Finset (Fin N)).powersetCard 4
    let samples := U.powersetCard (2*N)
    2*(samples.filter (fun B => ∃ S ∈ (univ : Finset (Fin N)).powersetCard (k+1),
      k < 2*(B.filter (· ⊆ S)).card)).card < samples.card := by
  intro U samples
  let l := (k+2)/2
  let sets := (univ : Finset (Fin N)).powersetCard (k+1)
  let extensions := fun A : Finset (Finset (Fin N)) =>
    ((U \ A).powersetCard (2*N-l)).image (fun B => A ∪ B)
  let offenders := fun S : Finset (Fin N) =>
    ((S.powersetCard 4).powersetCard l).biUnion extensions
  have hU : U.card = N.choose 4 := by simp [U]
  have hsets : sets.card = N.choose (k+1) := by simp [sets]
  have hsamples : samples.card = (N.choose 4).choose (2*N) := by
    rw [show samples = U.powersetCard (2*N) from rfl, card_powersetCard,hU]
  have sub : samples.filter (fun B => ∃ S ∈ sets, k < 2*(B.filter (· ⊆ S)).card)
      ⊆ sets.biUnion offenders := by
    intro B hb
    obtain ⟨hB,S,hS,hlarge⟩ := mem_filter.mp hb
    obtain ⟨hbu,hbs⟩ := mem_powersetCard.mp hB
    obtain ⟨A,hA,ha⟩ := exists_subset_card_eq
      (show l ≤ (B.filter (· ⊆ S)).card by dsimp [l]; omega)
    have hab := hA.trans (filter_subset _ _)
    apply mem_biUnion.mpr
    refine ⟨S,hS,mem_biUnion.mpr ⟨A,mem_powersetCard.mpr ⟨?_,ha⟩,?_⟩⟩
    · intro X hX
      obtain ⟨hxb,hxs⟩ := mem_filter.mp (hA hX)
      exact mem_powersetCard.mpr ⟨hxs,(mem_powersetCard.mp (hbu hxb)).2⟩
    · refine mem_image.mpr ⟨B \ A,mem_powersetCard.mpr ⟨?_,?_⟩,union_sdiff_of_subset hab⟩
      · exact sdiff_subset_sdiff hbu Subset.rfl
      · rw [card_sdiff_of_subset hab,hbs,ha]
  have single (S) (hs : S ∈ sets) :
      (offenders S).card ≤ ((k+1).choose 4).choose l * ((N.choose 4-l).choose (2*N-l)) := by
    let choices := (S.powersetCard 4).powersetCard l
    have hcs : choices.card = ((k+1).choose 4).choose l := by
      simp [choices,(mem_powersetCard.mp hs).2]
    calc
      _ ≤ ∑ A ∈ choices, (extensions A).card := card_biUnion_le
      _ ≤ ∑ _A ∈ choices, (N.choose 4-l).choose (2*N-l) := by
        apply sum_le_sum
        intro A hA
        obtain ⟨has,ha⟩ := mem_powersetCard.mp hA
        have hau : A ⊆ U := has.trans (powersetCard_mono (subset_univ _))
        exact card_image_le.trans (by rw [card_powersetCard,card_sdiff_of_subset hau,hU,ha])
      _ = _ := by simp [hcs]
  rw [hsamples]
  apply lt_of_le_of_lt _ (cutoff_count (l:=l) _hk hN (by dsimp [l]; omega) hM bound)
  apply Nat.mul_le_mul_left
  calc
    _ ≤ (sets.biUnion offenders).card := card_le_card sub
    _ ≤ ∑ S ∈ sets, (offenders S).card := card_biUnion_le
    _ ≤ ∑ _S ∈ sets, ((k+1).choose 4).choose l * ((N.choose 4-l).choose (2*N-l)) :=
        sum_le_sum single
    _ = _ := by simp [hsets]

end EricksonTail

namespace EricksonTail

open Finset

private theorem clash_mem {V : Type*} [DecidableEq V] {B : Finset (Finset V)}
    {p : Finset V × Finset V} :
    p ∈ ((B).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card)) ↔ p.1 ∈ B ∧ p.2 ∈ B ∧ p.1 ≠ p.2 ∧ 2 ≤ (p.1 ∩ p.2).card := by
  simp only [mem_filter, mem_offDiag, and_assoc]

/-- Discarding one vertex-set from each remaining collision gives a linear family. -/
private theorem extract_linear {V : Type*} [DecidableEq V] (B : Finset (Finset V)) :
    ∃ C ⊆ B, 2 * B.card ≤ 2 * C.card + (((B).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card))).card ∧
      ∀ X ∈ C, ∀ Y ∈ C, X ≠ Y → (X ∩ Y).card ≤ 1 := by
  classical
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    by_cases good : ∀ X ∈ B, ∀ Y ∈ B, X ≠ Y → (X ∩ Y).card ≤ 1
    · exact ⟨B, Subset.rfl, Nat.le_add_right _ _, good⟩
    · push Not at good
      obtain ⟨X, hX, Y, hY, hXY, hb⟩ := good
      obtain ⟨C, hC, hc, hlin⟩ := ih (B.erase X) (Finset.erase_ssubset hX)
      refine ⟨C, hC.trans (Finset.erase_subset X B), ?_, hlin⟩
      have hsub : ((B.erase X).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card)) ⊆ ((B).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card)) := by
        intro p hp
        obtain ⟨hp₁, hp₂, hne, hcap⟩ := clash_mem.mp hp
        exact clash_mem.mpr ⟨mem_of_mem_erase hp₁, mem_of_mem_erase hp₂, hne, hcap⟩
      have hXYcl : (X,Y) ∈ ((B).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card)) := clash_mem.mpr ⟨hX,hY,hXY,hb⟩
      have hb' : 2 ≤ (X ∩ Y).card := hb
      have hYXcl : (Y,X) ∈ ((B).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card)) :=
        clash_mem.mpr ⟨hY,hX,hXY.symm,by simpa only [inter_comm Y X] using hb'⟩
      have hXYnew : (X,Y) ∉ ((B.erase X).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card)) :=
        fun h => notMem_erase _ _ (clash_mem.mp h).1
      have hYXnew : (Y,X) ∉ ((B.erase X).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card)) :=
        fun h => notMem_erase _ _ (clash_mem.mp h).2.1
      have hne : (X,Y) ≠ (Y,X) := fun h => hXY (congrArg Prod.fst h)
      have hsub' : insert (X,Y) (insert (Y,X) (((B.erase X).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card)))) ⊆ ((B).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card)) :=
        insert_subset_iff.mpr ⟨hXYcl,insert_subset_iff.mpr ⟨hYXcl,hsub⟩⟩
      have hlt := card_le_card hsub'
      rw [card_insert_of_notMem (by simp [hne,hXYnew]),
        card_insert_of_notMem hYXnew] at hlt
      have hp := Finset.card_erase_of_mem hX
      have hpos : 0 < B.card := Finset.card_pos.mpr ⟨X,hX⟩
      omega

/-- A fixed four-set has at most six choices of the shared pair. The other two
vertices of a colliding four-set have at most `N^2` choices. -/
private theorem partners_bound {N : ℕ} (X : Finset (Fin N)) (hX : X.card = 4) :
    let U := (univ : Finset (Fin N)).powersetCard 4
    (U.filter fun Y => X ≠ Y ∧ 2 ≤ (X ∩ Y).card).card ≤ 3 * N ^ 2 := by
  classical
  let U := (univ : Finset (Fin N)).powersetCard 4
  let Qs := X.powersetCard 2
  let choices (Q : Finset (Fin N)) :=
    ((univ : Finset (Fin N)).powersetCard 2).image (fun R => Q ∪ R)
  change (U.filter _).card ≤ _
  have hsub : U.filter (fun Y => X ≠ Y ∧ 2 ≤ (X ∩ Y).card) ⊆ Qs.biUnion choices := by
    intro Y hY
    obtain ⟨hYu, _, hcut⟩ := mem_filter.mp hY
    obtain ⟨Q, hQ, hQc⟩ := Finset.exists_subset_card_eq hcut
    have hQX : Q ⊆ X := fun a ha => (mem_inter.mp (hQ ha)).1
    have hQY : Q ⊆ Y := fun a ha => (mem_inter.mp (hQ ha)).2
    have hYc : Y.card = 4 := (mem_powersetCard.mp hYu).2
    have hR : (Y \ Q).card = 2 := by
      rw [card_sdiff_of_subset hQY, hYc, hQc]
    refine mem_biUnion.mpr ⟨Q, mem_powersetCard.mpr ⟨hQX,hQc⟩,?_⟩
    exact mem_image.mpr ⟨Y \ Q, mem_powersetCard.mpr ⟨subset_univ _,hR⟩,
      union_sdiff_of_subset hQY⟩
  calc
    _ ≤ (Qs.biUnion choices).card := card_le_card hsub
    _ ≤ ∑ Q ∈ Qs, (choices Q).card := card_biUnion_le
    _ ≤ ∑ _Q ∈ Qs, N.choose 2 := by
      apply sum_le_sum
      intro Q _
      have h := card_image_le (s := (univ : Finset (Fin N)).powersetCard 2)
        (f := fun R => Q ∪ R)
      simpa using h
    _ = 6 * N.choose 2 := by simp [Qs, sum_const, hX, smul_eq_mul,
      show Nat.choose 4 2 = 6 by decide]
    _ ≤ 3 * N^2 := by
      have h : 2 * N.choose 2 = N * (N-1) := by
        simpa [Nat.descFactorial_succ, Nat.factorial_succ, Nat.mul_comm] using
          (Nat.descFactorial_eq_factorial_mul_choose N 2).symm
      have hle := Nat.mul_le_mul_left N (Nat.sub_le N 1)
      rw [← h, ← pow_two] at hle
      omega

/-- The ordered collision count on the complete candidate family. -/
private theorem total_clashes {N : ℕ} :
    let U := (univ : Finset (Fin N)).powersetCard 4
    (((U).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card))).card ≤ U.card * (3 * N ^ 2) := by
  classical
  dsimp only
  let U := (univ : Finset (Fin N)).powersetCard 4
  let row (X : Finset (Fin N)) :=
    (U.filter fun Y => X ≠ Y ∧ 2 ≤ (X ∩ Y).card).image (fun Y => (X,Y))
  change (((U).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card))).card ≤ _
  have hrs : ((U).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card)) = U.biUnion row := by
    ext p
    rcases p with ⟨X,Y⟩
    rw [clash_mem]
    simp only [mem_biUnion, row, mem_image, mem_filter, Prod.mk.injEq]
    constructor
    · rintro ⟨hx,hy,hn,hc⟩
      exact ⟨X,hx,Y,⟨hy,hn,hc⟩,rfl,rfl⟩
    · rintro ⟨_, hx, _,⟨hy,hn,hc⟩,rfl,rfl⟩
      exact ⟨hx,hy,hn,hc⟩
  calc
    _ = (U.biUnion row).card := congrArg card hrs
    _ ≤ ∑ X ∈ U, (row X).card := card_biUnion_le
    _ ≤ ∑ _X ∈ U, 3 * N ^ 2 := by
      apply sum_le_sum
      intro X hX
      exact card_image_le.trans (partners_bound X (mem_powersetCard.mp hX).2)
    _ = _ := by simp [sum_const, smul_eq_mul, U]

/-- The number of samples containing two distinct specified members. -/
private theorem pair_in_samples {A : Type*} [DecidableEq A] (U : Finset A)
    (K : ℕ) {X Y : A} (hX : X ∈ U) (hY : Y ∈ U) (hne : X ≠ Y) :
    ((U.powersetCard K).filter fun B => X ∈ B ∧ Y ∈ B).card ≤
      (U.card - 2).choose (K - 2) := by
  classical
  let S := (U.powersetCard K).filter fun B => X ∈ B ∧ Y ∈ B
  let T := (U \ {X,Y}).powersetCard (K-2)
  have hi : Set.InjOn (fun B : Finset A => B \ {X,Y}) (↑S) := by
    intro B hB C hC eq
    have hB' := (mem_filter.mp hB).2
    have hC' := (mem_filter.mp hC).2
    ext z
    by_cases h : z ∈ ({X,Y} : Finset A)
    · simp only [mem_insert, mem_singleton] at h
      rcases h with rfl|rfl <;> simp [hB',hC']
    · have eq' : B \ {X,Y} = C \ {X,Y} := eq
      simpa [h] using (show z ∈ B \ {X,Y} ↔ z ∈ C \ {X,Y} by rw [eq'])
  have hsub : S.image (fun B : Finset A => B \ {X,Y}) ⊆ T := by
    intro Z hZ
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hZ
    obtain ⟨hB',hbX,hbY⟩ := mem_filter.mp hB
    obtain ⟨hsub,hBc⟩ := mem_powersetCard.mp hB'
    have hpair : ({X,Y} : Finset A) ⊆ B := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl|rfl <;> assumption
    exact mem_powersetCard.mpr ⟨fun z hz => mem_sdiff.mpr ⟨hsub (mem_sdiff.mp hz).1, (mem_sdiff.mp hz).2⟩, by
      simp [card_sdiff_of_subset hpair, hBc, hne]⟩
  have hn : ({X,Y} : Finset A) ⊆ U := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl|rfl <;> assumption
  have hTc : T.card = (U.card-2).choose (K-2) := by
    simp [T, card_sdiff_of_subset hn, hne]
  rw [← hTc, ← card_image_of_injOn hi]
  exact card_le_card hsub

/-- Double-count sample-collision incidences. -/
private theorem clash_sum {V : Type*} [DecidableEq V] (U : Finset (Finset V)) (K : ℕ) :
    (∑ B ∈ U.powersetCard K, (((B).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card))).card) ≤
      (((U).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card))).card * (U.card-2).choose (K-2) := by
  classical
  let S := U.powersetCard K
  have sf (B : Finset (Finset V)) (hB : B ∈ S) :
      ((B).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card)) = (((U).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card))).filter (fun p => p.1 ∈ B ∧ p.2 ∈ B) := by
    have hsub := (mem_powersetCard.mp hB).1
    ext p
    rw [clash_mem, mem_filter, clash_mem]
    exact ⟨fun h => ⟨⟨hsub h.1,hsub h.2.1,h.2.2⟩,h.1,h.2.1⟩,
      fun h => ⟨h.2.1,h.2.2,h.1.2.2⟩⟩
  calc
    (∑ B ∈ S, (((B).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card))).card) =
        ∑ B ∈ S, ∑ p ∈ ((U).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card)), if p.1 ∈ B ∧ p.2 ∈ B then (1 : ℕ) else 0 := by
      apply sum_congr rfl
      intro B hB
      rw [sf B hB, sum_boole]
      simp
    _ = ∑ p ∈ ((U).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card)), ∑ B ∈ S, if p.1 ∈ B ∧ p.2 ∈ B then (1 : ℕ) else 0 :=
      sum_comm
    _ ≤ ∑ _p ∈ ((U).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card)), (U.card-2).choose (K-2) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨h1,h2,hne,_⟩ := clash_mem.mp hp
      rw [sum_boole]
      exact pair_in_samples U K h1 h2 hne
    _ = _ := by simp [sum_const, smul_eq_mul]


private theorem pair_choose_identity (M K : ℕ) (hK : 2 ≤ K) :
    M * (M-1) * (M-2).choose (K-2) = K * (K-1) * M.choose K := by
  have eq := congrArg (2 * ·) (Nat.choose_mul (n := M) (k := K) (s := 2) hK)
  have h (n : ℕ) : 2 * n.choose 2 = n * (n-1) := by
    simpa [Nat.descFactorial_succ, Nat.factorial_succ, Nat.mul_comm] using
      (Nat.descFactorial_eq_factorial_mul_choose n 2).symm
  calc
    _ = 2 * (M.choose 2 * (M-2).choose (K-2)) := by rw [← h]; ring
    _ = 2 * (M.choose K * K.choose 2) := eq.symm
    _ = _ := by rw [← h K]; ring

private theorem choose4_lower {N : ℕ} (hN : 650 ≤ N) :
    24 * N ^ 3 < N.choose 4 - 1 := by
  have eq : 24 * N.choose 4 = N * (N-1) * (N-2) * (N-3) := by
    simpa [Nat.descFactorial_succ, Nat.factorial_succ, Nat.mul_assoc, Nat.mul_comm,
      Nat.mul_left_comm] using (Nat.descFactorial_eq_factorial_mul_choose N 4).symm
  have hprod : 199^3 * N^4 ≤ (200^3 * 24) * N.choose 4 := by
    calc
      _ = N*(199*N)*(199*N)*(199*N) := by ring
      _ ≤ N*(200*(N-1))*(200*(N-2))*(200*(N-3)) := by
        apply Nat.mul_le_mul
        · apply Nat.mul_le_mul
          · exact Nat.mul_le_mul_left _ (by omega)
          · omega
        · omega
      _ = _ := by
        rw [show (200 : ℕ)^3 * 24 * N.choose 4 = 200^3 * (24 * N.choose 4) by ring, eq]
        ring
  have hprod' : 199^3 * N^4 ≤ 199^3 * (25*N.choose 4) := by
    refine hprod.trans ?_
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide)
  have lower : N^4 ≤ 25*N.choose 4 := Nat.le_of_mul_le_mul_left hprod' (by decide)
  have hn3 : 1 ≤ N^3 := Nat.one_le_pow _ _ (by omega)
  have hstrict : 25*(24*N^3+1) < N^4 := by
    calc
      _ ≤ 25*(25*N^3) := by
        apply Nat.mul_le_mul_left
        omega
      _ = (25*25)*N^3 := by ring
      _ < N*N^3 := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      _ = N^4 := by ring
  have h := hstrict.trans_le lower
  omega

/-- Fewer than half the samples fail to contain a sufficiently large linear subfamily. -/
theorem collisions {N : ℕ} (hN : 650 ≤ N) :
    let U := (Finset.univ : Finset (Fin N)).powersetCard 4
    let samples := U.powersetCard (2*N)
    2 * (samples.filter (fun B => ¬ ∃ C ∈ B.powerset,
      3*N/2 ≤ C.card ∧ ∀ X ∈ C, ∀ Y ∈ C, X ≠ Y → (X ∩ Y).card ≤ 1)).card
      < samples.card := by
  classical
  let U := (univ : Finset (Fin N)).powersetCard 4
  let S := U.powersetCard (2*N)
  let bad := S.filter fun B => ¬ ∃ C ∈ B.powerset,
    3*N/2 ≤ C.card ∧ ∀ X ∈ C, ∀ Y ∈ C, X ≠ Y → (X ∩ Y).card ≤ 1
  let M := U.card
  let K := 2*N
  let A := M.choose K
  let R := (M-2).choose (K-2)
  change 2 * bad.card < S.card
  have hS : S.card = A := card_powersetCard _ _
  have hM : M = N.choose 4 := by simp [M,U]
  have lower : 24 * N^3 < M-1 := hM ▸ choose4_lower hN
  have hK : 2 ≤ K := by dsimp [K]; omega
  have h3 : N ≤ N^3 := by
    calc
      N = N * 1 := by ring
      _ ≤ N * N^2 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))
      _ = N^3 := by ring
  have hKM : K ≤ M := by dsimp [K]; omega
  have hA : 0 < A := Nat.choose_pos hKM
  have per_bd (B : Finset (Finset (Fin N))) (hB : B ∈ bad) : N ≤ (((B).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card))).card := by
    obtain ⟨hBS, hbad⟩ := mem_filter.mp hB
    have hBc : B.card = 2*N := (mem_powersetCard.mp hBS).2
    obtain ⟨C,hsub,hcl,hlin⟩ := extract_linear B
    have hnot : C.card < 3*N/2 := by
      by_contra! h
      exact hbad ⟨C,mem_powerset.mpr hsub,h,hlin⟩
    omega
  have markov : bad.card * N ≤ M*(3*N^2)*R := by
    calc
      _ = ∑ _B ∈ bad, N := by simp [sum_const, smul_eq_mul]
      _ ≤ ∑ B ∈ bad, (((B).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card))).card := sum_le_sum per_bd
      _ ≤ ∑ B ∈ S, (((B).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card))).card :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
      _ ≤ (((U).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card))).card * R := clash_sum U K
      _ ≤ _ := Nat.mul_le_mul_right _ total_clashes
  have scale : ((M-1)*N) * bad.card ≤ (12*N^4) * A := by
    calc
      _ = (M-1)*(bad.card*N) := by ring
      _ ≤ (M-1)*(M*(3*N^2)*R) := Nat.mul_le_mul_left _ markov
      _ = (3*N^2)*(M*(M-1)*R) := by ring
      _ = (3*N^2)*(K*(K-1)*A) := by rw [pair_choose_identity M K hK]
      _ ≤ (3*N^2)*(K*K*A) := by
        gcongr
        exact Nat.sub_le _ _
      _ = (12*N^4)*A := by dsimp [K]; ring
  have strict : 24 * N^4 < (M-1)*N := by
    calc
      _ = (24*N^3)*N := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right lower (by omega)
  rw [hS]
  by_contra! h
  have impossible : ((M-1)*N)*A ≤ (24*N^4)*A := calc
    _ ≤ ((M-1)*N)*(2*bad.card) := Nat.mul_le_mul_left _ h
    _ = 2*(((M-1)*N)*bad.card) := by ring
    _ ≤ 2*((12*N^4)*A) := Nat.mul_le_mul_left _ scale
    _ = _ := by ring
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right strict hA)) impossible


end EricksonTail
namespace EricksonTail

/-- The least triangular number covering a positive integer, allowing a shift of one or two. -/
lemma ceiling_choice {y h : ℕ} (hy : h < y) :
    ∃ n, h+(n-1).choose 2 < y ∧ y ≤ h+n.choose 2 := by
  have ex : ∃ n : ℕ, y ≤ h+n.choose 2 := by
    refine ⟨y+2,?_⟩
    rw [Nat.choose_two_right,show y+2-1=y+1 by omega]
    have : 2*y ≤ (y+2)*(y+1) := by nlinarith
    omega
  let n := Nat.find ex
  have hi : y ≤ h+n.choose 2 := Nat.find_spec ex
  have hn : n ≠ 0 := by
    intro e
    rw [e] at hi
    norm_num at hi
    omega
  exact ⟨n,lt_of_not_ge (Nat.find_min ex (show n-1<n by omega)),hi⟩

lemma target_choice {m : ℕ} (hm : 8 ≤ m) :
    ∃ k h w : ℕ, 5 ≤ k ∧ (h=1 ∨ h=2) ∧ m ≤ h+k.choose 2 ∧
      h+(k-1).choose 2 < m ∧
      ((w=2 ∧ Odd (h+k.choose 2-m)) ∨
       (w=1 ∧ k-2=h+k.choose 2-m ∧ 5 ≤ k)) := by
  obtain ⟨k,hl,hu⟩ := ceiling_choice (y:=m) (h:=1) (by omega)
  have hk : 5 ≤ k := by
    by_contra! hbad
    have h := Nat.choose_le_choose 2 (show k ≤ 4 by omega)
    rw [show Nat.choose 4 2 = 6 by decide] at h
    omega
  have step : k.choose 2 = (k-1).choose 2 + (k-1) := by
    have he := Nat.choose_succ_succ (k-1) 1
    rw [show (k-1).succ = k by omega,Nat.choose_one_right,add_comm] at he
    exact he
  by_cases high : k-2 = 1+k.choose 2-m
  · exact ⟨k,1,1,hk,Or.inl rfl,hu,hl,Or.inr ⟨rfl,high,hk⟩⟩
  by_cases odd : (1+k.choose 2-m)%2 = 1
  · exact ⟨k,1,2,hk,Or.inl rfl,hu,hl,Or.inl ⟨rfl,⟨(1+k.choose 2-m)/2,by omega⟩⟩⟩
  · exact ⟨k,2,2,hk,Or.inr rfl,by omega,by omega,
      Or.inl ⟨rfl,⟨(2+k.choose 2-m)/2,by omega⟩⟩⟩

lemma paint_choice {n c h w : ℕ} (hn : 5 ≤ n) (hl : h+(n-1).choose 2 < c)
    (hu : c ≤ h+n.choose 2) (hw : w=1 ∨ w=2) :
    ∃ N b : ℕ, n ≤ N ∧ b ≤ 3*N/2 ∧ c+w*b = h+N.choose 2 := by
  have h0 : n.choose 2 = (n-1).choose 2 + (n-1) := by
    have he := Nat.choose_succ_succ (n-1) 1
    rw [show (n-1).succ = n by omega,Nat.choose_one_right,add_comm] at he
    exact he
  rcases hw with rfl|rfl
  · exact ⟨n,h+n.choose 2-c,le_rfl,by omega,by omega⟩
  · by_cases e : (h+n.choose 2-c)%2=0
    · exact ⟨n,(h+n.choose 2-c)/2,le_rfl,by omega,by omega⟩
    · have h1 : (n+1).choose 2 = n.choose 2 + n := by
        simpa [add_comm] using Nat.choose_succ_succ n 1
      have h2 : (n+2).choose 2 = (n+1).choose 2 + (n+1) := by
        exact (Nat.choose_succ_succ (n+1) 1).trans (by rw [Nat.choose_one_right,add_comm])
      exact ⟨n+2,(h+(n+2).choose 2-c)/2,by omega,by omega,by omega⟩

lemma missing_small (t : ℕ) (ht : t=2 ∨ t=4 ∨ t=5) :
    ¬ ∃ n a b : ℕ, 4*a+6*b ≤ n ∧ t+3*a+8*b = n*(n-1)/2 := by
  rintro ⟨n,a,b,hs,he⟩
  have hn : n ≤ 5 := by
    by_contra! hn
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 6 ≤ n by omega)
    rw [hj] at he hs
    rw [show 6+j-1=5+j by omega] at he
    have upper : (6+j)*(5+j) ≤ 2*(t+3*a+8*b)+1 := by omega
    have lo : 30+11*j ≤ (6+j)*(5+j) := by nlinarith
    omega
  interval_cases n <;> norm_num at he <;> omega

end EricksonTail
namespace EricksonTail
open Finset

/-- A linear family with controlled number of blocks in every (k+1)-set. -/
theorem sparse_family {k N b : ℕ} (hk : 5 ≤ k) (hN : 112*(k+1) ≤ N)
    (hb : b ≤ 3*N/2) :
    ∃ B : Finset (Finset (Fin N)), B.card = b ∧
      (∀ X ∈ B, X.card = 4) ∧ (∀ X ∈ B, ∀ Y ∈ B, X ≠ Y → (X ∩ Y).card ≤ 1) ∧
      ∀ S : Finset (Fin N), S.card = k+1 → 2*(B.filter (· ⊆ S)).card ≤ k := by
  classical
  let U := (univ : Finset (Fin N)).powersetCard 4
  let samples := U.powersetCard (2*N)
  let excess := samples.filter (fun B => ∃ S ∈ (univ : Finset (Fin N)).powersetCard (k+1),
    k < 2*(B.filter (· ⊆ S)).card)
  let clashes := samples.filter (fun B => ¬ ∃ C ∈ B.powerset,
    3*N/2 ≤ C.card ∧ ∀ X ∈ C, ∀ Y ∈ C, X ≠ Y → (X ∩ Y).card ≤ 1)
  have hc : 2*clashes.card < samples.card := collisions (by omega)
  have hM : 2*N ≤ N.choose 4 := by
    by_contra! hsmall
    have : samples.card = 0 := by simp [samples,U,Nat.choose_eq_zero_of_lt hsmall]
    omega
  have he : 2*excess.card < samples.card := dense_count (by omega : 4 ≤ k)
    (by omega : k+1 ≤ N) hM (union_arithmetic (by omega) hN)
  have hbad : ¬ samples ⊆ clashes ∪ excess := by
    intro h
    have := (card_le_card h).trans (card_union_le _ _)
    omega
  obtain ⟨A,ha,hgood⟩ := not_subset.mp hbad
  have useful : ∃ C ∈ A.powerset,
      3*N/2 ≤ C.card ∧ ∀ X ∈ C, ∀ Y ∈ C, X ≠ Y → (X ∩ Y).card ≤ 1 := by
    by_contra bad
    exact hgood (mem_union_left _ (mem_filter.mpr ⟨ha,bad⟩))
  obtain ⟨C,hcA,hsize,hl⟩ := useful
  obtain ⟨B,hbc,hbe⟩ := exists_subset_card_eq (hb.trans hsize)
  have hba : B ⊆ A := hbc.trans (mem_powerset.mp hcA)
  refine ⟨B,hbe,?_,fun X hx Y hy => hl X (hbc hx) Y (hbc hy),?_⟩
  · intro X hx
    exact (mem_powersetCard.mp ((mem_powersetCard.mp ha).1 (hba hx))).2
  · intro S hs
    by_contra! hgt
    have hsub : B.filter (· ⊆ S) ⊆ A.filter (· ⊆ S) := filter_subset_filter _ hba
    have hlarge := lt_of_lt_of_le hgt (Nat.mul_le_mul_left 2 (card_le_card hsub))
    exact hgood (mem_union_right _ (mem_filter.mpr
      ⟨ha,S,mem_powersetCard.mpr ⟨subset_univ _,hs⟩,hlarge⟩))

lemma choose_size_linear {c m h k n : ℕ} (hk : 5 ≤ k) (hh : h=1 ∨ h=2)
    (hl : h+(k-1).choose 2 < m) (hc : 30000*m ≤ c) (hn : c ≤ h+n.choose 2) :
    112*(k+1) ≤ n := by
  rw [Nat.choose_two_right,show k-1-1=k-2 by omega] at hl
  rw [Nat.choose_two_right] at hn
  have hs : 3*(k+1)^2 + 4 ≤ 14*m := by
    obtain ⟨j,ej⟩ := Nat.exists_eq_add_of_le hk
    rw [ej,show 5+j-1=4+j by omega,show 5+j-2=3+j by omega] at hl
    rw [ej]
    have hprod : (4+j)*(3+j)+4 ≤ 2*m := by
      have heven : Even ((4+j)*(3+j)) := by
        rcases Nat.even_or_odd j with h|h
        · exact (show Even (4+j) from Even.add (by decide) h).mul_right _
        · exact Even.mul_left (show Even (3+j) from Odd.add_odd (by decide) h) _
      obtain ⟨u,hu⟩ := heven
      omega
    nlinarith
  have hu : 2*c ≤ 4+n*(n-1) := by omega
  have ht := Nat.mul_le_mul_left n (Nat.sub_le n 1)
  have h1 : (112*(k+1))^2 ≤ n^2 := by nlinarith
  nlinarith

end EricksonTail


namespace EricksonTail

open Finset

private theorem exists_repaint {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (left right : ι ↪ α) (separate : ∀ i j, left i ≠ right j) :
    ∃ paint : α → α, ∀ S : Finset α,
      (S.image paint).card = S.card - (univ.filter (fun i => left i ∈ S ∧ right i ∈ S)).card := by
  classical
  let paint (x : α) : α := if h : ∃ j, right j = x then left h.choose else x
  let doubleHits (S : Finset α) : Finset ι :=
    univ.filter (fun j => left j ∈ S ∧ right j ∈ S)
  let retained (S : Finset α) : Finset α := S \ (doubleHits S).image right

  have repaint_left (j : ι) : paint (left j) = left j := by
      have h : ¬ ∃ i, right i = left j := fun ⟨i, hi⟩ => separate j i hi.symm
      simp [paint, h]

  have repaint_right (j : ι) : paint (right j) = left j := by
      let h : ∃ i, right i = right j := ⟨j, rfl⟩
      dsimp only [paint]
      rw [dif_pos h, right.injective h.choose_spec]

  have repaint_unmatched {x : α} (h : ∀ j, right j ≠ x) : paint x = x := by
      simp [paint, not_exists.mpr h]

  have retained_image (S : Finset α) :
        (retained S).image (paint) = S.image (paint) := by
      refine Subset.antisymm (image_subset_image (sdiff_subset)) ?_
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      by_cases hr : x ∈ retained S
      · exact mem_image.mpr ⟨x, hr, rfl⟩
      · have hd : x ∈ (doubleHits S).image right := by
          by_contra notmem
          exact hr (mem_sdiff.mpr ⟨hx, notmem⟩)
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hd
        have hleft : left i ∈ S := (mem_filter.mp hi).2.1
        have hkeep : left i ∈ retained S := by
          refine mem_sdiff.mpr ⟨hleft, ?_⟩
          rintro hbad
          obtain ⟨j, hj, hbad⟩ := mem_image.mp hbad
          exact separate i j hbad.symm
        exact mem_image.mpr ⟨left i, hkeep, by rw [repaint_left, repaint_right]⟩

  have injective_retained (S : Finset α) :
        Set.InjOn (paint) (retained S) := by
      intro x hx y hy equal
      have hxS : x ∈ S := (mem_sdiff.mp hx).1
      have hyS : y ∈ S := (mem_sdiff.mp hy).1
      by_cases ex : ∃ i, right i = x
      · obtain ⟨i, rfl⟩ := ex
        rw [repaint_right] at equal
        by_cases ey : ∃ j, right j = y
        · obtain ⟨j, rfl⟩ := ey
          rw [repaint_right] at equal
          rw [left.injective equal]
        · rw [repaint_unmatched (not_exists.mp ey)] at equal
          have hits : i ∈ doubleHits S := mem_filter.mpr ⟨mem_univ _, equal ▸ hyS, hxS⟩
          exact False.elim ((mem_sdiff.mp hx).2 (mem_image.mpr ⟨i, hits, rfl⟩))
      · rw [repaint_unmatched (not_exists.mp ex)] at equal
        by_cases ey : ∃ i, right i = y
        · obtain ⟨i, rfl⟩ := ey
          rw [repaint_right] at equal
          have hits : i ∈ doubleHits S := mem_filter.mpr ⟨mem_univ _, equal ▸ hxS, hyS⟩
          exact False.elim ((mem_sdiff.mp hy).2 (mem_image.mpr ⟨i, hits, rfl⟩))
        · rwa [repaint_unmatched (not_exists.mp ey)] at equal

  have palette_card (S : Finset α) :
        (S.image (paint)).card = S.card - (doubleHits S).card := by
      rw [← retained_image S, card_image_of_injOn (injective_retained S)]
      have subset : (doubleHits S).image right ⊆ S := by
        intro a ha
        obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
        exact (mem_filter.mp hi).2.2
      change (S \ (doubleHits S).image right).card = _
      rw [card_sdiff_of_subset subset, card_image_of_injective _ right.injective]

  exact ⟨paint, palette_card⟩

theorem exists_internal_palette {V : Type*} [Fintype V] [DecidableEq V]
    (B : Finset (Finset V)) (hf : ∀ X ∈ B, X.card = 4)
    (hp : ∀ X ∈ B, ∀ Y ∈ B, X ≠ Y → (X ∩ Y).card ≤ 1)
    {w : ℕ} (hw : w ≤ 2) :
    ∃ paint : Finset V → Finset V, ∀ S : Finset V,
      (((S.powersetCard 2).image paint).card =
        S.card.choose 2 - w * (B.filter (· ⊆ S)).card) ∧
      w * (B.filter (· ⊆ S)).card ≤ S.card.choose 2 := by
  classical
  let standardEdge : Fin 2 × Bool → Finset (Fin 4)
    | (0, false) => {0,1}
    | (0, true) => {2,3}
    | (1, false) => {0,2}
    | (1, true) => {1,3}

  have standard_injective : Function.Injective standardEdge := by
      intro x y h
      revert h
      revert y x
      decide

  have standard_size (p : Fin 2 × Bool) : (standardEdge p).card = 2 := by
      revert p
      decide

  have standard_cover (j : Fin 2) :
        standardEdge (j,false) ∪ standardEdge (j,true) = univ := by
      revert j
      decide

  let vertices (X : ↥B) : Fin 4 ↪ V :=
    (Fintype.equivFinOfCardEq (α := ↥(X.val : Finset V)) (by simpa using hf X.val X.property)).symm.toEmbedding.trans
      ⟨Subtype.val, Subtype.val_injective⟩

  have vertices_mem (X : ↥B) (i : Fin 4) : vertices X i ∈ X.val := by
      exact ((Fintype.equivFinOfCardEq (α := ↥(X.val : Finset V))
        (by simpa using hf X.val X.property)).symm i).property

  have vertices_surj (X : ↥B) {v : V} (hv : v ∈ X.val) : ∃ i, vertices X i = v := by
      let e := Fintype.equivFinOfCardEq (α := ↥(X.val : Finset V)) (by simpa using hf X.val X.property)
      refine ⟨e ⟨v,hv⟩, ?_⟩
      change (e.symm (e ⟨v,hv⟩)).val = v
      rw [e.symm_apply_apply]

  let pairEdge (X : ↥B) (p : Fin 2 × Bool) : Finset V :=
    (standardEdge p).map (vertices X)

  have pair_subset (X : ↥B) (p : Fin 2 × Bool) : pairEdge X p ⊆ X.val := by
      intro v hv
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hv
      exact vertices_mem X i

  have pair_size (X : ↥B) (p : Fin 2 × Bool) : (pairEdge X p).card = 2 := by
      change ((standardEdge p).map (vertices X)).card = 2
      rw [card_map, standard_size]

  have pair_cover (X : ↥B) (j : Fin 2) :
        pairEdge X (j,false) ∪ pairEdge X (j,true) = X.val := by
      refine Subset.antisymm (union_subset (pair_subset X _) (pair_subset X _)) ?_
      intro v hv
      obtain ⟨i, rfl⟩ := vertices_surj X hv
      have hi : i ∈ standardEdge (j,false) ∪ standardEdge (j,true) := by rw [standard_cover]; exact mem_univ _
      exact mem_union.mpr ((mem_union.mp hi).imp (fun h => mem_map.mpr ⟨i,h,rfl⟩) (fun h => mem_map.mpr ⟨i,h,rfl⟩))

  have pair_unique {X Y : ↥B} {p q : Fin 2 × Bool} (eq : pairEdge X p = pairEdge Y q) : X = Y ∧ p = q := by
      have hXY : X.val = Y.val := by
        by_contra ne
        have hs : pairEdge X p ⊆ X.val ∩ Y.val := subset_inter
          (pair_subset X p) (eq ▸ pair_subset Y q)
        have hc := (card_le_card hs).trans (hp X.val X.property Y.val Y.property ne)
        rw [pair_size] at hc
        omega
      have hXY' : X = Y := Subtype.ext hXY
      subst Y
      exact ⟨rfl, standard_injective (Finset.map_injective (vertices X) eq)⟩

  let pairedSide (other : Bool) : (↥B × Fin w) ↪ Finset V :=
    ⟨fun i => pairEdge i.1 (Fin.castLE hw i.2, other), by
      intro i j eq
      obtain ⟨h1,h2⟩ := pair_unique eq
      exact Prod.ext h1 (Fin.ext (congrArg (fun p : Fin 2 × Bool => p.1.val) h2))⟩

  have pairedSide_separate (i j : ↥B × Fin w) :
        pairedSide false i ≠ pairedSide true j := by
      intro eq
      obtain ⟨_, h⟩ := pair_unique eq
      cases congrArg Prod.snd h

  let doubleHits (S : Finset V) : Finset (↥B × Fin w) :=
    univ.filter (fun i => pairedSide false i ∈ S.powersetCard 2 ∧
      pairedSide true i ∈ S.powersetCard 2)

  have hits_iff (S : Finset V) (i : ↥B × Fin w) :
        i ∈ doubleHits S ↔ i.1.val ⊆ S := by
      dsimp only [doubleHits]
      rw [mem_filter]
      simp only [mem_univ, true_and, mem_powersetCard]
      change (pairEdge i.1 (Fin.castLE hw i.2,false) ⊆ S ∧
          (pairEdge i.1 (Fin.castLE hw i.2,false)).card = 2) ∧
        (pairEdge i.1 (Fin.castLE hw i.2,true) ⊆ S ∧
          (pairEdge i.1 (Fin.castLE hw i.2,true)).card = 2) ↔ _
      simp only [pair_size, and_true]
      rw [← union_subset_iff, pair_cover]

  have hits_count (S : Finset V) :
        (doubleHits S).card =
          (B.filter (· ⊆ S)).card*w := by
      let e : ↥(doubleHits S) ≃
          ↥(B.filter (· ⊆ S)) × Fin w :=
        { toFun := fun i => (⟨i.val.1.val, mem_filter.mpr ⟨i.val.1.property, (hits_iff S i.val).mp i.property⟩⟩, i.val.2)
          invFun := fun j => ⟨(⟨j.1.val,(mem_filter.mp j.1.property).1⟩,j.2),
            (hits_iff S _).mpr (mem_filter.mp j.1.property).2⟩
          left_inv := by intro i; rfl
          right_inv := by intro i; rfl }
      have counts := Fintype.card_congr e
      rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, Fintype.card_fin] at counts
      exact counts

  obtain ⟨paint, hpaint⟩ := exists_repaint (pairedSide false) (pairedSide true) pairedSide_separate
  refine ⟨paint, fun S => ⟨?_, ?_⟩⟩
  · rw [hpaint (S.powersetCard 2)]
    change (S.powersetCard 2).card - (doubleHits S).card = _
    rw [hits_count, card_powersetCard, Nat.mul_comm w]
  · have hsub : (doubleHits S).image (pairedSide true) ⊆ S.powersetCard 2 := by
      intro edge he
      obtain ⟨i, hi, rfl⟩ := mem_image.mp he
      exact (mem_filter.mp hi).2.2
    have hcard := card_le_card hsub
    rw [card_image_of_injective _ (pairedSide true).injective, hits_count,
      card_powersetCard, Nat.mul_comm ((B.filter (· ⊆ S)).card)] at hcard
    exact hcard

end EricksonTail
namespace EricksonTail

open Finset
open scoped Sym2
open OMA.S_opg_exact_colorings_of_graphs
open OMA.R_opg_exact_colorings_of_graphs_R2

private lemma pal_mem {V C : Type*} [DecidableEq V] [DecidableEq C] (edge : V → V → C)
    (d k : C) (U : Finset V) :
    k ∈ insert d (((U ×ˢ U).filter fun p => p.1 ≠ p.2).image fun p => edge p.1 p.2) ↔
      k=d ∨ ∃ u∈U, ∃ v∈U, u≠v ∧ edge u v=k := by
  simp only [mem_insert,mem_image,mem_filter,mem_product,Prod.exists]
  aesop

private lemma avoid_by_palette {N h c m : ℕ} (hN : 0 < N) (hh : h = 1 ∨ h = 2) (hm : 1 < m)
    (label : Finset (Fin N) → Finset (Fin N))
    (hc : h + (((univ : Finset (Fin N)).powersetCard 2).image label).card = c)
    (avoid : ∀ S : Finset (Fin N), S.Nonempty → h + ((S.powersetCard 2).image label).card ≠ m) : ¬ P c m := by
  classical
  let pal (S : Finset (Fin N)) := (S.powersetCard 2).image label
  let C := Fin h ⊕ ↥(pal univ)
  have F : Fintype.card C = c := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
    exact hc
  let renumber := Fintype.equivFinOfCardEq F
  let bg : Fin h := ⟨0, by omega⟩
  let mark : Fin h := ⟨h-1, by omega⟩
  have bg_mark (i : Fin h) : i = bg ∨ i = mark := by
    rcases hh with e | e
    · left; apply Fin.ext; change i.val = 0; omega
    · by_cases zi : i.val = 0
      · exact Or.inl (Fin.ext zi)
      · right; apply Fin.ext; change i.val = h-1; omega
  let shade (u v : Fin N) : C := if he : u = v then Sum.inl bg else
    Sum.inr ⟨label {u,v}, mem_image.mpr ⟨{u,v},Finset.mem_powersetCard.mpr ⟨subset_univ _,card_pair he⟩,rfl⟩⟩
  have shade_sym (u v : Fin N) : shade u v = shade v u := by
    by_cases eq : u = v
    · subst v; rfl
    · simp only [shade, dif_neg eq, dif_neg (Ne.symm eq)]
      exact congrArg Sum.inr (Subtype.ext (congrArg label (pair_comm u v)))
  let edge : Option (Fin N) → Option (Fin N) → C
    | none, none => Sum.inl bg
    | none, some _ => Sum.inl mark
    | some _, none => Sum.inl mark
    | some u, some v => shade u v
  let code := Sym2.lift ⟨fun u v => renumber (edge u v), fun u v => by
    apply congrArg renumber
    cases u <;> cases v <;> first | rfl | exact shade_sym _ _⟩
  let actual (U : Finset (Option (Fin N))) : Finset C :=
    insert (edge none none) (((U ×ˢ U).filter fun p => p.1 ≠ p.2).image fun p => edge p.1 p.2)
  have member (U : Finset (Option (Fin N))) (z : C) :
      z ∈ actual U ↔ z = Sum.inl bg ∨ ∃ u ∈ U, ∃ v ∈ U, u ≠ v ∧ edge u v = z := by
    exact pal_mem edge _ _ _
  have range_eq (U : Finset (Option (Fin N))) (hU : none ∈ U) (hs : U.eraseNone.Nonempty) :
      actual U = univ.disjSum ((pal U.eraseNone).subtype (· ∈ pal univ)) := by
    ext x
    rw [member]
    cases x with
    | inl i =>
      constructor
      · intro _; exact inl_mem_disjSum.mpr (mem_univ _)
      · intro _
        rcases bg_mark i with rfl | rfl
        · exact Or.inl rfl
        · obtain ⟨v,hv⟩ := hs
          exact Or.inr ⟨none,hU,some v,mem_eraseNone.mp hv,by simp,rfl⟩
    | inr shadeKey =>
      rw [inr_mem_disjSum, mem_subtype]
      constructor
      · rintro (nonsense | ⟨u,hu,v,hv,ne,eq⟩)
        · cases nonsense
        · cases u with
          | none => cases v <;> cases eq
          | some u =>
            cases v with
            | none => cases eq
            | some v =>
              have uv : u ≠ v := fun h => ne (congrArg Option.some h)
              change shade u v = Sum.inr shadeKey at eq
              simp only [shade, dif_neg uv] at eq
              refine mem_image.mpr ⟨{u,v}, Finset.mem_powersetCard.mpr ⟨?_,card_pair uv⟩, congrArg Subtype.val (Sum.inr.inj eq)⟩
              intro x hx
              rcases mem_insert.mp hx with rfl | hx
              · exact mem_eraseNone.mpr hu
              · rw [mem_singleton] at hx
                subst x
                exact mem_eraseNone.mpr hv
      · intro hx
        obtain ⟨A,hA,ha⟩ := mem_image.mp hx
        obtain ⟨sub,two⟩ := Finset.mem_powersetCard.mp hA
        obtain ⟨u,v,ne,rfl⟩ := card_eq_two.mp two
        right
        refine ⟨some u,mem_eraseNone.mp (sub (by simp)),some v,mem_eraseNone.mp (sub (by simp)),by simpa,?_⟩
        change shade u v = Sum.inr shadeKey
        simp only [shade, dif_neg ne]
        exact congrArg Sum.inr (Subtype.ext ha)
  have covers (U : Finset (Option (Fin N))) :
      (insert (code s(none,none))
        (((U ×ˢ U).filter fun p => p.1 ≠ p.2).image fun p => code s(p.1,p.2))) =
        (actual U).image renumber := by
    dsimp only [actual]
    rw [image_insert, image_image]
    rfl
  apply explicitPattern_avoids code
  · have ueq : (univ : Finset (Option (Fin N))).eraseNone = univ := by
      ext i
      simp [mem_eraseNone]
    have ine : (univ : Finset (Fin N)).Nonempty := ⟨⟨0,hN⟩,mem_univ _⟩
    rw [covers, range_eq univ (mem_univ _) (ueq ▸ ine), ueq]
    have subuniv : (pal univ).subtype (· ∈ pal univ) = univ := by
      ext i
      simp
    rw [subuniv]
    have sumuniv : (univ : Finset (Fin h)).disjSum (univ : Finset ↥(pal univ)) = univ := by
      ext z
      cases z <;> simp
    rw [sumuniv, image_univ_equiv]
  · intro U hU
    rw [covers, card_image_of_injective _ renumber.injective]
    by_cases hs : U.eraseNone.Nonempty
    · have psubset : pal U.eraseNone ⊆ pal univ := by
        apply image_subset_image
        intro A hA
        exact Finset.mem_powersetCard.mpr ⟨subset_univ _,(Finset.mem_powersetCard.mp hA).2⟩
      rw [range_eq U hU hs, card_disjSum, card_univ, Fintype.card_fin, card_subtype,
        filter_true_of_mem (fun x hx => psubset hx)]
      exact avoid U.eraseNone hs
    · have hsing : U = {none} := by
        ext x
        cases x with
        | none => simp [hU]
        | some x =>
          have hx : (some x : Option (Fin N)) ∉ U := fun hx => hs ⟨x,mem_eraseNone.mpr hx⟩
          simp [hx]
      have hactual : actual {none} = {Sum.inl bg} := by
        ext x
        rw [member]
        simp
      rw [hsing, hactual, card_singleton]
      omega


theorem avoid {N k m c h w b : ℕ} (hk : 4 ≤ k) (hkN : k + 1 ≤ N)
    (hh : h = 1 ∨ h = 2) (ht : m ≤ h + k.choose 2) (hl : h + (k-1).choose 2 < m)
    (hc : c + w*b = h + N.choose 2)
    (hw : (w = 2 ∧ Odd (h + k.choose 2 - m)) ∨
      (w = 1 ∧ k - 2 = h + k.choose 2 - m ∧ 5 ≤ k))
    (B : Finset (Finset (Fin N))) (hb : B.card = b) (hf : ∀ X ∈ B, X.card = 4)
    (hp : ∀ X ∈ B, ∀ Y ∈ B, X ≠ Y → (X ∩ Y).card ≤ 1)
    (hd : ∀ S : Finset (Fin N), S.card = k + 1 → 2 * (B.filter (· ⊆ S)).card ≤ k) : ¬ P c m := by
  classical
  let q := h + k.choose 2 - m
  have qpos : 0 < q := by
    rcases hw with ⟨_, u, hu⟩ | ⟨_, eq, hk5⟩ <;> dsimp [q] <;> omega
  have wle : w ≤ 2 := by rcases hw with ⟨hw,_⟩ | ⟨hw,_⟩ <;> omega
  have h1 : 1 ≤ h := by omega
  have hm : 1 < m := by omega
  obtain ⟨L, counted⟩ := exists_internal_palette B hf hp wle
  let pal (S : Finset (Fin N)) := (S.powersetCard 2).image L
  have palette_mono : Monotone pal := fun _ _ sub => image_subset_image (Finset.powersetCard_mono sub)
  refine avoid_by_palette (by omega) hh hm L ?_ ?_
  · rw [(counted univ).1]
    have many := (counted univ).2
    have all : B.filter (· ⊆ (univ : Finset (Fin N))) = B := by simp
    simp only [all, card_univ, Fintype.card_fin, hb] at many ⊢
    omega
  · intro S _ equal
    change h + (pal S).card = m at equal
    rcases lt_trichotomy S.card k with lt | same | gt
    · have bound := Nat.choose_le_choose 2 (show S.card ≤ k-1 by omega)
      dsimp only [pal] at equal
      rw [(counted S).1] at equal
      omega
    · have defeq : w * (B.filter (· ⊆ S)).card = q := by
        have limit := (counted S).2
        rw [same] at limit
        dsimp only [pal] at equal
        rw [(counted S).1, same] at equal
        dsimp [q]
        omega
      rcases hw with ⟨two, z, hz⟩ | ⟨one, eq, hk5⟩
      · simp only [two, q] at defeq
        omega
      · obtain ⟨T,hST,hT⟩ := exists_superset_card_eq (s := S) (n := k+1) (by omega) (by simpa using hkN)
        have small := hd T hT
        have sub : B.filter (· ⊆ S) ⊆ B.filter (· ⊆ T) := by
          intro R hR
          exact mem_filter.mpr ⟨(mem_filter.mp hR).1, (mem_filter.mp hR).2.trans hST⟩
        have enough := card_le_card sub
        simp only [one, one_mul, q] at defeq
        omega
    · obtain ⟨T,hTS,hT⟩ := exists_subset_card_eq (s := S) (n := k+1) (by omega)
      have grows := card_le_card (palette_mono hTS)
      have small := hd T hT
      have diff := Nat.choose_succ_succ k 1
      simp only [Nat.choose_one_right] at diff
      change (k+1).choose 2 = k + k.choose 2 at diff
      dsimp only [pal] at grows equal
      rw [(counted T).1, hT, diff] at grows
      have le : w * (B.filter (· ⊆ T)).card ≤ k := (Nat.mul_le_mul_right _ wle).trans small
      dsimp [q] at qpos
      omega

end EricksonTail

namespace EricksonTail
open OMA.S_opg_exact_colorings_of_graphs

/-- An effective large-ratio case of Erickson's conjecture. -/
theorem linear_tail {c m : ℕ} (hm : 8 ≤ m) (hc : 30000*m ≤ c) : ¬ P c m := by
  obtain ⟨k,h,w,hk,hh,ht,hl,hw⟩ := target_choice hm
  obtain ⟨n,lo,hi⟩ := ceiling_choice (y := c) (h := h) (by omega)
  have hlarge := choose_size_linear hk hh hl hc hi
  have two : w = 1 ∨ w = 2 := by rcases hw with h₁|h₂ <;> omega
  obtain ⟨N,b,hn,hb,he⟩ := paint_choice (by omega : 5 ≤ n) lo hi two
  obtain ⟨B,heB,hf,hp,hd⟩ := sparse_family hk (hlarge.trans hn) hb
  exact avoid (by omega : 4 ≤ k) (by omega : k+1 ≤ N) hh ht hl he hw B heB hf hp hd

end EricksonTail

namespace OMA.R_opg_exact_colorings_of_graphs_R2_H2_R1_H3_R2

open OMA.S_opg_exact_colorings_of_graphs EricksonTail

/-- The next strip, up to three times the prescribed palette. -/
def H1 : Prop :=
  ∀ c m : Nat, 8 ≤ m → 5*m < 2*c → c ≤ 3*m →
    ¬ (∃ k : Nat, (m = k+1 ∨ m = k+2) ∧ ¬ ∃ n a b : Nat, 4*a+6*b ≤ n ∧ k+3*a+8*b = n*(n-1)/2) →
    ¬ P c m

/-- The remaining intermediate ratios. -/
def H2 : Prop :=
  ∀ c m : Nat, 8 ≤ m → 3*m < c → c < 30000*m →
    ¬ (∃ k : Nat, (m = k+1 ∨ m = k+2) ∧ ¬ ∃ n a b : Nat, 4*a+6*b ≤ n ∧ k+3*a+8*b = n*(n-1)/2) →
    ¬ P c m

theorem main : H1 → H2 → OMA.R_opg_exact_colorings_of_graphs_R2_H2_R1.H3 := by
  intro near middle c m _ hm hi hmiss
  have lower : 8 ≤ m := by
    by_contra! lt
    apply hmiss
    rcases (show m=3 ∨ m=4 ∨ m=5 ∨ m=6 ∨ m=7 by omega) with rfl|rfl|rfl|rfl|rfl
    · exact ⟨2,by omega,missing_small 2 (by decide)⟩
    · exact ⟨2,by omega,missing_small 2 (by decide)⟩
    · exact ⟨4,by omega,missing_small 4 (by decide)⟩
    · exact ⟨4,by omega,missing_small 4 (by decide)⟩
    · exact ⟨5,by omega,missing_small 5 (by decide)⟩
  by_cases far : 30000*m ≤ c
  · exact linear_tail lower far
  by_cases close : c ≤ 3*m
  · exact near c m lower hi close hmiss
  exact middle c m lower (by omega) (by omega) hmiss

end OMA.R_opg_exact_colorings_of_graphs_R2_H2_R1_H3_R2
