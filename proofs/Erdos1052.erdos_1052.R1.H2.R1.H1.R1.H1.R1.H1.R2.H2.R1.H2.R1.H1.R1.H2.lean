import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1

-- Adapted from main, proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R2.H2.R1.H2.R1.H2.lean.
-- SPDX-License-Identifier: Apache-2.0

namespace OMA.SupportGap2
open Finset
open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R1
  (label_facts ledger_tail mersenne_tail)

def cost (p r : ℕ) := (p + 1).factorization r
def free (X : Finset ℕ) := X.filter fun r => ∀ p ∈ X, ¬ r ∣ p + 1
def leaves (T : Finset ℕ) := T.filter fun p => ∀ r ∈ T, ¬ r ∣ p + 1
def pure (p : ℕ) : Prop := ∃ i : ℕ, p + 1 = 2 ^ i
def abundance (X : Finset ℕ) : ℚ := ∏ p ∈ X, ((p : ℚ) + 1) / p
def ternary (X : Finset ℕ) := ∑ p ∈ X, cost p 3
def tailCap (m c : ℕ) : ℚ := (((m : ℚ) + 1) / (m - 1)) ^ c * (((m : ℚ) + 1) / (m - 3))
def D : ℕ := 2 ^ 80

def strictGap (s t : ℕ) (T : Finset ℕ) : Prop :=
  ((D + 1 : ℕ) : ℚ) * s * abundance T < (D : ℚ) * t

private theorem resource_bound {P X : Finset ℕ} (hX : X ⊆ P)
    (budget : (∑ p ∈ P, cost p 3) ≤ 4)
    (labels : ∀ r, 3 < r → (∑ p ∈ P, cost p r) ≤ if r ∈ P then 1 else 0) :
    ((leaves (P \ X)).filter fun p => ¬ pure p).card + (∑ p ∈ X, cost p 3)
      ≤ (free X).card + 4 := by
  classical
  let T := P \ X
  let L := (leaves T).filter fun p => ¬ pure p
  let Dset := L.filter fun p => 3 ∣ p + 1
  let O := L.filter fun p => ¬ 3 ∣ p + 1
  have hTL {p : ℕ} (hp : p ∈ L) : p ∈ T := (mem_filter.mp (mem_filter.mp hp).1).1
  have hOP {p : ℕ} (hp : p ∈ O) : p ∈ P := (mem_sdiff.mp (hTL (mem_filter.mp hp).1)).1
  have unused (p : ℕ) (hp : p ∈ O) : ∃ r ∈ free X, r.Prime ∧ 3 < r ∧ r ∣ p + 1 := by
    obtain ⟨hL, h3⟩ := mem_filter.mp hp
    obtain ⟨hleaf, hn⟩ := mem_filter.mp hL
    obtain ⟨hT, nt⟩ := mem_filter.mp hleaf
    rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p + 1) with yes | ⟨r, rp, rd, ro⟩
    · exact (hn yes).elim
    have r2 : r ≠ 2 := by rintro rfl; exact absurd ro (by decide)
    have r3 : r ≠ 3 := by rintro rfl; exact h3 rd
    have large : 3 < r := by have := rp.two_le; omega
    obtain ⟨inside, uniq⟩ := label_facts labels rp large
    have rP := inside p (hOP hp) rd
    have rX : r ∈ X := by
      by_contra hn
      exact nt r (mem_sdiff.mpr ⟨rP, hn⟩) rd
    refine ⟨r, mem_filter.mpr ⟨rX, ?_⟩, rp, large, rd⟩
    intro q hq qd
    exact (mem_sdiff.mp hT).2 (uniq q (hX hq) p (hOP hp) qd rd ▸ hq)
  let f (p : ℕ) := if hp : p ∈ O then (unused p hp).choose else 0
  have spec (p : ℕ) (hp : p ∈ O) : f p ∈ free X ∧ (f p).Prime ∧ 3 < f p ∧ f p ∣ p + 1 := by
    simpa only [f, dif_pos hp] using (unused p hp).choose_spec
  have hO : O.card ≤ (free X).card := by
    apply Finset.card_le_card_of_injOn f (fun p hp => (spec p hp).1)
    intro p hp q hq eq
    obtain ⟨_, pr, gt, dv⟩ := spec p hp
    exact (label_facts labels pr gt).2 p (hOP hp) q (hOP hq) dv (eq ▸ (spec q hq).2.2.2)
  have hD : Dset.card ≤ ∑ p ∈ Dset, cost p 3 := by
    calc
      Dset.card = ∑ _p ∈ Dset, 1 := by simp
      _ ≤ _ := sum_le_sum fun p hp =>
        Nat.prime_three.factorization_pos_of_dvd (by omega) (mem_filter.mp hp).2
  have dis : Disjoint Dset X :=
    disjoint_left.mpr fun p hp => (mem_sdiff.mp (hTL (mem_filter.mp hp).1)).2
  have sub : Dset ∪ X ⊆ P :=
    union_subset (fun _ hp => (mem_sdiff.mp (hTL (mem_filter.mp hp).1)).1) hX
  have hs := (sum_le_sum_of_subset_of_nonneg (f := fun p => cost p 3) sub
    (fun _ _ _ => Nat.zero_le _)).trans budget
  rw [sum_union dis] at hs
  have hc : Dset.card + O.card = L.card := card_filter_add_card_filter_not ..
  change L.card + _ ≤ _
  omega

private theorem coarse_tail {P X : Finset ℕ} (hX : X ⊆ P) (hp : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (budget : ternary P ≤ 4)
    (labels : ∀ r, 3 < r → (∑ p ∈ P, cost p r) ≤ if r ∈ P then 1 else 0)
    {m : ℕ} (hm : 5 ≤ m) (hlo : ∀ p ∈ P \ X, m ≤ p) :
    abundance (P \ X) ≤ tailCap m ((free X).card + (4 - ternary X)) := by
  classical
  let T := P \ X
  let L := leaves T
  let M := L.filter pure
  let Dset := L.filter fun p => ¬ pure p
  let C := fun p : ℕ => ((p : ℚ) + 1) / (p - 1)
  have hLT : L ⊆ T := filter_subset _ _
  have hTL : T ⊆ P := sdiff_subset
  have hpath : abundance T ≤ ∏ p ∈ L, C p := ledger_tail hTL hp labels
  have hM := mersenne_tail M m hm (fun p hp => hlo p (hLT (mem_filter.mp hp).1))
    (fun _ hp => (mem_filter.mp hp).2)
  have m5 : (5 : ℚ) ≤ m := by exact_mod_cast hm
  have hle {p : ℕ} (hp : p ∈ L) : C p ≤ C m := by
    have hmp : (m : ℚ) ≤ p := by exact_mod_cast hlo p (hLT hp)
    dsimp [C]
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith
  have cp {p : ℕ} (hp : p ∈ L) : 0 ≤ C p := by
    have hmp : (m : ℚ) ≤ p := by exact_mod_cast hlo p (hLT hp)
    exact div_nonneg (by linarith) (by linarith)
  have one : 1 ≤ C m := by dsimp [C]; apply (le_div_iff₀ (by linarith)).mpr; linarith
  have count := resource_bound hX budget labels
  change Dset.card + ternary X ≤ (free X).card + 4 at count
  have bx := (sum_le_sum_of_subset_of_nonneg (f := fun p => cost p 3) hX
    (fun _ _ _ => Nat.zero_le _)).trans budget
  change ternary X ≤ 4 at bx
  have hD : (∏ p ∈ Dset, C p) ≤ (C m) ^ ((free X).card + (4 - ternary X)) := calc
    _ ≤ ∏ _p ∈ Dset, C m := prod_le_prod (fun p hp => cp (mem_filter.mp hp).1)
      (fun p hp => hle (mem_filter.mp hp).1)
    _ = (C m) ^ Dset.card := by simp
    _ ≤ _ := pow_le_pow_right₀ one (by omega)
  have split : (∏ p ∈ M, C p) * (∏ p ∈ Dset, C p) = ∏ p ∈ L, C p :=
    prod_filter_mul_prod_filter_not _ _ _
  rw [← split] at hpath
  calc
    _ ≤ _ := hpath
    _ = (∏ p ∈ Dset, C p) * (∏ p ∈ M, C p) := mul_comm _ _
    _ ≤ _ := mul_le_mul hD hM (prod_nonneg fun p hp => cp (mem_filter.mp hp).1)
      (pow_nonneg (by linarith : 0 ≤ C m) _)

theorem abundance_split {p : ℕ} {T : Finset ℕ} (hp : p ∈ T) :
    abundance T = (((p : ℚ) + 1) / p) * abundance (T.erase p) :=
  (Finset.mul_prod_erase _ _ hp).symm

private theorem abundance_ge_one {T : Finset ℕ} (hp : ∀ p ∈ T, 0 < p) : 1 ≤ abundance T := by
  apply Finset.one_le_prod
  intro p h
  have h' : (0 : ℚ) < p := by exact_mod_cast hp p h
  exact (le_div_iff₀ h').mpr (by linarith)

private theorem quotient_lower {T : Finset ℕ} {p s t : ℕ} (hp : p ∈ T)
    (pos : ∀ q ∈ T, 0 < q) (hs : 0 < s) (sub : (s : ℚ) * abundance T < t) :
    s / (t - s) + 1 ≤ p := by
  have ap := abundance_ge_one pos
  have sp : (s : ℚ) ≤ s * abundance T := by
    simpa using mul_le_mul_of_nonneg_left ap (show (0 : ℚ) ≤ s by positivity)
  have st : s < t := by exact_mod_cast sp.trans_lt sub
  have ppos : (0 : ℚ) < p := by exact_mod_cast pos p hp
  have tail := abundance_ge_one (T := T.erase p) (fun q hq => pos q (mem_of_mem_erase hq))
  rw [abundance_split hp] at sub
  have fac : (0 : ℚ) ≤ ((p : ℚ) + 1) / p := by positivity
  have lb := mul_le_mul_of_nonneg_left
    (show ((p : ℚ) + 1) / p ≤ ((p : ℚ) + 1) / p * abundance (T.erase p) by
      simpa using mul_le_mul_of_nonneg_left tail fac) (show (0 : ℚ) ≤ s by positivity)
  have sineq := lb.trans_lt sub
  rw [← mul_div_assoc, div_lt_iff₀ ppos] at sineq
  have num : (s : ℚ) < (t - s : ℕ) * (p : ℚ) := by rw [Nat.cast_sub st.le]; nlinarith
  have hn : s < p * (t - s) := by rw [mul_comm]; exact_mod_cast num
  exact (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt st)).mpr hn

private theorem coarse_cut {P X : Finset ℕ} (hX : X ⊆ P) (hpr : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (budget : ternary P ≤ 4)
    (labels : ∀ r, 3 < r → (∑ p ∈ P, cost p r) ≤ if r ∈ P then 1 else 0)
    {s t m c : ℕ} (cm : c = (free X).card + (4 - ternary X)) (hm : 5 ≤ m)
    (hlo : ∀ q ∈ P \ X, m ≤ q)
    (cap : (D + 1) * s * (m + 1) ^ (c + 1) < D * t * (m - 1) ^ c * (m - 3)) :
    strictGap s t (P \ X) := by
  have m5 : (5 : ℚ) ≤ m := by exact_mod_cast hm
  have cv : (((D : ℚ) + 1) * s * ((m : ℚ) + 1) ^ (c + 1)) <
      (D : ℚ) * t * ((m : ℚ) - 1) ^ c * ((m : ℚ) - 3) := by
    have m1 : 1 ≤ m := by omega
    have m3 : 3 ≤ m := by omega
    exact_mod_cast cap
  have den1 : (0 : ℚ) < ((m : ℚ) - 1) ^ c := pow_pos (by linarith) _
  have den2 : (0 : ℚ) < ((m : ℚ) - 3) := by linarith
  have cmp : ((D : ℚ) + 1) * s * tailCap m c < (D : ℚ) * t := by
    rw [tailCap, div_pow, div_mul_div_comm, ← mul_div_assoc, div_lt_iff₀ (mul_pos den1 den2)]
    rw [pow_succ] at cv
    linarith only [show (((D : ℚ) + 1) * s) * (((m : ℚ) + 1) ^ c * ((m : ℚ) + 1)) <
      (D : ℚ) * t * (((m : ℚ) - 1) ^ c * ((m : ℚ) - 3)) by linarith only [cv]]
  have ub := coarse_tail hX hpr budget labels hm hlo
  rw [← cm] at ub
  unfold strictGap
  push_cast
  exact (mul_le_mul_of_nonneg_left ub (by positivity)).trans_lt cmp

private theorem complete_step {P X : Finset ℕ} (hX : X ⊆ P) (hpr : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (budget : ternary P ≤ 4)
    (labels : ∀ r, 3 < r → (∑ p ∈ P, cost p r) ≤ if r ∈ P then 1 else 0)
    {s t B minP c : ℕ} (hs : 0 < s) (cm : c = (free X).card + (4 - ternary X))
    (small : (D + 1) * s < D * t) (B5 : 5 ≤ B)
    (cap : (D + 1) * s * (B + 1) ^ (c + 1) < D * t * (B - 1) ^ c * (B - 3))
    (lb : ∀ p ∈ P \ X, minP ≤ p)
    (child : ∀ p ∈ P \ X, (∀ q ∈ P \ X, p ≤ q) → max minP (s / (t - s) + 1) ≤ p → p < B →
      ((s * (p + 1) : ℕ) : ℚ) * abundance (P \ insert p X) < (t * p : ℕ) →
      strictGap (s * (p + 1)) (t * p) (P \ insert p X))
    (sub : (s : ℚ) * abundance (P \ X) < t) : strictGap s t (P \ X) := by
  classical
  let T := P \ X
  have hTP : T ⊆ P := sdiff_subset
  rcases T.eq_empty_or_nonempty with empty | ne
  · change strictGap s t T
    simpa [strictGap, empty, abundance] using
      (show (((D + 1) * s : ℕ) : ℚ) < ((D * t : ℕ) : ℚ) by exact_mod_cast small)
  let p := T.min' ne
  have pm : p ∈ T := min'_mem _ _
  have least : ∀ q ∈ T, p ≤ q := fun q hq => min'_le _ _ hq
  by_cases b : B ≤ p
  · exact coarse_cut hX hpr budget labels cm B5 (fun q hq => b.trans (least q hq)) cap
  have npos (q) (hq : q ∈ T) : 0 < q := by have := (hpr q (hTP hq)).2; omega
  have pl := quotient_lower pm npos hs sub
  have pe : P \ insert p X = T.erase p := by ext z; simp [T, and_assoc, and_comm]
  have posp : (0 : ℚ) < p := by exact_mod_cast npos p pm
  have wt : (s : ℚ) * abundance T * (p : ℚ) =
      ((s * (p + 1) : ℕ) : ℚ) * abundance (P \ insert p X) := by
    rw [pe, abundance_split pm]
    push_cast
    field_simp
  have ch := child p pm least (max_le (lb p pm) pl) (lt_of_not_ge b) (by
    rw [← wt, Nat.cast_mul]
    exact mul_lt_mul_of_pos_right sub posp)
  unfold strictGap at ch ⊢
  change (((D + 1 : ℕ) : ℚ) * s * abundance T) < _
  apply (mul_lt_mul_iff_left₀ posp).mp
  rw [Nat.cast_mul t p] at ch
  linarith only [show (((D + 1 : ℕ) : ℚ)) * ((s : ℚ) * abundance T * (p : ℚ)) <
    (D : ℚ) * ((t : ℚ) * (p : ℚ)) by
    rw [wt]; simpa only [mul_assoc] using ch]

private theorem update_labels {labels : List ℕ} {p : ℕ} {X : Finset ℕ}
    (ld : labels.Nodup) (leq : labels.toFinset = free X) (pX : p ∉ X)
    (newFree : free (insert p X) = insert p ((free X).filter (fun r => ¬ r ∣ p + 1))) :
    let ls := p :: labels.filter (fun r => (p + 1) % r != 0)
    ls.Nodup ∧ ls.toFinset = free (insert p X) := by
  intro ls
  have pn : p ∉ labels := by
    intro hp
    have h : p ∈ labels.toFinset := List.mem_toFinset.mpr hp
    exact pX (mem_filter.mp (leq ▸ h)).1
  constructor
  · apply List.nodup_cons.mpr
    exact ⟨fun hm => pn (List.mem_filter.mp hm).1, ld.filter _⟩
  · rw [newFree, ← leq]
    ext r
    simp [ls, Nat.dvd_iff_mod_eq_zero]

private theorem budget_update {X : Finset ℕ} {p j : ℕ} (pX : p ∉ X) (hj : j = cost p 3) :
    4 - ternary X - j = 4 - ternary (insert p X) := by
  simp only [ternary, sum_insert pX, hj]
  omega

private theorem nextfactor {P X : Finset ℕ} {p : ℕ} (hx : X ⊆ P)
    (hpr : ∀ q ∈ P, q.Prime ∧ 3 < q) (budget : (∑ q ∈ P, cost q 3) ≤ 4)
    (labels : ∀ r, 3 < r → (∑ q ∈ P, cost q r) ≤ if r ∈ P then 1 else 0)
    (hp : p ∈ P \ X) (hmin : ∀ q ∈ P \ X, p ≤ q) :
    ∃ U ⊆ free X, ∃ i j : ℕ, U = (free X).filter (fun r => r ∣ p + 1) ∧ j = cost p 3 ∧
      0 < i ∧ j + (∑ q ∈ X, cost q 3) ≤ 4 ∧
      p + 1 = 2 ^ i * 3 ^ j * (∏ r ∈ U, r) := by
  classical
  let U := (p + 1).primeFactors.filter fun r => 3 < r
  obtain ⟨hpP, hpX⟩ := mem_sdiff.mp hp
  obtain ⟨pp, _⟩ := hpr p hpP
  have oddp := pp.odd_of_ne_two (by have := (hpr p hpP).2; omega)
  have two : 2 ∣ p + 1 := by obtain ⟨u, hu⟩ := oddp; omega
  have inside {r : ℕ} (hu : r ∈ U) : r ∈ free X ∧ cost p r = 1 := by
    obtain ⟨hr, r3⟩ := mem_filter.mp hu
    have prime := Nat.prime_of_mem_primeFactors hr
    have dv := Nat.dvd_of_mem_primeFactors hr
    obtain ⟨forced, uniq⟩ := label_facts labels prime r3
    have rP := forced p hpP dv
    have dv₂ := (prime.odd_of_ne_two (by omega)).coprime_two_left.mul_dvd_of_dvd_of_dvd two dv
    have le := Nat.le_of_dvd (by omega : 0 < p + 1) dv₂
    have rX : r ∈ X := by
      by_contra hn
      have := hmin r (mem_sdiff.mpr ⟨rP, hn⟩)
      omega
    have u := labels r r3
    rw [if_pos rP] at u
    have l := single_le_sum (f := fun q => cost q r) (fun _ _ => Nat.zero_le _) hpP
    have pos : 0 < cost p r := prime.factorization_pos_of_dvd (by omega) dv
    refine ⟨mem_filter.mpr ⟨rX, ?_⟩, by omega⟩
    intro q hq hd
    exact hpX (uniq q (hx hq) p hpP hd dv ▸ hq)
  have identified : U = (free X).filter (fun r => r ∣ p + 1) := by
    ext r
    constructor
    · intro hr
      exact mem_filter.mpr ⟨(inside hr).1, Nat.dvd_of_mem_primeFactors (mem_filter.mp hr).1⟩
    · intro hr
      obtain ⟨hf, dv⟩ := mem_filter.mp hr
      obtain ⟨pr, gt⟩ := hpr r (hx (mem_filter.mp hf).1)
      exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr, dv, by omega⟩, gt⟩
  refine ⟨U, fun _ hr => (inside hr).1, cost p 2, cost p 3, identified, rfl,
    Nat.prime_two.factorization_pos_of_dvd (by omega) two, ?_, ?_⟩
  · have sub : insert p X ⊆ P := insert_subset hpP hx
    have h := (sum_le_sum_of_subset_of_nonneg (f := fun q => cost q 3) sub
      (fun _ _ _ => Nat.zero_le _)).trans budget
    rwa [sum_insert hpX] at h
  · let S := insert 2 (insert 3 U)
    have cover : (p + 1).primeFactors ⊆ S := by
      intro r hr
      by_cases h : 3 < r
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨hr, h⟩))
      · have low := (Nat.prime_of_mem_primeFactors hr).two_le
        rcases (by omega : r = 2 ∨ r = 3) with rfl | rfl <;> simp [S]
    have n3 : 3 ∉ U := fun h => (lt_irrefl 3) (mem_filter.mp h).2
    have n2 : 2 ∉ insert 3 U := by
      simp only [mem_insert, Nat.reduceEqDiff, false_or]
      exact fun h => (by have := (mem_filter.mp h).2; omega)
    calc
      p + 1 = ∏ r ∈ (p + 1).primeFactors, r ^ cost p r :=
        Nat.prod_primeFactors_pow_factorization (by omega)
      _ = ∏ r ∈ S, r ^ cost p r := by
        apply prod_subset cover
        intro r _ hr
        have hz : (p + 1).factorization r = 0 :=
          Finsupp.notMem_support_iff.mp (by simpa using hr)
        simp [cost, hz]
      _ = _ := by
        unfold S
        rw [prod_insert n2, prod_insert n3, mul_assoc]
        have eq : (∏ r ∈ U, r ^ cost p r) = ∏ r ∈ U, r :=
          prod_congr rfl (fun r hr => by simp [(inside hr).2])
        rw [eq]

private theorem free_insert {X U : Finset ℕ} {p : ℕ} (hpp : p.Prime) (h3 : 3 < p)
    (hX : ∀ q ∈ X, q.Prime ∧ 3 < q ∧ q < p)
    (idU : U = (free X).filter fun r => r ∣ p + 1) :
    free (insert p X) = insert p (free X \ U) := by
  classical
  have no (q : ℕ) (hq : q ∈ insert p X) : ¬ p ∣ q + 1 := by
    rcases mem_insert.mp hq with rfl | hq
    · intro h
      exact hpp.not_dvd_one ((Nat.dvd_add_left (dvd_refl q)).mp (by simpa [add_comm] using h))
    · obtain ⟨pr, gt, lt⟩ := hX q hq
      obtain ⟨u, hu⟩ := hpp.odd_of_ne_two (by omega)
      obtain ⟨v, hv⟩ := pr.odd_of_ne_two (by omega)
      intro dvd
      have := Nat.le_of_dvd (by omega : 0 < q + 1) dvd
      omega
  ext r
  by_cases hr : r = p
  · subst r
    exact iff_of_true (mem_filter.mpr ⟨mem_insert_self .., no⟩) (mem_insert_self ..)
  · simp only [idU, free, mem_filter, forall_mem_insert]
    simp only [mem_insert, hr, false_or, mem_sdiff, mem_filter]
    tauto

def capOK (m s t c : ℕ) : Bool :=
  decide ((D + 1) * s * (m + 1) ^ (c + 1) < D * t * (m - 1) ^ c * (m - 3))

def supportProducts (B : ℕ) : List ℕ → ℕ → List ℕ
  | [], u => [u]
  | r :: rs, u =>
    supportProducts B rs u ++
      (if 2 * (u * r) ≤ B + 1 then supportProducts B rs (u * r) else [])

def coprimeOrDivides (p v : ℕ) : Bool :=
  let g := p.gcd v
  g == 1 || g == p

def sieveWitness (p : ℕ) : ℕ :=
  (if p < 2045636575 then (if p < 44728383 then (if p < 2817535 then (if p < 261327 then (if p < 17311 then (if p < 1791 then (if p < 301 then (if p < 141 then (if p < 81 then 15 else 1155) else (if p < 237 then (if p < 165 then 165 else (if p < 185 then 15 else 715)) else 15015)) else 504735) else (if p < 4807 then (if p < 3415 then 288662489115 else (if p < 4083 then 131835 else 17385)) else 52520503035)) else (if p < 78985 then (if p < 43687 then (if p < 31213 then 1468756905 else 7735035) else 240265220412945) else 86468211660797844792915)) else (if p < 1048567 then (if p < 550671 then 340955430259209230752332045 else 150138127978620540820910770416495) else 3369206130737161838824691778174574003032119018115)) else (if p < 13921663 then (if p < 7246111 then (if p < 4390783 then 601881156004903627068782165163521762805 else 899460679943526125804844465) else 11262396000090896368556114528336747188752861888541212996573237803439541194015) else (if p < 25513447 then 434938132880776489223684100050532182496883905602662058252342989611732618037878945 else (if p < 33554365 then (if p < 31729647 then 55701573508705215 else 767450956420923836466405) else 36778382617010033285576800461706755)))) else (if p < 314155231 then (if p < 133144767 then (if p < 72955615 then 563103119139825051486456103614879325606900476164285461561824713512935 else 5072553791075088748880780662150835710918420053893061486790373102233496457135) else (if p < 205684735 then 73886181177413473308926595420232633207190258931795914298743176481235 else 4172416843722878913040872659239997554162331074768038045)) else (if p < 884521467 then (if p < 533430271 then 3344911170380265861695955871314986729247401507072773590684696966387807015 else 11117236975963057849091098595645251492758468774497655073603850724923505) else (if p < 1215152127 then 108555015579859032150830653848901160602959145359419573873800378568606842395 else 2167641655895268095137322136598520683587059965199016271189223316500038952445)))) else (if p < 65498249215 then (if p < 10995979263 then (if p < 4538235903 then (if p < 3049083375 then 498567738927244844262159692074435869901880233932431282363204950874865 else 9446799230173880555398377931226856406661510747753500216504452926549607396543903924111285) else (if p < 8118620287 then 14794224042058691504987880501340274590080503142564168176871539559149894635011526972860782946335595 else 1223098767904429095078923678695566923237133653293776608222450804629907077532972128924336156545)) else (if p < 28511567871 then (if p < 17179820031 then 563255269709016524164239354214929734563801090746796568524297983002404261306052176142319416505 else 5342189502778230902364458466432503299673030194926546415080583066802986407880767605445) else (if p < 38883295215 then 9164813781548615348414738061467454565162347810459163802664766339016688758439674056863626265 else 1076500125340014785138097203752490657911172353654842235530601715370374702818207943161017315))) else (if p < 910952759295 then (if p < 184650039295 then (if p < 118720292847 then (if p < 77766557695 then 2255677662943007708642215281633376367711851077801625281368392479615 else 19702480075438025460687882923264760615714619554131799279495) else 322584666846454177628405837164345473617422246477021986946470763326162863430780909107871016717605613845) else (if p < 369297261051 then 16024211400763149127609706942706641726055692313414727245135356964594336606393328416615 else 415945250684772868449228836019175506339400868083628647778282985934403529562095521712567615)) else (if p < 5448708890623 then (if p < 2181826220031 then 1402755089736836572958242940137584222486204602481878744846739795962287707846045 else 11992081971124494320952311693102050127972319063010574641848524297150950309381657082996557797642400365) else (if p < 23639499986173 then 13402393820542315185118048923597482163246772640626167601815057561035246076099851671545 else (if p < 94557999944703 then 2724005716139952902068178809563670003859668665 else 131443872794927409114737544841159455263540893954904125360927891743874965))))))

def possiblePrime (p : ℕ) := coprimeOrDivides p (sieveWitness p)

def powersFor (low B u : ℕ) : List ℕ :=
  let start := max 1 (low.log2 - u.log2)
  let stop := ((B + 1) / u).log2 + 1
  (List.range (stop - start)).map (fun k => 2 ^ (start + k) * u - 1)

def options (low B budget : ℕ) (labels : List ℕ) : List (ℕ × ℕ) :=
  (supportProducts B labels 1).flatMap fun v =>
    (List.range (budget + 1)).flatMap fun j =>
      ((powersFor low B (v * 3 ^ j)).filter fun p =>
        low ≤ p && p ≤ B && p != 23 && p != 137 && p != 547 && possiblePrime p).map fun p => (p, j)

def exactCut (s t c : ℕ) : ℕ :=
  (D * t * (2 * c + 3) + (D + 1) * s) / (D * t - (D + 1) * s) + 1

def linearReplay : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _, _ => false
  | f + 1, s, t, minP, b, ls =>
    if t ≤ s then true else if D * t ≤ (D + 1) * s then false else
    let lo := max minP (s / (t - s) + 1)
    let B := exactCut s t (ls.length + b)
    if B ≤ lo then true else
    (options lo (min (B - 1) (2 ^ 96)) b ls).all fun pj =>
      linearReplay f (s * (pj.1 + 1)) (t * pj.1) (pj.1 + 1) (b - pj.2)
        (pj.1 :: ls.filter (fun r => (pj.1 + 1) % r != 0))

private theorem mem_supportProducts {B : ℕ} (labels : List ℕ) (test : ℕ → Bool)
    (pos : ∀ r ∈ labels, 0 < r) (u : ℕ)
    (leB : 2 * (u * (labels.filter test).prod) ≤ B + 1) :
    u * (labels.filter test).prod ∈ supportProducts B labels u := by
  induction labels generalizing u with
  | nil => simp [supportProducts]
  | cons r rs ih =>
    have prs : ∀ x ∈ rs, 0 < x := fun x hx => pos x (List.mem_cons_of_mem _ hx)
    by_cases hr : test r = true
    · simp [hr, ← Nat.mul_assoc] at leB ⊢
      have pv : 0 < (rs.filter test).prod :=
        List.prod_pos (fun x hx => prs x (List.mem_filter.mp hx).1)
      have small := Nat.le_mul_of_pos_right (u * r) pv
      have full : 2 * ((u * r) * (rs.filter test).prod) ≤ B + 1 := by
        simpa only [Nat.mul_assoc] using leB
      have hbound : 2 * (u * r) ≤ B + 1 := (Nat.mul_le_mul_left 2 small).trans full
      exact List.mem_append_right _ (by simpa only [if_pos hbound] using ih prs (u * r) full)
    · simp [hr] at leB ⊢
      exact List.mem_append_left _ (ih prs u leB)

private theorem log2_mul_pow (u i : ℕ) (hu : 0 < u) :
    Nat.log 2 (2 ^ i * u) = Nat.log 2 u + i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, mul_right_comm (2 ^ i) 2 u,
      Nat.log_mul_base (by decide) (by positivity), ih]
    omega

private theorem mem_powersFor {p low B u i : ℕ} (hu : 0 < u) (hi : 1 ≤ i)
    (hp : p + 1 = 2 ^ i * u) (hlo : low ≤ p) (hhi : p ≤ B) :
    p ∈ powersFor low B u := by
  let start := max 1 (low.log2 - u.log2)
  have lowLog := Nat.log_mono_right (b := 2) (show low ≤ 2 ^ i * u by omega)
  rw [log2_mul_pow u i hu] at lowLog
  have hs : start ≤ i := by
    dsimp [start]
    simp only [Nat.log2_eq_log_two]
    omega
  have hdiv : 2 ^ i ≤ (B + 1) / u := (Nat.le_div_iff_mul_le hu).mpr (by omega)
  have hstop := Nat.le_log_of_pow_le (by decide : 1 < 2) hdiv
  rw [← Nat.log2_eq_log_two] at hstop
  apply List.mem_map.mpr
  refine ⟨i - start, List.mem_range.mpr ?_, ?_⟩
  · change i - start < ((B + 1) / u).log2 + 1 - start
    omega
  · change 2 ^ (start + (i - start)) * u - 1 = p
    rw [Nat.add_sub_of_le hs, ← hp]
    omega

private theorem possiblePrime_of_prime {p : ℕ} (hp : p.Prime) : possiblePrime p = true := by
  have g := (Nat.dvd_prime hp).mp (Nat.gcd_dvd_left p (sieveWitness p))
  simpa only [possiblePrime, coprimeOrDivides, Bool.or_eq_true, beq_iff_eq] using g

private theorem mem_options {p low B i j budget : ℕ} {labels : List ℕ}
    (test : ℕ → Bool) (pos : ∀ r ∈ labels, 0 < r) (hlo : low ≤ p) (hhi : p ≤ B)
    (hi : 1 ≤ i) (hj : j ≤ budget)
    (eq : p + 1 = 2 ^ i * ((labels.filter test).prod * 3 ^ j))
    (h23 : p ≠ 23) (h137 : p ≠ 137) (h547 : p ≠ 547) (pass : possiblePrime p = true) :
    (p, j) ∈ options low B budget labels := by
  let v := (labels.filter test).prod
  have hv : 0 < v := List.prod_pos (fun x hx => pos x (List.mem_filter.mp hx).1)
  have h3 : 1 ≤ 3 ^ j := Nat.one_le_pow _ _ (by decide)
  have h2 : 2 ≤ 2 ^ i := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hi
    rw [hk, pow_add]
    have := Nat.one_le_pow k 2 (by decide)
    omega
  change p + 1 = 2 ^ i * (v * 3 ^ j) at eq
  have hv2 : 2 * v ≤ p + 1 := calc
    2 * v ≤ 2 ^ i * (v * 3 ^ j) := Nat.mul_le_mul h2 (Nat.le_mul_of_pos_right v h3)
    _ = p + 1 := eq.symm
  have hmem : v ∈ supportProducts B labels 1 := by
    simpa [v] using mem_supportProducts labels test pos 1
      (by simpa [v] using hv2.trans (Nat.succ_le_succ hhi))
  apply List.mem_flatMap.mpr
  refine ⟨v, hmem, List.mem_flatMap.mpr ⟨j, List.mem_range.mpr (by omega), ?_⟩⟩
  apply List.mem_map.mpr
  exact ⟨p, List.mem_filter.mpr ⟨mem_powersFor (Nat.mul_pos hv (by positivity)) hi eq hlo hhi,
    by simp [hlo, hhi, h23, h137, h547, pass]⟩, rfl⟩

private theorem linear_power (x u : ℚ) (hu : 0 ≤ u) (hx : u ≤ x) (n : ℕ) :
    (x - n * u) * x ^ n ≤ x * (x - u) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, Nat.cast_succ]
    have x0 := hu.trans hx
    have non : 0 ≤ (n : ℚ) * u ^ 2 * x ^ n := by positivity
    have old := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hx)
    nlinarith only [non, old]

private theorem linear_cap {m c s t : ℕ} (hm : 5 ≤ m)
    (h : (D + 1) * s * (m + 1) < D * t * (m - 2 * c - 3)) :
    (D + 1) * s * (m + 1) ^ (c + 1) < D * t * (m - 1) ^ c * (m - 3) := by
  have hz : 0 < m - 2 * c - 3 := by
    by_contra! h0; rw [show m - 2 * c - 3 = 0 by omega] at h; omega
  have hm' : 2 * c + 3 < m := by omega
  let x : ℚ := (m : ℚ) + 1
  let l : ℚ := (D + 1) * s
  let r : ℚ := (D : ℚ) * t
  have m5 : (5 : ℚ) ≤ m := by exact_mod_cast hm
  have xpos : 0 < x := by dsimp [x]; linarith
  have cpos : 0 ≤ (c : ℚ) := by positivity
  have rpos : 0 ≤ r := by dsimp [r]; positivity
  have power := linear_power x 2 (by norm_num) (by dsimp [x]; linarith) c
  have prodle : (x - 2 * c - 4) * x ^ (c + 1) ≤ x * (x - 2) ^ c * (x - 4) := by
    have prod := mul_le_mul_of_nonneg_right power (show 0 ≤ x - 4 by dsimp [x]; linarith)
    have non : 0 ≤ 8 * (c : ℚ) * x ^ c := by positivity
    rw [pow_succ]
    nlinarith only [prod, non]
  have diff : (↑(m - 2 * c - 3) : ℚ) = x - 2 * c - 4 := by
    have hc : 2 * c ≤ m := by omega
    have h3 : 3 ≤ m - 2 * c := by omega
    push_cast [Nat.cast_sub h3, Nat.cast_sub hc]
    dsimp only [x]
    ring
  have lin : l * x < r * (x - 2 * c - 4) := by
    rw [← diff]
    dsimp [l, r, x]
    exact_mod_cast h
  have lhs := mul_lt_mul_of_pos_right lin (pow_pos xpos (c + 1))
  have rhs := mul_le_mul_of_nonneg_left prodle rpos
  have cut : l * x ^ (c + 1) < r * (x - 2) ^ c * (x - 4) := by
    apply (mul_lt_mul_iff_left₀ xpos).mp
    nlinarith only [lhs, rhs]
  have hx2 : x - 2 = (m : ℚ) - 1 := by dsimp [x]; ring
  have hx4 : x - 4 = (m : ℚ) - 3 := by dsimp [x]; ring
  rw [hx2, hx4] at cut
  dsimp only [l, r, x] at cut
  have m1 : 1 ≤ m := by omega
  have m3 : 3 ≤ m := by omega
  exact_mod_cast cut

private theorem exactCut_cap {s t c m : ℕ} (hm : 5 ≤ m)
    (gap : (D + 1) * s < D * t) (hc : exactCut s t c ≤ m) : capOK m s t c = true := by
  let L := (D + 1) * s
  let R := D * t
  have g : L < R := gap
  have q : (R * (2 * c + 3) + L) / (R - L) < m := hc
  have lt := (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt g)).mp q
  have exactR : (R - L) + L = R := by omega
  have mR : m * R = m * (R - L) + m * L := by rw [← Nat.mul_add, exactR]
  have mlarge : 2 * c + 3 < m := by
    by_contra! le
    have b := Nat.mul_le_mul_left R le
    nlinarith only [b, lt, mR]
  have diff : (m - 2 * c - 3) + (2 * c + 3) = m := by omega
  have rsum := congrArg (fun x : ℕ => R * x) diff
  rw [Nat.mul_add] at rsum
  have lin : L * (m + 1) < R * (m - 2 * c - 3) := by nlinarith only [rsum, lt, mR]
  exact decide_eq_true (linear_cap hm lin)

theorem linear_replay_sound
    {P : Finset ℕ} (upper : ∀ p ∈ P, p ≤ 2 ^ 96)
    (hp : ∀ p ∈ P, p.Prime ∧ 3 < p) (tern : ternary P ≤ 4)
    (labels : ∀ r, 3 < r → (∑ p ∈ P, cost p r) ≤ if r ∈ P then 1 else 0)
    (no23 : 23 ∉ P) (no137 : 137 ∉ P) (no547 : 547 ∉ P)
    (fuel : ℕ) (s t minP b : ℕ) (ls : List ℕ) (X : Finset ℕ)
    (hx : X ⊆ P) (hpref : ∀ r ∈ X, r < minP) (hres : ∀ r ∈ P \ X, minP ≤ r)
    (min5 : 5 ≤ minP) (hs : 0 < s) (hb : b = 4 - ternary X)
    (hls : ls.toFinset = free X) (nodup : ls.Nodup)
    (run : linearReplay fuel s t minP b ls = true)
    (sub : (s : ℚ) * abundance (P \ X) < t) : strictGap s t (P \ X) := by
  induction fuel generalizing s t minP b ls X with
  | zero => simp [linearReplay] at run
  | succ fuel ih =>
    have one := abundance_ge_one (T := P \ X) (fun q hq => (hp q (mem_sdiff.mp hq).1).1.pos)
    have lowprod : (s : ℚ) ≤ (s : ℚ) * abundance (P \ X) := by
      simpa using mul_le_mul_of_nonneg_left one (by positivity : (0 : ℚ) ≤ s)
    have st : s < t := by exact_mod_cast lowprod.trans_lt sub
    simp only [linearReplay, if_neg (not_le_of_gt st)] at run
    split at run
    · contradiction
    next small =>
      let lo := max minP (s / (t - s) + 1)
      let c := ls.length + b
      have lo5 : 5 ≤ lo := min5.trans (le_max_left ..)
      have cval : c = (free X).card + (4 - ternary X) := by
        rw [← hls, List.toFinset_card_of_nodup nodup, ← hb]
      have close (B : ℕ) (B5 : 5 ≤ B) (cap : capOK B s t c = true)
          (rec : ∀ p ∈ P \ X, (∀ q ∈ P \ X, p ≤ q) → lo ≤ p → p < B →
            ((s * (p + 1) : ℕ) : ℚ) * abundance (P \ insert p X) < (t * p : ℕ) →
            strictGap (s * (p + 1)) (t * p) (P \ insert p X)) : strictGap s t (P \ X) :=
        complete_step hx hp tern labels hs cval (lt_of_not_ge small) B5
          (of_decide_eq_true cap) hres rec sub
      let B := exactCut s t c
      by_cases done : B ≤ lo
      · exact close lo lo5 (exactCut_cap lo5 (lt_of_not_ge small) done)
          (fun _ _ _ h₁ h₂ => False.elim (not_lt_of_ge h₁ h₂))
      · have B5 : 5 ≤ B := lo5.trans (le_of_not_ge done)
        have hr : ∀ pj ∈ options lo (min (B - 1) (2 ^ 96)) b ls,
            linearReplay fuel (s * (pj.1 + 1)) (t * pj.1) (pj.1 + 1) (b - pj.2)
              (pj.1 :: ls.filter (fun r => (pj.1 + 1) % r != 0)) = true := by
          change (if B ≤ lo then true else _) = true at run
          simpa only [if_neg done, List.all_eq_true] using run
        apply close B B5 (exactCut_cap B5 (lt_of_not_ge small) (le_refl B))
        intro p pm least lop pB tailSub
        obtain ⟨pP, pX⟩ := mem_sdiff.mp pm
        have pp := hp p pP
        obtain ⟨U, Usub, i, j, Uid, jid, ipos, jcap, fact⟩ := nextfactor hx hp tern labels pm least
        have poss : ∀ r ∈ ls, 0 < r := by
          intro r hm
          have hm' : r ∈ free X := hls ▸ List.mem_toFinset.mpr hm
          exact (hp r (hx (mem_filter.mp hm').1)).1.pos
        have jb : j ≤ b := by change j + ternary X ≤ 4 at jcap; omega
        have op : (p, j) ∈ options lo (min (B - 1) (2 ^ 96)) b ls := by
          let test := fun r => decide (r ∈ U)
          have eqset : (ls.filter test).toFinset = U := by
            ext r
            simp only [List.mem_toFinset, List.mem_filter, test, decide_eq_true_eq]
            exact ⟨And.right, fun hu => ⟨List.mem_toFinset.mp ((hls ▸ Usub) hu), hu⟩⟩
          have hmap := List.prod_toFinset (fun x : ℕ => x) (nodup.filter test)
          rw [eqset] at hmap
          have eqprod : (∏ r ∈ U, r) = (ls.filter test).prod := by simpa using hmap
          apply mem_options test poss lop (le_min (by omega) (upper p pP)) ipos jb _
            (fun h => no23 (h ▸ pP)) (fun h => no137 (h ▸ pP)) (fun h => no547 (h ▸ pP))
            (possiblePrime_of_prime pp.1)
          rw [← eqprod, fact]
          ring
        have fnew := free_insert pp.1 pp.2 (fun q hq =>
          ⟨(hp q (hx hq)).1, (hp q (hx hq)).2, (hpref q hq).trans_le (hres p pm)⟩) Uid
        have ds : free X \ U = (free X).filter fun r => ¬ r ∣ p + 1 := by
          ext r
          simp only [Uid, mem_sdiff, mem_filter]
          tauto
        rw [ds] at fnew
        obtain ⟨nd, lsnew⟩ := update_labels nodup hls pX fnew
        apply ih (s * (p + 1)) (t * p) (p + 1) (b - j) _ (insert p X)
          (insert_subset pP hx) _ _ (by omega) (by positivity) _ lsnew nd
          (hr (p, j) op) tailSub
        · intro q hq
          rcases mem_insert.mp hq with rfl | hq
          · omega
          · have := hpref q hq; have := hres p pm; omega
        · intro q hq
          obtain ⟨qp, qn⟩ := mem_sdiff.mp hq
          have qm : q ∈ P \ X := mem_sdiff.mpr ⟨qp, fun h => qn (mem_insert_of_mem h)⟩
          have qne : q ≠ p := fun h => qn (mem_insert.mpr (Or.inl h))
          have := least q qm
          omega
        · rw [hb]
          exact budget_update pX jid


structure ReplayState where
  s : ℕ
  t : ℕ
  low : ℕ
  b : ℕ
  ls : List ℕ
deriving DecidableEq

def advance (a : ReplayState) (pj : ℕ × ℕ) : ReplayState :=
  ⟨a.s * (pj.1 + 1), a.t * pj.1, pj.1 + 1, a.b - pj.2,
    pj.1 :: a.ls.filter (fun r => (pj.1 + 1) % r != 0)⟩

def neighbors (a : ReplayState) : List ReplayState :=
  let lo := max a.low (a.s / (a.t - a.s) + 1)
  let B := exactCut a.s a.t (a.ls.length + a.b)
  if B ≤ lo then [] else
    (options lo (min (B-1) (2^96)) a.b a.ls).map (advance a)

def replayAt (fuel : ℕ) (a : ReplayState) := linearReplay fuel a.s a.t a.low a.b a.ls

theorem replay_of_children {a : ReplayState} {ch : List ReplayState} {fuel : ℕ}
    (margin : (D + 1) * a.s < D * a.t) (hch : neighbors a = ch)
    (hc : ch.all (replayAt fuel) = true) : replayAt (fuel+1) a = true := by
  rw [← hch] at hc
  unfold neighbors at hc
  dsimp only at hc
  unfold replayAt linearReplay
  by_cases st : a.t ≤ a.s
  · simp [st]
  simp only [if_neg st, if_neg (not_le_of_gt margin)]
  split
  · rfl
  next hn =>
    rw [if_neg hn, List.all_map] at hc
    exact hc

theorem replay_cons {x : ReplayState} {xs : List ReplayState} {f : ℕ}
    (hx : replayAt f x = true) (hxs : xs.all (replayAt f) = true) :
    (x::xs).all (replayAt f) = true := by simp [hx,hxs]

set_option maxHeartbeats 18000000 in
theorem checked : linearReplay 60 8192 10395 17 2 [5, 7, 11] = true := by
  have branch1 : replayAt 59 ⟨262144,322245,32,2,[31, 5, 7, 11]⟩ = true := by decide +kernel
  have branch2 : replayAt 59 ⟨393216,488565,48,1,[47, 5, 7, 11]⟩ = true := by decide +kernel
  have branch4 : replayAt 58 ⟨4718592,5478165,32,0,[31, 17, 5, 7, 11]⟩ = true := by decide +kernel
  have branch5 : replayAt 58 ⟨6488064,7598745,44,0,[43, 17, 5, 7]⟩ = true := by decide +kernel
  have branch8 : replayAt 56 ⟨12079595520,13218812145,128,0,[127, 31, 19, 17, 7, 11]⟩ = true := by decide +kernel
  have branch9 : replayAt 56 ⟨4152360960,4475660805,44,0,[43, 31, 19, 17, 7]⟩ = true := by decide +kernel
  have branch10 : replayAt 56 ⟨6417285120,6973704045,68,0,[67, 31, 19, 7, 11]⟩ = true := by decide +kernel
  have branch12 : replayAt 55 ⟨459024629760,489096049365,128,0,[127, 37, 31, 17, 7, 11]⟩ = true := by decide +kernel
  have branch14 : replayAt 54 ⟨20197083709440,21031130122695,128,0,[127, 43, 37, 31, 17, 7]⟩ = true := by decide +kernel
  have branch15 : replayAt 54 ⟨35344896491520,36928677302055,224,0,[223, 43, 37, 31, 17]⟩ = true := by decide +kernel
  have branch16 : replayAt 54 ⟨10729700720640,11095163135595,68,0,[67, 43, 37, 31, 7]⟩ = true := by decide +kernel
  have branch17 : replayAt 54 ⟨42918802882560,44877450891735,272,0,[271, 43, 37, 31, 7]⟩ = true := by decide +kernel
  have branch19 : replayAt 53 ⟨1252219189985280,1282898937484395,128,0,[127, 61, 43, 37, 17, 7]⟩ = true := by decide +kernel
  have branch20 : replayAt 53 ⟨2191383582474240,2252649315425355,224,0,[223, 61, 43, 37, 17]⟩ = true := by decide +kernel
  have branch22 : replayAt 52 ⟨85150904918999040,85954228811454465,128,0,[127, 67, 61, 43, 37, 7]⟩ = true := by decide +kernel
  have branch23 : replayAt 52 ⟨149014083608248320,150927504133498785,224,0,[223, 67, 61, 43, 37]⟩ = true := by decide +kernel
  have branch25 : replayAt 51 ⟨176432674992166010880,177024426249568648905,3584,0,[3583, 73, 67, 61, 43]⟩ = true := by decide +kernel
  have branch27 : replayAt 50 ⟨57847863313056430817280,57931947536521900318785,1952,0,[1951, 601, 73, 67]⟩ = true := by decide +kernel
  have branch28 : replayAt 50 ⟨63537817081553784668160,63633092552930001221505,2144,0,[2143, 601, 73, 61]⟩ = true := by decide +kernel
  have branch30 : replayAt 49 ⟨291811175668642958026997760,292106211844312000768279185,8192,0,[8191, 1201, 73, 67, 61]⟩ = true := by decide +kernel
  have branch32 : replayAt 48 ⟨569615414905191054068699627520,569899219308252713498912689935,8192,0,[8191, 1951, 1201, 73, 67]⟩ = true := by decide +kernel
  have branch34 : replayAt 47 ⟨1221255449556729619923292001402880,1221294026977585565028169894530705,8192,0,[8191, 2143, 1951, 1201, 73]⟩ = true := by decide +kernel
  have branch35 : replayAt 47 ⟨1392994497150644722725004939100160,1393059466982246604084750497448465,9344,0,[9343, 2143, 1951, 1201]⟩ = true := by decide +kernel
  have branch36 : replayAt 47 ⟨5729405448897001068468256615956480,5730136827099937840263410721121905,38432,0,[38431, 2143, 1951, 73]⟩ = true := by decide +kernel
  have branch37 : replayAt 47 ⟨2326825568442558094209319037829120,2327034047007591003954907525813785,15608,0,[15607, 2143, 1201, 73]⟩ = true := by decide +kernel
  have branch33 : replayAt 48 ⟨149079034369717971182042480640,149101944448490485292170662255,2144,0,[2143, 1951, 1201, 73]⟩ = true := by
    apply replay_of_children (ch := [⟨1221255449556729619923292001402880,1221294026977585565028169894530705,8192,0,[8191, 2143, 1951, 1201, 73]⟩,
      ⟨1392994497150644722725004939100160,1393059466982246604084750497448465,9344,0,[9343, 2143, 1951, 1201]⟩,
      ⟨5729405448897001068468256615956480,5730136827099937840263410721121905,38432,0,[38431, 2143, 1951, 73]⟩,
      ⟨2326825568442558094209319037829120,2327034047007591003954907525813785,15608,0,[15607, 2143, 1201, 73]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch34 (replay_cons branch35 (replay_cons branch36 (replay_cons branch37 rfl))))
  have branch38 : replayAt 48 ⟨649717582626233546047110512640,650051081186302661728768314255,9344,0,[9343, 1951, 1201, 67]⟩ = true := by decide +kernel
  have branch39 : replayAt 48 ⟨680173094311838243518068817920,680525487004519569128661338085,9782,0,[9781, 1951, 1201]⟩ = true := by decide +kernel
  have branch40 : replayAt 48 ⟨1085273119609402096179719700480,1085876830148199255228608271495,15608,0,[15607, 1201, 73, 67]⟩ = true := by decide +kernel
  have branch31 : replayAt 49 ⟨69533131702293829842370560,69576268991362802282860785,1952,0,[1951, 1201, 73, 67]⟩ = true := by
    apply replay_of_children (ch := [⟨569615414905191054068699627520,569899219308252713498912689935,8192,0,[8191, 1951, 1201, 73, 67]⟩,
      ⟨149079034369717971182042480640,149101944448490485292170662255,2144,0,[2143, 1951, 1201, 73]⟩,
      ⟨649717582626233546047110512640,650051081186302661728768314255,9344,0,[9343, 1951, 1201, 67]⟩,
      ⟨680173094311838243518068817920,680525487004519569128661338085,9782,0,[9781, 1951, 1201]⟩,
      ⟨1085273119609402096179719700480,1085876830148199255228608271495,15608,0,[15607, 1201, 73, 67]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch32 (replay_cons branch33 (replay_cons branch38 (replay_cons branch39 (replay_cons branch40 rfl)))))
  have branch41 : replayAt 49 ⟨76372456132027649171128320,76423344156068931467027505,2144,0,[2143, 1201, 73, 61]⟩ = true := by decide +kernel
  have branch42 : replayAt 49 ⟨332847122247045873999544320,333188662832548775873279505,9344,0,[9343, 1201, 67, 61]⟩ = true := by decide +kernel
  have branch43 : replayAt 49 ⟨348449331102376149343272960,348808553052034633074659835,9782,0,[9781, 1201, 61]⟩ = true := by decide +kernel
  have branch29 : replayAt 50 ⟨35621481404863642337280,35661849816177756167535,1202,0,[1201, 73, 67, 61]⟩ = true := by
    apply replay_of_children (ch := [⟨291811175668642958026997760,292106211844312000768279185,8192,0,[8191, 1201, 73, 67, 61]⟩,
      ⟨69533131702293829842370560,69576268991362802282860785,1952,0,[1951, 1201, 73, 67]⟩,
      ⟨76372456132027649171128320,76423344156068931467027505,2144,0,[2143, 1201, 73, 61]⟩,
      ⟨332847122247045873999544320,333188662832548775873279505,9344,0,[9343, 1201, 67, 61]⟩,
      ⟨348449331102376149343272960,348808553052034633074659835,9782,0,[9781, 1201, 61]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch30 (replay_cons branch31 (replay_cons branch41 (replay_cons branch42 (replay_cons branch43 rfl)))))
  have branch26 : replayAt 51 ⟨29635175877590384640,29693463627125525535,602,0,[601, 73, 67, 61]⟩ = true := by
    apply replay_of_children (ch := [⟨57847863313056430817280,57931947536521900318785,1952,0,[1951, 601, 73, 67]⟩,
      ⟨63537817081553784668160,63633092552930001221505,2144,0,[2143, 601, 73, 61]⟩,
      ⟨35621481404863642337280,35661849816177756167535,1202,0,[1201, 73, 67, 61]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch27 (replay_cons branch28 (replay_cons branch29 rfl)))
  have branch45 : replayAt 50 ⟨196798046619833173278720,197084411310291817792095,8192,0,[8191, 487, 73, 67, 43, 7]⟩ = true := by decide +kernel
  have branch46 : replayAt 50 ⟨86099145396177013309440,86210895583539932016735,3584,0,[3583, 487, 73, 67, 43]⟩ = true := by decide +kernel
  have branch47 : replayAt 50 ⟨132223687572700413296640,132408193803019884423135,5504,0,[5503, 487, 73, 67, 7]⟩ = true := by decide +kernel
  have branch48 : replayAt 50 ⟨51505738763784463319040,51562921918929967711935,2144,0,[2143, 487, 73, 43, 7]⟩ = true := by decide +kernel
  have branch49 : replayAt 50 ⟨22533760709155702702080,22545243974819122606665,938,0,[937, 487, 73, 43]⟩ = true := by decide +kernel
  have branch51 : replayAt 49 ⟨201127603645469503090851840,201223183947807945965728995,8192,0,[8191, 1021, 487, 67, 43]⟩ = true := by decide +kernel
  have branch53 : replayAt 48 ⟨1107006330464664145012048527360,1107331181264787126649406659485,8192,0,[8191, 5503, 1021, 487, 67]⟩ = true := by decide +kernel
  have branch54 : replayAt 48 ⟨2105906573969888432112764190720,2106646538597140495003992671805,15584,0,[15583, 5503, 1021, 67]⟩ = true := by decide +kernel
  have branch57 : replayAt 46 ⟨310177718469002363567469377991129169920,310221710599732583242147690761444070485,34304,0,[34303, 8191, 8167, 5503, 487]⟩ = true := by decide +kernel
  have branch59 : replayAt 45 ⟨18469481321536698588983184378703310267351040,18471313038543668850617840639092382383105035,131072,0,[131071, 15583, 8191, 8167, 5503, 67]⟩ = true := by decide +kernel
  have branch60 : replayAt 45 ⟨4833809564620932833835442786613756984033280,4834184916275632844662387465135582950367755,34304,0,[34303, 15583, 8191, 8167, 5503]⟩ = true := by decide +kernel
  have branch62 : replayAt 44 ⟨301680507905980434752451333641739869906911887360,301691955858533743337141191158295881463254536655,131072,0,[131071, 16333, 15583, 8191, 5503, 67]⟩ = true := by decide +kernel
  have branch65 : replayAt 42 ⟨5425776895305582029700118897883215034993452192365249822720,5425814266330649277011970207757231345620493038185709205455,524288,0,[524287, 131071, 34303, 16333, 15583, 8191, 5503]⟩ = true := by decide +kernel
  have branch66 : replayAt 42 ⟨2712557284512208398759379510044031637672812921610336993280,2712570792642565641808560050364505824542536913430801117615,262112,0,[262111, 131071, 34303, 16333, 15583, 5503]⟩ = true := by decide +kernel
  have branch67 : replayAt 42 ⟨10850229138048833595037518040176126550691251686441347973120,10850314217387748013083233283320864207241013155784317099855,1048448,0,[1048447, 131071, 34303, 16333, 15583, 5503]⟩ = true := by decide +kernel
  have branch69 : replayAt 41 ⟨1488963398717339042918425428432703402763043124437641317350113280,1488968228409255766545455900323362697559212561018036877288577465,524288,0,[524287, 274423, 131071, 16333, 15583, 8191, 5503]⟩ = true := by decide +kernel
  have branch70 : replayAt 41 ⟨2977563280979913110484575850657293352546896052799980476175482880,2977575778478197972994340127308761518343700553249799651493508665,1048448,0,[1048447, 274423, 131071, 16333, 15583, 5503]⟩ = true := by decide +kernel
  have branch71 : replayAt 41 ⟨5664676914602610914501421741031937774720825441433536291080765440,5664703253474442366173864475508045543554673749483545787494204985,1994624,0,[1994623, 274423, 131071, 16333, 8191, 5503]⟩ = true := by decide +kernel
  have branch72 : replayAt 41 ⟨5937314255676342428707676397117027509113472497910155184638525440,5937341998908314565157176604992550822086631257218300874344924985,2090624,0,[2090623, 274423, 131071, 15583, 8191, 5503]⟩ = true := by decide +kernel
  have branch73 : replayAt 41 ⟨6234829754123051943585251790569881681769448598290265552233431040,6234859029863027602297715966292517207284629887533852362870773185,2195384,0,[2195383, 131071, 16333, 15583, 8191, 5503]⟩ = true := by decide +kernel
  have branch68 : replayAt 42 ⟨2839972302851369939648486000886351399923406838298113474560,2839986931602835406076168015463596651374557372237032154695,274424,0,[274423, 131071, 16333, 15583, 8191, 5503]⟩ = true := by
    apply replay_of_children (ch := [⟨1488963398717339042918425428432703402763043124437641317350113280,1488968228409255766545455900323362697559212561018036877288577465,524288,0,[524287, 274423, 131071, 16333, 15583, 8191, 5503]⟩,
      ⟨2977563280979913110484575850657293352546896052799980476175482880,2977575778478197972994340127308761518343700553249799651493508665,1048448,0,[1048447, 274423, 131071, 16333, 15583, 5503]⟩,
      ⟨5664676914602610914501421741031937774720825441433536291080765440,5664703253474442366173864475508045543554673749483545787494204985,1994624,0,[1994623, 274423, 131071, 16333, 8191, 5503]⟩,
      ⟨5937314255676342428707676397117027509113472497910155184638525440,5937341998908314565157176604992550822086631257218300874344924985,2090624,0,[2090623, 274423, 131071, 15583, 8191, 5503]⟩,
      ⟨6234829754123051943585251790569881681769448598290265552233431040,6234859029863027602297715966292517207284629887533852362870773185,2195384,0,[2195383, 131071, 16333, 15583, 8191, 5503]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch69 (replay_cons branch70 (replay_cons branch71 (replay_cons branch72 (replay_cons branch73 rfl)))))
  have branch64 : replayAt 43 ⟨10348848143206752833748090549246244497286705383997440,10348939161815282997693954280303023621834020370876465,131072,0,[131071, 34303, 16333, 15583, 8191, 5503]⟩ = true := by
    apply replay_of_children (ch := [⟨5425776895305582029700118897883215034993452192365249822720,5425814266330649277011970207757231345620493038185709205455,524288,0,[524287, 131071, 34303, 16333, 15583, 8191, 5503]⟩,
      ⟨2712557284512208398759379510044031637672812921610336993280,2712570792642565641808560050364505824542536913430801117615,262112,0,[262111, 131071, 34303, 16333, 15583, 5503]⟩,
      ⟨10850229138048833595037518040176126550691251686441347973120,10850314217387748013083233283320864207241013155784317099855,1048448,0,[1048447, 131071, 34303, 16333, 15583, 5503]⟩,
      ⟨2839972302851369939648486000886351399923406838298113474560,2839986931602835406076168015463596651374557372237032154695,274424,0,[274423, 131071, 16333, 15583, 8191, 5503]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch65 (replay_cons branch66 (replay_cons branch67 (replay_cons branch68 rfl))))
  have branch74 : replayAt 43 ⟨41395392572827011334992362196984977989146821535989760,41395993517487844580509572733535498665765066553133105,524288,0,[524287, 34303, 16333, 15583, 8191, 5503]⟩ = true := by decide +kernel
  have branch75 : replayAt 43 ⟨20695169712159793081355129318573239423162940380938240,20695430664621202568139100566597537399901861688938065,262112,0,[262111, 34303, 16333, 15583, 5503]⟩ = true := by decide +kernel
  have branch76 : replayAt 43 ⟨21667269156275710599124801642504512023341421800980480,21667546075049670835472133541848285672456587439151545,274424,0,[274423, 16333, 15583, 8191, 5503]⟩ = true := by decide +kernel
  have branch63 : replayAt 44 ⟨78955445428518316907868122476549106577199595520,78956742237529911251870774468059476328356542415,34304,0,[34303, 16333, 15583, 8191, 5503]⟩ = true := by
    apply replay_of_children (ch := [⟨10348848143206752833748090549246244497286705383997440,10348939161815282997693954280303023621834020370876465,131072,0,[131071, 34303, 16333, 15583, 8191, 5503]⟩,
      ⟨41395392572827011334992362196984977989146821535989760,41395993517487844580509572733535498665765066553133105,524288,0,[524287, 34303, 16333, 15583, 8191, 5503]⟩,
      ⟨20695169712159793081355129318573239423162940380938240,20695430664621202568139100566597537399901861688938065,262112,0,[262111, 34303, 16333, 15583, 5503]⟩,
      ⟨21667269156275710599124801642504512023341421800980480,21667546075049670835472133541848285672456587439151545,274424,0,[274423, 16333, 15583, 8191, 5503]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch64 (replay_cons branch74 (replay_cons branch75 (replay_cons branch76 rfl))))
  have branch77 : replayAt 44 ⟨603287363344210386000324432094602361915897282560,603312557636976432619278213759657680083428903855,262112,0,[262111, 16333, 15583, 5503, 67]⟩ = true := by decide +kernel
  have branch61 : replayAt 45 ⟨2301639617202609518069849652418059310202880,2301744519066259838844146997873640099360305,16334,0,[16333, 15583, 8191, 5503, 67]⟩ = true := by
    apply replay_of_children (ch := [⟨301680507905980434752451333641739869906911887360,301691955858533743337141191158295881463254536655,131072,0,[131071, 16333, 15583, 8191, 5503, 67]⟩,
      ⟨78955445428518316907868122476549106577199595520,78956742237529911251870774468059476328356542415,34304,0,[34303, 16333, 15583, 8191, 5503]⟩,
      ⟨603287363344210386000324432094602361915897282560,603312557636976432619278213759657680083428903855,262112,0,[262111, 16333, 15583, 5503, 67]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch62 (replay_cons branch63 (replay_cons branch77 rfl)))
  have branch78 : replayAt 45 ⟨2308403343272508211400776111541119604490240,2308508967539607078926466171075007559396385,16382,0,[16381, 15583, 8167, 5503, 67]⟩ = true := by decide +kernel
  have branch58 : replayAt 46 ⟨140910959789556111060967898397089464320,140926009861400835048316108361822084085,15584,0,[15583, 8191, 8167, 5503, 67]⟩ = true := by
    apply replay_of_children (ch := [⟨18469481321536698588983184378703310267351040,18471313038543668850617840639092382383105035,131072,0,[131071, 15583, 8191, 8167, 5503, 67]⟩,
      ⟨4833809564620932833835442786613756984033280,4834184916275632844662387465135582950367755,34304,0,[34303, 15583, 8191, 8167, 5503]⟩,
      ⟨2301639617202609518069849652418059310202880,2301744519066259838844146997873640099360305,16334,0,[16333, 15583, 8191, 5503, 67]⟩,
      ⟨2308403343272508211400776111541119604490240,2308508967539607078926466171075007559396385,16382,0,[16381, 15583, 8167, 5503, 67]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch59 (replay_cons branch60 (replay_cons branch61 (replay_cons branch78 rfl))))
  have branch79 : replayAt 46 ⟨590064644118766215067803074537812131840,590156492685967675848550618197229271715,65258,0,[65257, 8191, 8167, 5503]⟩ = true := by decide +kernel
  have branch80 : replayAt 46 ⟨147692480569982643613311707675696824320,147708690179442972395825386502832580335,16334,0,[16333, 8191, 5503, 487, 67]⟩ = true := by decide +kernel
  have branch81 : replayAt 46 ⟨148126497899929941696661711469527695360,148142781719797669186065980303857252095,16382,0,[16381, 8167, 5503, 487, 67]⟩ = true := by decide +kernel
  have branch56 : replayAt 47 ⟨9042027707235376736458412371476480,9043573757389516463345704188013995,8192,0,[8191, 8167, 5503, 487, 67]⟩ = true := by
    apply replay_of_children (ch := [⟨310177718469002363567469377991129169920,310221710599732583242147690761444070485,34304,0,[34303, 8191, 8167, 5503, 487]⟩,
      ⟨140910959789556111060967898397089464320,140926009861400835048316108361822084085,15584,0,[15583, 8191, 8167, 5503, 67]⟩,
      ⟨590064644118766215067803074537812131840,590156492685967675848550618197229271715,65258,0,[65257, 8191, 8167, 5503]⟩,
      ⟨147692480569982643613311707675696824320,147708690179442972395825386502832580335,16334,0,[16333, 8191, 5503, 487, 67]⟩,
      ⟨148126497899929941696661711469527695360,148142781719797669186065980303857252095,16382,0,[16381, 8167, 5503, 487, 67]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch57 (replay_cons branch58 (replay_cons branch79 (replay_cons branch80 (replay_cons branch81 rfl)))))
  have branch82 : replayAt 47 ⟨37863491024048140083919601805557760,37873484385268292423653728575441835,34304,0,[34303, 8167, 5503, 487]⟩ = true := by decide +kernel
  have branch83 : replayAt 47 ⟨17201044896186048713497057909800960,17204982280722846422697608150631435,15584,0,[15583, 8167, 5503, 67]⟩ = true := by decide +kernel
  have branch84 : replayAt 47 ⟨18028867257077959425453089315880960,18033047268885724868248734770215185,16334,0,[16333, 5503, 487, 67]⟩ = true := by decide +kernel
  have branch55 : replayAt 48 ⟨1103763147855880949274708541440,1104086650883837927401502159445,8168,0,[8167, 5503, 487, 67]⟩ = true := by
    apply replay_of_children (ch := [⟨9042027707235376736458412371476480,9043573757389516463345704188013995,8192,0,[8191, 8167, 5503, 487, 67]⟩,
      ⟨37863491024048140083919601805557760,37873484385268292423653728575441835,34304,0,[34303, 8167, 5503, 487]⟩,
      ⟨17201044896186048713497057909800960,17204982280722846422697608150631435,15584,0,[15583, 8167, 5503, 67]⟩,
      ⟨18028867257077959425453089315880960,18033047268885724868248734770215185,16334,0,[16333, 5503, 487, 67]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch56 (replay_cons branch82 (replay_cons branch83 (replay_cons branch84 rfl))))
  have branch52 : replayAt 49 ⟨135132608699299822389166080,135188765872883301996020835,5504,0,[5503, 1021, 487, 67]⟩ = true := by
    apply replay_of_children (ch := [⟨1107006330464664145012048527360,1107331181264787126649406659485,8192,0,[8191, 5503, 1021, 487, 67]⟩,
      ⟨2105906573969888432112764190720,2106646538597140495003992671805,15584,0,[15583, 5503, 1021, 67]⟩,
      ⟨1103763147855880949274708541440,1104086650883837927401502159445,8168,0,[8167, 5503, 487, 67]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch53 (replay_cons branch54 (replay_cons branch55 rfl)))
  have branch85 : replayAt 49 ⟨52638865016587721512058880,52645743279227497033885635,2144,0,[2143, 1021, 487, 43]⟩ = true := by decide +kernel
  have branch86 : replayAt 49 ⟨382613839747436125020487680,382817833653850716882426435,15584,0,[15583, 1021, 67, 43]⟩ = true := by decide +kernel
  have branch87 : replayAt 49 ⟨200538362619164416656015360,200633590929281833073142315,8168,0,[8167, 487, 67, 43]⟩ = true := by decide +kernel
  have branch50 : replayAt 50 ⟨24551709429378601451520,24566375771921370524445,1022,0,[1021, 487, 67, 43]⟩ = true := by
    apply replay_of_children (ch := [⟨201127603645469503090851840,201223183947807945965728995,8192,0,[8191, 1021, 487, 67, 43]⟩,
      ⟨135132608699299822389166080,135188765872883301996020835,5504,0,[5503, 1021, 487, 67]⟩,
      ⟨52638865016587721512058880,52645743279227497033885635,2144,0,[2143, 1021, 487, 43]⟩,
      ⟨382613839747436125020487680,382817833653850716882426435,15584,0,[15583, 1021, 67, 43]⟩,
      ⟨200538362619164416656015360,200633590929281833073142315,8168,0,[8167, 487, 67, 43]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch51 (replay_cons branch52 (replay_cons branch85 (replay_cons branch86 (replay_cons branch87 rfl)))))
  have branch88 : replayAt 50 ⟨150817643637611408916480,151031479647747740236965,6278,0,[6277, 487, 67, 7]⟩ = true := by decide +kernel
  have branch44 : replayAt 51 ⟨24023199050272604160,24061092822645808545,488,0,[487, 73, 67, 43, 7]⟩ = true := by
    apply replay_of_children (ch := [⟨196798046619833173278720,197084411310291817792095,8192,0,[8191, 487, 73, 67, 43, 7]⟩,
      ⟨86099145396177013309440,86210895583539932016735,3584,0,[3583, 487, 73, 67, 43]⟩,
      ⟨132223687572700413296640,132408193803019884423135,5504,0,[5503, 487, 73, 67, 7]⟩,
      ⟨51505738763784463319040,51562921918929967711935,2144,0,[2143, 487, 73, 43, 7]⟩,
      ⟨22533760709155702702080,22545243974819122606665,938,0,[937, 487, 73, 43]⟩,
      ⟨24551709429378601451520,24566375771921370524445,1022,0,[1021, 487, 67, 43]⟩,
      ⟨150817643637611408916480,151031479647747740236965,6278,0,[6277, 487, 67, 7]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch45 (replay_cons branch46 (replay_cons branch47 (replay_cons branch48 (replay_cons branch49 (replay_cons branch50 (replay_cons branch88 rfl)))))))
  have branch89 : replayAt 51 ⟨96092796201090416640,96392591574911647785,1952,0,[1951, 73, 67, 43, 7]⟩ = true := by decide +kernel
  have branch90 : replayAt 51 ⟨42040598337977057280,42143967510712268355,854,0,[853, 73, 67, 43]⟩ = true := by decide +kernel
  have branch91 : replayAt 51 ⟨105544546647099310080,105878689771930118505,2144,0,[2143, 73, 61, 43, 7]⟩ = true := by decide +kernel
  have branch92 : replayAt 51 ⟨46175739158105948160,46294135471907849295,938,0,[937, 73, 61, 43]⟩ = true := by decide +kernel
  have branch93 : replayAt 51 ⟨50310879978234839040,50444303433103430235,1022,0,[1021, 67, 61, 43]⟩ = true := by decide +kernel
  have branch24 : replayAt 52 ⟨49227866906296320,49406761442804535,74,0,[73, 67, 61, 43, 7]⟩ = true := by
    apply replay_of_children (ch := [⟨176432674992166010880,177024426249568648905,3584,0,[3583, 73, 67, 61, 43]⟩,
      ⟨29635175877590384640,29693463627125525535,602,0,[601, 73, 67, 61]⟩,
      ⟨24023199050272604160,24061092822645808545,488,0,[487, 73, 67, 43, 7]⟩,
      ⟨96092796201090416640,96392591574911647785,1952,0,[1951, 73, 67, 43, 7]⟩,
      ⟨42040598337977057280,42143967510712268355,854,0,[853, 73, 67, 43]⟩,
      ⟨105544546647099310080,105878689771930118505,2144,0,[2143, 73, 61, 43, 7]⟩,
      ⟨46175739158105948160,46294135471907849295,938,0,[937, 73, 61, 43]⟩,
      ⟨50310879978234839040,50444303433103430235,1022,0,[1021, 67, 61, 43]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch25 (replay_cons branch26 (replay_cons branch44 (replay_cons branch89 (replay_cons branch90 (replay_cons branch91 (replay_cons branch92 (replay_cons branch93 rfl))))))))
  have branch94 : replayAt 52 ⟨400475349697167360,406759775714048295,602,0,[601, 67, 61, 37]⟩ = true := by decide +kernel
  have branch95 : replayAt 52 ⟨324637825003683840,329604011269120665,488,0,[487, 67, 43, 37, 7]⟩ = true := by decide +kernel
  have branch21 : replayAt 53 ⟨665241444679680,676804951271295,68,0,[67, 61, 43, 37, 7]⟩ = true := by
    apply replay_of_children (ch := [⟨85150904918999040,85954228811454465,128,0,[127, 67, 61, 43, 37, 7]⟩,
      ⟨149014083608248320,150927504133498785,224,0,[223, 67, 61, 43, 37]⟩,
      ⟨49227866906296320,49406761442804535,74,0,[73, 67, 61, 43, 7]⟩,
      ⟨400475349697167360,406759775714048295,602,0,[601, 67, 61, 37]⟩,
      ⟨324637825003683840,329604011269120665,488,0,[487, 67, 43, 37, 7]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch22 (replay_cons branch23 (replay_cons branch24 (replay_cons branch94 (replay_cons branch95 rfl)))))
  have branch96 : replayAt 53 ⟨2660965778718720,2737524504395835,272,0,[271, 61, 43, 37, 7]⟩ = true := by decide +kernel
  have branch101 : replayAt 49 ⟨31074734181020215164272640,31145045688327358661577165,5504,0,[5503, 271, 223, 127, 73, 61]⟩ = true := by decide +kernel
  have branch103 : replayAt 48 ⟨22570374370735426976989839360,22576434075325192670566701435,8192,0,[8191, 487, 271, 223, 127, 73, 43]⟩ = true := by decide +kernel
  have branch106 : replayAt 46 ⟨16282725978803770501542979284164935680,16284014196150276651866736225199228155,131072,0,[131071, 8191, 5503, 487, 271, 223, 127, 73]⟩ = true := by decide +kernel
  have branch107 : replayAt 46 ⟨18572484319573050728322460746000629760,18573971163469072565892017806196337915,149504,0,[149503, 8191, 5503, 487, 271, 223, 127]⟩ = true := by decide +kernel
  have branch109 : replayAt 45 ⟨301914305098979512639609921886986237378560,301921907210822279402261156351418889221855,131072,0,[131071, 18541, 8191, 5503, 487, 271, 223]⟩ = true := by decide +kernel
  have branch112 : replayAt 43 ⟨102815197554541157137494583184289284891742552257986560,102815368761124981302122607689341402578076264117079265,2454338,0,[2454337, 524287, 34687, 18541, 8191, 487]⟩ = true := by decide +kernel
  have branch114 : replayAt 42 ⟨107796388245663567118491920750401732166177695429781492858880,107796464931495203271266541664066925508776324884759404151455,2454338,0,[2454337, 1048447, 524287, 34687, 18541, 487]⟩ = true := by decide +kernel
  have branch115 : replayAt 42 ⟨431185552982654268473967683001606928664710781719125971435520,431185991488405775299142641810097429656363719360347670717465,9817352,0,[9817351, 1048447, 524287, 34687, 18541, 487]⟩ = true := by decide +kernel
  have branch116 : replayAt 42 ⟨104234853883713070219679080035858716305544258094581132820480,104234926584766556784143133646529322893688554873996766387105,2373248,0,[2373247, 1048447, 524287, 34687, 5503, 487, 223]⟩ = true := by decide +kernel
  have branch117 : replayAt 42 ⟨416939415534852280878716320143434865222177032378324531281920,416939838101491189350649009739947019196012639317297119660065,9492992,0,[9492991, 1048447, 524287, 34687, 5503, 487, 223]⟩ = true := by decide +kernel
  have branch118 : replayAt 42 ⟨46054166136982122766996863231116393057687087437666572042240,46054173743301233603927158899660335268349096849123336644195,1048574,0,[1048573, 1048447, 34687, 18541, 5503, 487, 223]⟩ = true := by decide +kernel
  have branch119 : replayAt 42 ⟨92097176401132386781838115887050964361414366106272336445440,92097235522097320487404913159680307810571455434432109872995,2096894,0,[2096893, 524287, 34687, 18541, 5503, 487, 223]⟩ = true := by decide +kernel
  have branch113 : replayAt 43 ⟨43920759180546268329175492841817928975625075042549760,43920808320738025491717943242540419473273770018037215,1048448,0,[1048447, 524287, 34687, 18541, 5503, 487, 223]⟩ = true := by
    apply replay_of_children (ch := [⟨107796388245663567118491920750401732166177695429781492858880,107796464931495203271266541664066925508776324884759404151455,2454338,0,[2454337, 1048447, 524287, 34687, 18541, 487]⟩,
      ⟨431185552982654268473967683001606928664710781719125971435520,431185991488405775299142641810097429656363719360347670717465,9817352,0,[9817351, 1048447, 524287, 34687, 18541, 487]⟩,
      ⟨104234853883713070219679080035858716305544258094581132820480,104234926584766556784143133646529322893688554873996766387105,2373248,0,[2373247, 1048447, 524287, 34687, 5503, 487, 223]⟩,
      ⟨416939415534852280878716320143434865222177032378324531281920,416939838101491189350649009739947019196012639317297119660065,9492992,0,[9492991, 1048447, 524287, 34687, 5503, 487, 223]⟩,
      ⟨46054166136982122766996863231116393057687087437666572042240,46054173743301233603927158899660335268349096849123336644195,1048574,0,[1048573, 1048447, 34687, 18541, 5503, 487, 223]⟩,
      ⟨92097176401132386781838115887050964361414366106272336445440,92097235522097320487404913159680307810571455434432109872995,2096894,0,[2096893, 524287, 34687, 18541, 5503, 487, 223]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch114 (replay_cons branch115 (replay_cons branch116 (replay_cons branch117 (replay_cons branch118 (replay_cons branch119 rfl))))))
  have branch120 : replayAt 43 ⟨99418239038763076680654720153845222944337018235125760,99418403204708065151736934386315496056251345918293215,2373248,0,[2373247, 524287, 34687, 8191, 5503, 487, 223]⟩ = true := by decide +kernel
  have branch121 : replayAt 43 ⟨43926037473467566123448052007459018528040577537146880,43926086624599272642229086353111158950666172776614685,1048574,0,[1048573, 34687, 18541, 8191, 5503, 487, 223]⟩ = true := by decide +kernel
  have branch111 : replayAt 44 ⟨41891213661093605337771155881663114408749957120,41891300486088496120183417228091090415894909345,524288,0,[524287, 34687, 18541, 8191, 5503, 487, 223]⟩ = true := by
    apply replay_of_children (ch := [⟨102815197554541157137494583184289284891742552257986560,102815368761124981302122607689341402578076264117079265,2454338,0,[2454337, 524287, 34687, 18541, 8191, 487]⟩,
      ⟨43920759180546268329175492841817928975625075042549760,43920808320738025491717943242540419473273770018037215,1048448,0,[1048447, 524287, 34687, 18541, 5503, 487, 223]⟩,
      ⟨99418239038763076680654720153845222944337018235125760,99418403204708065151736934386315496056251345918293215,2373248,0,[2373247, 524287, 34687, 8191, 5503, 487, 223]⟩,
      ⟨43926037473467566123448052007459018528040577537146880,43926086624599272642229086353111158950666172776614685,1048574,0,[1048573, 34687, 18541, 8191, 5503, 487, 223]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch112 (replay_cons branch113 (replay_cons branch120 (replay_cons branch121 rfl))))
  have branch122 : replayAt 44 ⟨196104426488001169466962019318178720267758469120,196105127079490777574348796917225494010105656095,2454338,0,[2454337, 34687, 18541, 8191, 487]⟩ = true := by decide +kernel
  have branch123 : replayAt 44 ⟨20943049993775495686137911244305576789677178880,20943053445363211001908106958730969488086926785,262112,0,[262111, 34687, 18541, 5503, 487, 223]⟩ = true := by decide +kernel
  have branch124 : replayAt 44 ⟨83772199975101982744551644977222307158708715520,83772453485854170505310914141568300326488678945,1048448,0,[1048447, 34687, 18541, 5503, 487, 223]⟩ = true := by decide +kernel
  have branch125 : replayAt 44 ⟨189625242307211068497952881152811475647615467520,189625917111635545324863928318488720979637766945,2373248,0,[2373247, 34687, 8191, 5503, 487, 223]⟩ = true := by decide +kernel
  have branch110 : replayAt 45 ⟨79901149103343210864584266436887959306240,79901467108832559495435548140791380323935,34688,0,[34687, 18541, 8191, 5503, 487, 223]⟩ = true := by
    apply replay_of_children (ch := [⟨41891213661093605337771155881663114408749957120,41891300486088496120183417228091090415894909345,524288,0,[524287, 34687, 18541, 8191, 5503, 487, 223]⟩,
      ⟨196104426488001169466962019318178720267758469120,196105127079490777574348796917225494010105656095,2454338,0,[2454337, 34687, 18541, 8191, 487]⟩,
      ⟨20943049993775495686137911244305576789677178880,20943053445363211001908106958730969488086926785,262112,0,[262111, 34687, 18541, 5503, 487, 223]⟩,
      ⟨83772199975101982744551644977222307158708715520,83772453485854170505310914141568300326488678945,1048448,0,[1048447, 34687, 18541, 5503, 487, 223]⟩,
      ⟨189625242307211068497952881152811475647615467520,189625917111635545324863928318488720979637766945,2373248,0,[2373247, 34687, 8191, 5503, 487, 223]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch111 (replay_cons branch122 (replay_cons branch123 (replay_cons branch124 (replay_cons branch125 rfl)))))
  have branch126 : replayAt 45 ⟨500308158081882843813694414167001226280960,500322269366204651741808069067028817647505,217202,0,[217201, 18541, 8191, 5503, 271]⟩ = true := by decide +kernel
  have branch127 : replayAt 45 ⟨607997806458252245172695902418194315345920,608015450969460621457569096157243555529265,263954,0,[263953, 18541, 8191, 5503, 223]⟩ = true := by decide +kernel
  have branch128 : replayAt 45 ⟨603754900650815719734141814007886784757760,603772405955061291028572864725429396837055,262112,0,[262111, 18541, 5503, 487, 271, 223]⟩ = true := by decide +kernel
  have branch108 : replayAt 46 ⟨2303423348228298283688430190177812480,2303498922040895998369289593818761505,18542,0,[18541, 8191, 5503, 487, 271, 223]⟩ = true := by
    apply replay_of_children (ch := [⟨301914305098979512639609921886986237378560,301921907210822279402261156351418889221855,131072,0,[131071, 18541, 8191, 5503, 487, 271, 223]⟩,
      ⟨79901149103343210864584266436887959306240,79901467108832559495435548140791380323935,34688,0,[34687, 18541, 8191, 5503, 487, 223]⟩,
      ⟨500308158081882843813694414167001226280960,500322269366204651741808069067028817647505,217202,0,[217201, 18541, 8191, 5503, 271]⟩,
      ⟨607997806458252245172695902418194315345920,608015450969460621457569096157243555529265,263954,0,[263953, 18541, 8191, 5503, 223]⟩,
      ⟨603754900650815719734141814007886784757760,603772405955061291028572864725429396837055,262112,0,[262111, 18541, 5503, 487, 271, 223]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch109 (replay_cons branch110 (replay_cons branch126 (replay_cons branch127 (replay_cons branch128 rfl)))))
  have branch129 : replayAt 46 ⟨9213693392913193134753720760711249920,9214368402513733537082956760949036435,74168,0,[74167, 8191, 5503, 487, 271, 223]⟩ = true := by decide +kernel
  have branch130 : replayAt 46 ⟨4309197988531075982341940806649118720,4309447554545739684776201291235175035,34688,0,[34687, 8191, 5503, 487, 223, 127, 73]⟩ = true := by decide +kernel
  have branch133 : replayAt 44 ⟨133038080867003510028262854709438766192850370560,133039814985205255800030573006595915143088657755,524288,0,[524287, 131071, 15583, 8191, 5503, 271, 223, 127, 73]⟩ = true := by decide +kernel
  have branch135 : replayAt 43 ⟨19889725241940492763265409830479933300895901800202240,19889851459733141357871970756205109101637183600345765,524288,0,[524287, 149503, 131071, 15583, 8191, 5503, 271, 223, 127]⟩ = true := by decide +kernel
  have branch136 : replayAt 43 ⟨53026394145250753490004321623747429905942645057781760,53026793848041350248090232479851702413017090613352795,1397762,0,[1397761, 149503, 131071, 15583, 8191, 271, 223]⟩ = true := by decide +kernel
  have branch139 : replayAt 41 ⟨7287002482448775511420181020380331427761455670957332327101890560,7287015710258459608299491507327464694844369240781449691575600315,1397762,0,[1397761, 524287, 262111, 149503, 131071, 15583, 271, 223]⟩ = true := by decide +kernel
  have branch140 : replayAt 41 ⟨12795287823512416842887404468856802428274052083649489046800957440,12795314991095485551288774753065486672435591398895677366640351355,2454338,0,[2454337, 524287, 262111, 149503, 131071, 15583, 271, 127]⟩ = true := by decide +kernel
  have branch141 : replayAt 41 ⟨10398644432708791915713095038779919752981742067839587880921989120,10398665535125718545076845504217122678358145854802943799519087045,1994624,0,[1994623, 524287, 262111, 149503, 131071, 5503, 271, 223, 127]⟩ = true := by decide +kernel
  have branch142 : replayAt 41 ⟨21866147796309665423609559773919060224973848337512074426303119360,21866197919445069392951954263947751205756626075489051260790996965,4194272,0,[4194271, 524287, 262111, 149503, 15583, 5503, 271, 223, 127]⟩ = true := by decide +kernel
  have branch146 : replayAt 38 ⟨63924248910913363290399978731389615865489156493561160625092170635252572937854648320,63924256697804690791749099656667451611780096498891389251282009814753358624755692335,4194272,0,[4194271, 1994623, 1397761, 1048573, 262111, 149503, 271, 223]⟩ = true := by decide +kernel
  have branch148 : replayAt 37 ⟨91495939870557665763708496426640818576072328912105164897372197390674770330253683703792271360,91495940058500031680815328552695569787659329865558873937977785423030536664086359073430364495,2147483648,0,[2147483647, 2795521, 1994623, 1048573, 262111, 149503, 131071, 271, 223]⟩ = true := by decide +kernel
  have branch149 : replayAt 37 ⟨24214257524337038498012697784784826009878516733574706725769399895383655038572996370827837440,24214257542745217085511275644849705042310238866636337198225920175147724717486230580818534735,568328192,0,[568328191, 2795521, 1994623, 1048573, 262111, 149503, 131071, 223]⟩ = true := by decide +kernel
  have branch150 : replayAt 37 ⟨193712582273704832334779193807954829708299991869285301834309143901845156833544995564012175360,193712582719209357774078080462786143290255119097958708127958398788068005715730115536853676495,4546590848,0,[4546590847, 2795521, 1994623, 1048573, 262111, 149503, 223]⟩ = true := by decide +kernel
  have branch151 : replayAt 37 ⟨45454481276249291645613187985176955950349788812164369796013226281241553903766175715227074560,45454481348177892834164045117065167417207635026246296077063960556843795283680195921750154095,1066853408,0,[1066853407, 2795521, 1994623, 1048573, 262111, 131071, 271]⟩ = true := by decide +kernel
  have branch152 : replayAt 37 ⟨91495678098573935759400471900531809860961809295990799972469575056583419751648994333588193280,91495678286515642072006052749451873300698013610691628379054339550795850865048344724075858255,2147477504,0,[2147477503, 2795521, 1994623, 262111, 149503, 131071, 271, 223]⟩ = true := by decide +kernel
  have branch153 : replayAt 37 ⟨318805253374718557411661019278415524984288804265717943654073675587782853197151964631096360960,318805254135427512889882806446100160673796040022421397485673950445845769590899568509100773295,7482616928,0,[7482616927, 2795521, 1994623, 262111, 149503, 131071, 271]⟩ = true := by decide +kernel
  have branch154 : replayAt 37 ⟨174045473167830794294934780376430119963322750960969868014422630763988382740441888189610721280,174045473563778780077130605649139036551778985996578634887710148758962577502873413667618642255,4084987904,0,[4084987903, 2795521, 1048573, 262111, 149503, 131071, 271, 223]⟩ = true := by decide +kernel
  have branch155 : replayAt 37 ⟨151609923892290105967853343843530924811800677594907345965688463517068005277806801040168714240,151609924231705726905937498512936704385151507274823465973006491891686726406723995394703410135,3558407432,0,[3558407431, 2795521, 1048573, 262111, 149503, 131071, 271]⟩ = true := by decide +kernel
  have branch156 : replayAt 37 ⟨243929692576295124391010417594050758158302586548516409567896673795486950519944294091519426560,243929693148335085454254694405815374666534282885656518444360875764091603485412203442731510095,5725227008,0,[5725227007, 1994623, 1048573, 262111, 149503, 131071, 271, 223]⟩ = true := by decide +kernel
  have branch147 : replayAt 38 ⟨42606117143555388675866879721470558352802101947416162536187189347424903106993848320,42606117250912892134733600862058424693400857299081856029601600697558437176814673585,2795522,0,[2795521, 1994623, 1048573, 262111, 149503, 131071, 271, 223]⟩ = true := by
    apply replay_of_children (ch := [⟨91495939870557665763708496426640818576072328912105164897372197390674770330253683703792271360,91495940058500031680815328552695569787659329865558873937977785423030536664086359073430364495,2147483648,0,[2147483647, 2795521, 1994623, 1048573, 262111, 149503, 131071, 271, 223]⟩,
      ⟨24214257524337038498012697784784826009878516733574706725769399895383655038572996370827837440,24214257542745217085511275644849705042310238866636337198225920175147724717486230580818534735,568328192,0,[568328191, 2795521, 1994623, 1048573, 262111, 149503, 131071, 223]⟩,
      ⟨193712582273704832334779193807954829708299991869285301834309143901845156833544995564012175360,193712582719209357774078080462786143290255119097958708127958398788068005715730115536853676495,4546590848,0,[4546590847, 2795521, 1994623, 1048573, 262111, 149503, 223]⟩,
      ⟨45454481276249291645613187985176955950349788812164369796013226281241553903766175715227074560,45454481348177892834164045117065167417207635026246296077063960556843795283680195921750154095,1066853408,0,[1066853407, 2795521, 1994623, 1048573, 262111, 131071, 271]⟩,
      ⟨91495678098573935759400471900531809860961809295990799972469575056583419751648994333588193280,91495678286515642072006052749451873300698013610691628379054339550795850865048344724075858255,2147477504,0,[2147477503, 2795521, 1994623, 262111, 149503, 131071, 271, 223]⟩,
      ⟨318805253374718557411661019278415524984288804265717943654073675587782853197151964631096360960,318805254135427512889882806446100160673796040022421397485673950445845769590899568509100773295,7482616928,0,[7482616927, 2795521, 1994623, 262111, 149503, 131071, 271]⟩,
      ⟨174045473167830794294934780376430119963322750960969868014422630763988382740441888189610721280,174045473563778780077130605649139036551778985996578634887710148758962577502873413667618642255,4084987904,0,[4084987903, 2795521, 1048573, 262111, 149503, 131071, 271, 223]⟩,
      ⟨151609923892290105967853343843530924811800677594907345965688463517068005277806801040168714240,151609924231705726905937498512936704385151507274823465973006491891686726406723995394703410135,3558407432,0,[3558407431, 2795521, 1048573, 262111, 149503, 131071, 271]⟩,
      ⟨243929692576295124391010417594050758158302586548516409567896673795486950519944294091519426560,243929693148335085454254694405815374666534282885656518444360875764091603485412203442731510095,5725227008,0,[5725227007, 1994623, 1048573, 262111, 149503, 131071, 271, 223]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch148 (replay_cons branch149 (replay_cons branch150 (replay_cons branch151 (replay_cons branch152 (replay_cons branch153 (replay_cons branch154 (replay_cons branch155 (replay_cons branch156 rfl)))))))))
  have branch157 : replayAt 38 ⟨681697874296886218813870075543528933644833631158658600578995029558798449711901573120,681698104627361736802372005380053235941887372326748836522239248484357163139184353135,44728352,0,[44728351, 1994623, 1048573, 262111, 149503, 131071, 271, 223]⟩ = true := by decide +kernel
  have branch145 : replayAt 39 ⟨15240844873893100707441000185822382493431316923070597382595160884952757698560,15240850364176442292772474562723164910369429276003240909154894811220676638385,1994624,0,[1994623, 1397761, 1048573, 262111, 149503, 131071, 271, 223]⟩ = true := by
    apply replay_of_children (ch := [⟨63924248910913363290399978731389615865489156493561160625092170635252572937854648320,63924256697804690791749099656667451611780096498891389251282009814753358624755692335,4194272,0,[4194271, 1994623, 1397761, 1048573, 262111, 149503, 271, 223]⟩,
      ⟨42606117143555388675866879721470558352802101947416162536187189347424903106993848320,42606117250912892134733600862058424693400857299081856029601600697558437176814673585,2795522,0,[2795521, 1994623, 1048573, 262111, 149503, 131071, 271, 223]⟩,
      ⟨681697874296886218813870075543528933644833631158658600578995029558798449711901573120,681698104627361736802372005380053235941887372326748836522239248484357163139184353135,44728352,0,[44728351, 1994623, 1048573, 262111, 149503, 131071, 271, 223]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch146 (replay_cons branch147 (replay_cons branch157 rfl)))
  have branch158 : replayAt 39 ⟨32048270205769790842985935560481381887257526477953318833570723422185120071680,32048290177043326378844072116218178378460539409648534711212098634555682264145,4194272,0,[4194271, 1397761, 1048573, 262111, 149503, 15583, 271, 223]⟩ = true := by decide +kernel
  have branch159 : replayAt 39 ⟨21360475530002340629545658591027962339168736537520937548223218685539180871680,21360486292854786159957847102965535188053510512553929253599101533251364882895,2795522,0,[2795521, 1048573, 262111, 149503, 131071, 15583, 271, 223]⟩ = true := by decide +kernel
  have branch144 : replayAt 40 ⟨7640961341031242333111904893264285646533540618718413787558537792061440,7640967924352843766853422708312881637467044787913927047444501949100495,1397762,0,[1397761, 1048573, 262111, 149503, 131071, 15583, 271, 223]⟩ = true := by
    apply replay_of_children (ch := [⟨15240844873893100707441000185822382493431316923070597382595160884952757698560,15240850364176442292772474562723164910369429276003240909154894811220676638385,1994624,0,[1994623, 1397761, 1048573, 262111, 149503, 131071, 271, 223]⟩,
      ⟨32048270205769790842985935560481381887257526477953318833570723422185120071680,32048290177043326378844072116218178378460539409648534711212098634555682264145,4194272,0,[4194271, 1397761, 1048573, 262111, 149503, 15583, 271, 223]⟩,
      ⟨21360475530002340629545658591027962339168736537520937548223218685539180871680,21360486292854786159957847102965535188053510512553929253599101533251364882895,2795522,0,[2795521, 1048573, 262111, 149503, 131071, 15583, 271, 223]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch145 (replay_cons branch158 (replay_cons branch159 rfl)))
  have branch160 : replayAt 40 ⟨13416806134251708978613817253527052749425035889560679327760267146690560,13416821826157966570971524409146136556575805379914237103370173141366415,2454338,0,[2454337, 1048573, 262111, 149503, 131071, 15583, 271, 127]⟩ = true := by decide +kernel
  have branch161 : replayAt 40 ⟨53667224537006835914455269014108210997700143558242717311041068586762240,53667303704362416112169545636827881774114980755416397805602194262469545,9817352,0,[9817351, 1048573, 262111, 149503, 131071, 15583, 271, 127]⟩ = true := by decide +kernel
  have branch162 : replayAt 40 ⟨10903748187383188774226942917193615575063077207042828022649893819514880,10903759916163380071966863120893460978214036073408287188693127660036785,1994624,0,[1994623, 1048573, 262111, 149503, 131071, 5503, 271, 223, 127]⟩ = true := by decide +kernel
  have branch163 : replayAt 40 ⟨22928274059367611111895970530377404656341728046658385929486367079792640,22928304750986274748575809538410485325073842673853780947681398060580945,4194272,0,[4194271, 1048573, 262111, 149503, 15583, 5503, 271, 223, 127]⟩ = true := by decide +kernel
  have branch143 : replayAt 41 ⟨5466568229091392048941024933618373976781126270937694534232965120,5466576849942761149333414445182603919745253149797373833899001295,1048574,0,[1048573, 262111, 149503, 131071, 15583, 5503, 271, 223, 127]⟩ = true := by
    apply replay_of_children (ch := [⟨7640961341031242333111904893264285646533540618718413787558537792061440,7640967924352843766853422708312881637467044787913927047444501949100495,1397762,0,[1397761, 1048573, 262111, 149503, 131071, 15583, 271, 223]⟩,
      ⟨13416806134251708978613817253527052749425035889560679327760267146690560,13416821826157966570971524409146136556575805379914237103370173141366415,2454338,0,[2454337, 1048573, 262111, 149503, 131071, 15583, 271, 127]⟩,
      ⟨53667224537006835914455269014108210997700143558242717311041068586762240,53667303704362416112169545636827881774114980755416397805602194262469545,9817352,0,[9817351, 1048573, 262111, 149503, 131071, 15583, 271, 127]⟩,
      ⟨10903748187383188774226942917193615575063077207042828022649893819514880,10903759916163380071966863120893460978214036073408287188693127660036785,1994624,0,[1994623, 1048573, 262111, 149503, 131071, 5503, 271, 223, 127]⟩,
      ⟨22928274059367611111895970530377404656341728046658385929486367079792640,22928304750986274748575809538410485325073842673853780947681398060580945,4194272,0,[4194271, 1048573, 262111, 149503, 15583, 5503, 271, 223, 127]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch144 (replay_cons branch160 (replay_cons branch161 (replay_cons branch162 (replay_cons branch163 rfl)))))
  have branch138 : replayAt 42 ⟨5213335662615506439165023101486756277364426612654609530880,5213348855962113414453180126879677351739223830670228809915,524288,0,[524287, 262111, 149503, 131071, 15583, 5503, 271, 223, 127]⟩ = true := by
    apply replay_of_children (ch := [⟨7287002482448775511420181020380331427761455670957332327101890560,7287015710258459608299491507327464694844369240781449691575600315,1397762,0,[1397761, 524287, 262111, 149503, 131071, 15583, 271, 223]⟩,
      ⟨12795287823512416842887404468856802428274052083649489046800957440,12795314991095485551288774753065486672435591398895677366640351355,2454338,0,[2454337, 524287, 262111, 149503, 131071, 15583, 271, 127]⟩,
      ⟨10398644432708791915713095038779919752981742067839587880921989120,10398665535125718545076845504217122678358145854802943799519087045,1994624,0,[1994623, 524287, 262111, 149503, 131071, 5503, 271, 223, 127]⟩,
      ⟨21866147796309665423609559773919060224973848337512074426303119360,21866197919445069392951954263947751205756626075489051260790996965,4194272,0,[4194271, 524287, 262111, 149503, 15583, 5503, 271, 223, 127]⟩,
      ⟨5466568229091392048941024933618373976781126270937694534232965120,5466576849942761149333414445182603919745253149797373833899001295,1048574,0,[1048573, 262111, 149503, 131071, 15583, 5503, 271, 223, 127]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch139 (replay_cons branch140 (replay_cons branch141 (replay_cons branch142 (replay_cons branch143 rfl)))))
  have branch164 : replayAt 42 ⟨13898854222199965498772012749443686347506438581385292677120,13898905962303966354877178925526409571178322637756514450245,1397762,0,[1397761, 262111, 149503, 131071, 15583, 271, 223]⟩ = true := by decide +kernel
  have branch165 : replayAt 42 ⟨24405074736618837056898888528550724846408943335818269818880,24405173103844813148692938701637627239347135059415315212165,2454338,0,[2454337, 262111, 149503, 131071, 15583, 271, 127]⟩ = true := by decide +kernel
  have branch166 : replayAt 42 ⟨19833840241830428916383924558219756608928188453368354570240,19833918321693497159145364092981749839988681494683148351035,1994624,0,[1994623, 262111, 149503, 131071, 5503, 271, 223, 127]⟩ = true := by decide +kernel
  have branch167 : replayAt 42 ⟨41706367104167300078600997493589516115138718295120381214720,41706542255377435246252442391186032088830404102121645703195,4194272,0,[4194271, 262111, 149503, 15583, 5503, 271, 223, 127]⟩ = true := by decide +kernel
  have branch170 : replayAt 40 ⟨6707571373417326182212120945473050682554680131394902447092091511111680,6707572819947066531182152789826742488910858158720490884817571627669455,2454338,0,[2454337, 524287, 524221, 149503, 131071, 15583, 271, 127]⟩ = true := by decide +kernel
  have branch171 : replayAt 40 ⟨26830285493669304728848483781892202730218720525579609788368366044446720,26830299478629117988673779873488587834617455653144930752604337398031465,9817352,0,[9817351, 524287, 524221, 149503, 131071, 15583, 271, 127]⟩ = true := by decide +kernel
  have branch173 : replayAt 39 ⟨637333507692127025568146193883857431655986567962428435175377048249887474319360,637333579836550754642736339305045373910951167918645790838454367856936490798735,116916224,0,[116916223, 1994623, 524287, 524221, 149503, 131071, 5503, 271, 127]⟩ = true := by decide +kernel
  have branch175 : replayAt 38 ⟨30414839851419808988195481754864546495205897492088097182294306302613902047668087029760,30414840402853034495195429415258449820769864102860153783721339911155063901948853184745,568328192,0,[568328191, 9817351, 1994623, 524287, 524221, 149503, 131071, 127]⟩ = true := by decide +kernel
  have branch177 : replayAt 37 ⟨7712457319052594978395012192033167392196085349549684156815074621219451781983147977436173434880,7712457353936122003726194442928806152934738764581582877181035852841487253704674839771765851415,2147483648,0,[2147483647, 67108351, 9817351, 1994623, 524287, 524221, 149503, 271, 127]⟩ = true := by decide +kernel
  have branch178 : replayAt 37 ⟨2041089778772708241352586234415027698520643681374965240719614474951632258708430763559768555520,2041089785363642840318682690794888806288111130437039304031949764948102843759413223569335305495,568328192,0,[568328191, 67108351, 9817351, 1994623, 524287, 524221, 149503, 127]⟩ = true := by decide +kernel
  have branch179 : replayAt 37 ⟨7651225853083818253956584396401301302389232149263295415832980194573191457101396510253923696640,7651225887661881579744508231252851792468456042613228463169132748697772976425250756455620310135,2130434144,0,[2130434143, 67108351, 9817351, 1994623, 524287, 149503, 271]⟩ = true := by decide +kernel
  have branch180 : replayAt 37 ⟨916924760049619922255944872111664560039301654587676504964766179692781363233004365455965552640,916924761032463973604352759004300591917332872353644791257423340059758608003790652656073642135,255311744,0,[255311743, 67108351, 9817351, 524287, 524221, 149503, 271, 127]⟩ = true := by decide +kernel
  have branch181 : replayAt 37 ⟨4513019357541698954328373154310524936374642294793542701398887017232382665354254232611119431680,4513019376464279418611799987809380968433588820176633197081831105658661761538923924288943781015,1256620928,0,[1256620927, 67108351, 1994623, 524287, 524221, 149503, 271, 127]⟩ = true := by decide +kernel
  have branch182 : replayAt 37 ⟨8955522787621808862495365478084947920618430803730936298088416424820509351562348242837690122240,8955522828706581779885530889146799306317826654699093089113032709671194060085107102095666954585,2493607154,0,[2493607153, 67108351, 1994623, 524287, 524221, 149503, 271]⟩ = true := by decide +kernel
  have branch183 : replayAt 37 ⟨1928099590687083196904398109138910476108079986510939509923327974125694551366942266206170644480,1928099596714346808761950080095921628057932717715376898643296574200888962125646259788028337615,536866808,0,[536866807, 9817351, 1994623, 524287, 524221, 149503, 271, 127]⟩ = true := by decide +kernel
  have branch176 : replayAt 38 ⟨3591392803496026889604987666026301398964638518891150204844341902630148353978594754560,3591392821412307594501647184337700408544595899584786396830259938571484383324235315945,67108352,0,[67108351, 9817351, 1994623, 524287, 524221, 149503, 271, 127]⟩ = true := by
    apply replay_of_children (ch := [⟨7712457319052594978395012192033167392196085349549684156815074621219451781983147977436173434880,7712457353936122003726194442928806152934738764581582877181035852841487253704674839771765851415,2147483648,0,[2147483647, 67108351, 9817351, 1994623, 524287, 524221, 149503, 271, 127]⟩,
      ⟨2041089778772708241352586234415027698520643681374965240719614474951632258708430763559768555520,2041089785363642840318682690794888806288111130437039304031949764948102843759413223569335305495,568328192,0,[568328191, 67108351, 9817351, 1994623, 524287, 524221, 149503, 127]⟩,
      ⟨7651225853083818253956584396401301302389232149263295415832980194573191457101396510253923696640,7651225887661881579744508231252851792468456042613228463169132748697772976425250756455620310135,2130434144,0,[2130434143, 67108351, 9817351, 1994623, 524287, 149503, 271]⟩,
      ⟨916924760049619922255944872111664560039301654587676504964766179692781363233004365455965552640,916924761032463973604352759004300591917332872353644791257423340059758608003790652656073642135,255311744,0,[255311743, 67108351, 9817351, 524287, 524221, 149503, 271, 127]⟩,
      ⟨4513019357541698954328373154310524936374642294793542701398887017232382665354254232611119431680,4513019376464279418611799987809380968433588820176633197081831105658661761538923924288943781015,1256620928,0,[1256620927, 67108351, 1994623, 524287, 524221, 149503, 271, 127]⟩,
      ⟨8955522787621808862495365478084947920618430803730936298088416424820509351562348242837690122240,8955522828706581779885530889146799306317826654699093089113032709671194060085107102095666954585,2493607154,0,[2493607153, 67108351, 1994623, 524287, 524221, 149503, 271]⟩,
      ⟨1928099590687083196904398109138910476108079986510939509923327974125694551366942266206170644480,1928099596714346808761950080095921628057932717715376898643296574200888962125646259788028337615,536866808,0,[536866807, 9817351, 1994623, 524287, 524221, 149503, 271, 127]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch177 (replay_cons branch178 (replay_cons branch179 (replay_cons branch180 (replay_cons branch181 (replay_cons branch182 (replay_cons branch183 rfl)))))))
  have branch184 : replayAt 38 ⟨8128865722613536571511103455058366211380081545283963568946547008462042257790798397440,8128865830779913940148591054523045387120309300454103100096931071835347783538903221665,151895048,0,[151895047, 9817351, 1994623, 524287, 524221, 131071, 271]⟩ = true := by decide +kernel
  have branch185 : replayAt 38 ⟨13663347895201180357639312497372377137786093370131880231014556574013043312895008440320,13663348113448115773316390370019680440625532168919555052953444498431478490714078977385,255311744,0,[255311743, 9817351, 524287, 524221, 149503, 131071, 271, 127]⟩ = true := by decide +kernel
  have branch174 : replayAt 39 ⟨53516331372524643275474678114972952978559785209613703594514463753038494433280,53516332436961647209922460832597427532448173247242901212551921273873714812695,9817352,0,[9817351, 1994623, 524287, 524221, 149503, 131071, 271, 127]⟩ = true := by
    apply replay_of_children (ch := [⟨30414839851419808988195481754864546495205897492088097182294306302613902047668087029760,30414840402853034495195429415258449820769864102860153783721339911155063901948853184745,568328192,0,[568328191, 9817351, 1994623, 524287, 524221, 149503, 131071, 127]⟩,
      ⟨3591392803496026889604987666026301398964638518891150204844341902630148353978594754560,3591392821412307594501647184337700408544595899584786396830259938571484383324235315945,67108352,0,[67108351, 9817351, 1994623, 524287, 524221, 149503, 271, 127]⟩,
      ⟨8128865722613536571511103455058366211380081545283963568946547008462042257790798397440,8128865830779913940148591054523045387120309300454103100096931071835347783538903221665,151895048,0,[151895047, 9817351, 1994623, 524287, 524221, 131071, 271]⟩,
      ⟨13663347895201180357639312497372377137786093370131880231014556574013043312895008440320,13663348113448115773316390370019680440625532168919555052953444498431478490714078977385,255311744,0,[255311743, 9817351, 524287, 524221, 149503, 131071, 271, 127]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch175 (replay_cons branch176 (replay_cons branch184 (replay_cons branch185 rfl))))
  have branch186 : replayAt 39 ⟨214065325490098573101898712459891811914239140838454814378057855012153977733120,214065346101443125307107747586576791328405495703728339302169689678580848701615,39269408,0,[39269407, 1994623, 524287, 524221, 149503, 131071, 271, 127]⟩ = true := by decide +kernel
  have branch187 : replayAt 39 ⟨365820926406227146546745768719131329809162238339946474858428413550838184673280,365820965493879926927502865522247336225891882605072019614075114414416310807695,67108352,0,[67108351, 1994623, 524287, 524221, 149503, 5503, 271, 223, 127]⟩ = true := by decide +kernel
  have branch188 : replayAt 39 ⟨181481475209339248482174658700506558147514079176457821511798470784986130677760,181481491853586326764429273587145965660734056930115651990442083334211616899185,33292034,0,[33292033, 1994623, 524287, 524221, 149503, 5503, 271, 223]⟩ = true := by decide +kernel
  have branch189 : replayAt 39 ⟨828010009482550546370457477236057769078676362555194472903339618306651555102720,828010104841918552178545012246485369334386567257715762642787353924225362171415,151895048,0,[151895047, 1994623, 524287, 524221, 131071, 5503, 271, 223]⟩ = true := by decide +kernel
  have branch190 : replayAt 39 ⟨91455754916582239769644743518993144703851463354086486267033162205659670773760,91455760600160014572394176514501662112429456844794323753312424116584242765935,16777184,0,[16777183, 1994623, 524221, 149503, 131071, 5503, 271, 223, 127]⟩ = true := by decide +kernel
  have branch172 : replayAt 40 ⟨5451198181803468315638950107419287092747594790287004438112686980464640,5451198845489139301418729027066204267571585578150654001527695329816945,1994624,0,[1994623, 524287, 524221, 149503, 131071, 5503, 271, 223, 127]⟩ = true := by
    apply replay_of_children (ch := [⟨637333507692127025568146193883857431655986567962428435175377048249887474319360,637333579836550754642736339305045373910951167918645790838454367856936490798735,116916224,0,[116916223, 1994623, 524287, 524221, 149503, 131071, 5503, 271, 127]⟩,
      ⟨53516331372524643275474678114972952978559785209613703594514463753038494433280,53516332436961647209922460832597427532448173247242901212551921273873714812695,9817352,0,[9817351, 1994623, 524287, 524221, 149503, 131071, 271, 127]⟩,
      ⟨214065325490098573101898712459891811914239140838454814378057855012153977733120,214065346101443125307107747586576791328405495703728339302169689678580848701615,39269408,0,[39269407, 1994623, 524287, 524221, 149503, 131071, 271, 127]⟩,
      ⟨365820926406227146546745768719131329809162238339946474858428413550838184673280,365820965493879926927502865522247336225891882605072019614075114414416310807695,67108352,0,[67108351, 1994623, 524287, 524221, 149503, 5503, 271, 223, 127]⟩,
      ⟨181481475209339248482174658700506558147514079176457821511798470784986130677760,181481491853586326764429273587145965660734056930115651990442083334211616899185,33292034,0,[33292033, 1994623, 524287, 524221, 149503, 5503, 271, 223]⟩,
      ⟨828010009482550546370457477236057769078676362555194472903339618306651555102720,828010104841918552178545012246485369334386567257715762642787353924225362171415,151895048,0,[151895047, 1994623, 524287, 524221, 131071, 5503, 271, 223]⟩,
      ⟨91455754916582239769644743518993144703851463354086486267033162205659670773760,91455760600160014572394176514501662112429456844794323753312424116584242765935,16777184,0,[16777183, 1994623, 524221, 149503, 131071, 5503, 271, 223, 127]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch173 (replay_cons branch174 (replay_cons branch186 (replay_cons branch187 (replay_cons branch188 (replay_cons branch189 (replay_cons branch190 rfl)))))))
  have branch191 : replayAt 40 ⟨92329669204296244596134717444414175133412386760486137670533635731619840,92329724001814322444988431690023679764043228014448715471712484987840745,33783944,0,[33783943, 524287, 524221, 149503, 131071, 5503, 223, 127]⟩ = true := by decide +kernel
  have branch192 : replayAt 40 ⟨11462715730077045427695450643803397589256240723187254679905473837137920,11462720139529413722242666416200954084832944277918945940983117219989265,4194272,0,[4194271, 524287, 524221, 149503, 15583, 5503, 271, 223, 127]⟩ = true := by decide +kernel
  have branch193 : replayAt 40 ⟨90985306107486548082332639485189468364721410740298834021749698582282240,90985360067334191355674367330140064393488923435714745087388485610670095,33292034,0,[33292033, 524287, 524221, 149503, 15583, 5503, 271, 223]⟩ = true := by decide +kernel
  have branch194 : replayAt 40 ⟨45851125283051963562879391564020659885698489216056001665994775058186240,45851151119865766399161233232797206345474536714353701803956148162627345,16777184,0,[16777183, 524221, 149503, 131071, 15583, 5503, 271, 223, 127]⟩ = true := by decide +kernel
  have branch169 : replayAt 41 ⟨2732945247727626016551966740307590349232534447739024717496975360,2732946950621315056238060539292991341006087655737778016962451215,524288,0,[524287, 524221, 149503, 131071, 15583, 5503, 271, 223, 127]⟩ = true := by
    apply replay_of_children (ch := [⟨6707571373417326182212120945473050682554680131394902447092091511111680,6707572819947066531182152789826742488910858158720490884817571627669455,2454338,0,[2454337, 524287, 524221, 149503, 131071, 15583, 271, 127]⟩,
      ⟨26830285493669304728848483781892202730218720525579609788368366044446720,26830299478629117988673779873488587834617455653144930752604337398031465,9817352,0,[9817351, 524287, 524221, 149503, 131071, 15583, 271, 127]⟩,
      ⟨5451198181803468315638950107419287092747594790287004438112686980464640,5451198845489139301418729027066204267571585578150654001527695329816945,1994624,0,[1994623, 524287, 524221, 149503, 131071, 5503, 271, 223, 127]⟩,
      ⟨92329669204296244596134717444414175133412386760486137670533635731619840,92329724001814322444988431690023679764043228014448715471712484987840745,33783944,0,[33783943, 524287, 524221, 149503, 131071, 5503, 223, 127]⟩,
      ⟨11462715730077045427695450643803397589256240723187254679905473837137920,11462720139529413722242666416200954084832944277918945940983117219989265,4194272,0,[4194271, 524287, 524221, 149503, 15583, 5503, 271, 223, 127]⟩,
      ⟨90985306107486548082332639485189468364721410740298834021749698582282240,90985360067334191355674367330140064393488923435714745087388485610670095,33292034,0,[33292033, 524287, 524221, 149503, 15583, 5503, 271, 223]⟩,
      ⟨45851125283051963562879391564020659885698489216056001665994775058186240,45851151119865766399161233232797206345474536714353701803956148162627345,16777184,0,[16777183, 524221, 149503, 131071, 15583, 5503, 271, 223, 127]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch170 (replay_cons branch171 (replay_cons branch172 (replay_cons branch191 (replay_cons branch192 (replay_cons branch193 (replay_cons branch194 rfl)))))))
  have branch195 : replayAt 41 ⟨7286085158070110313697262067538868144462520246010960897785200640,7286098382464947546520069613518379951812671471487357761621884145,1397762,0,[1397761, 524221, 149503, 131071, 15583, 271, 223]⟩ = true := by decide +kernel
  have branch196 : replayAt 41 ⟨12793677088579799999641649142213918080434189093389325040992911360,12793704249670631793620961019111178589037794487981755955836348465,2454338,0,[2454337, 524221, 149503, 131071, 15583, 271, 127]⟩ = true := by decide +kernel
  have branch197 : replayAt 41 ⟨10397335399252831107404613699759077249045552807401665569520353280,10397356496516486774264341910186985882868706601824294711727918735,1994624,0,[1994623, 524221, 149503, 131071, 5503, 271, 223, 127]⟩ = true := by decide +kernel
  have branch198 : replayAt 41 ⟨21863395176080790381804372108084483316910249182104596481142947840,21863445287656214482225701602749932927638763268818311232174586095,4194272,0,[4194271, 524221, 149503, 15583, 5503, 271, 223, 127]⟩ = true := by decide +kernel
  have branch168 : replayAt 42 ⟨5212679381804706605056699257483654688324993987539338526720,5212692572238707151308463759912016397519083356516141000945,524222,0,[524221, 149503, 131071, 15583, 5503, 271, 223, 127]⟩ = true := by
    apply replay_of_children (ch := [⟨2732945247727626016551966740307590349232534447739024717496975360,2732946950621315056238060539292991341006087655737778016962451215,524288,0,[524287, 524221, 149503, 131071, 15583, 5503, 271, 223, 127]⟩,
      ⟨7286085158070110313697262067538868144462520246010960897785200640,7286098382464947546520069613518379951812671471487357761621884145,1397762,0,[1397761, 524221, 149503, 131071, 15583, 271, 223]⟩,
      ⟨12793677088579799999641649142213918080434189093389325040992911360,12793704249670631793620961019111178589037794487981755955836348465,2454338,0,[2454337, 524221, 149503, 131071, 15583, 271, 127]⟩,
      ⟨10397335399252831107404613699759077249045552807401665569520353280,10397356496516486774264341910186985882868706601824294711727918735,1994624,0,[1994623, 524221, 149503, 131071, 5503, 271, 223, 127]⟩,
      ⟨21863395176080790381804372108084483316910249182104596481142947840,21863445287656214482225701602749932927638763268818311232174586095,4194272,0,[4194271, 524221, 149503, 15583, 5503, 271, 223, 127]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch169 (replay_cons branch195 (replay_cons branch196 (replay_cons branch197 (replay_cons branch198 rfl)))))
  have branch137 : replayAt 43 ⟨9943648648482334974603697016690743021706441140469760,9943692778882774919944954055469003335461729607391045,262112,0,[262111, 149503, 131071, 15583, 5503, 271, 223, 127]⟩ = true := by
    apply replay_of_children (ch := [⟨5213335662615506439165023101486756277364426612654609530880,5213348855962113414453180126879677351739223830670228809915,524288,0,[524287, 262111, 149503, 131071, 15583, 5503, 271, 223, 127]⟩,
      ⟨13898854222199965498772012749443686347506438581385292677120,13898905962303966354877178925526409571178322637756514450245,1397762,0,[1397761, 262111, 149503, 131071, 15583, 271, 223]⟩,
      ⟨24405074736618837056898888528550724846408943335818269818880,24405173103844813148692938701637627239347135059415315212165,2454338,0,[2454337, 262111, 149503, 131071, 15583, 271, 127]⟩,
      ⟨19833840241830428916383924558219756608928188453368354570240,19833918321693497159145364092981749839988681494683148351035,1994624,0,[1994623, 262111, 149503, 131071, 5503, 271, 223, 127]⟩,
      ⟨41706367104167300078600997493589516115138718295120381214720,41706542255377435246252442391186032088830404102121645703195,4194272,0,[4194271, 262111, 149503, 15583, 5503, 271, 223, 127]⟩,
      ⟨5212679381804706605056699257483654688324993987539338526720,5212692572238707151308463759912016397519083356516141000945,524222,0,[524221, 149503, 131071, 15583, 5503, 271, 223, 127]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch138 (replay_cons branch164 (replay_cons branch165 (replay_cons branch166 (replay_cons branch167 (replay_cons branch168 rfl))))))
  have branch199 : replayAt 43 ⟨39774594593929339898414788066762972086825764561879040,39774884926391142365225142190119110377110628785820965,1048448,0,[1048447, 149503, 131071, 15583, 5503, 271, 223, 127]⟩ = true := by decide +kernel
  have branch200 : replayAt 43 ⟨75669333116493822932120332370207226715786337341931520,75669919696973790337472918316979256269247309325755685,1994624,0,[1994623, 149503, 131071, 8191, 5503, 271, 223, 127]⟩ = true := by decide +kernel
  have branch134 : replayAt 44 ⟨37936640247231469656496829663238398172179988480,37936953347561815108656081032345087903452085595,149504,0,[149503, 131071, 15583, 8191, 5503, 271, 223, 127]⟩ = true := by
    apply replay_of_children (ch := [⟨19889725241940492763265409830479933300895901800202240,19889851459733141357871970756205109101637183600345765,524288,0,[524287, 149503, 131071, 15583, 8191, 5503, 271, 223, 127]⟩,
      ⟨53026394145250753490004321623747429905942645057781760,53026793848041350248090232479851702413017090613352795,1397762,0,[1397761, 149503, 131071, 15583, 8191, 271, 223]⟩,
      ⟨9943648648482334974603697016690743021706441140469760,9943692778882774919944954055469003335461729607391045,262112,0,[262111, 149503, 131071, 15583, 5503, 271, 223, 127]⟩,
      ⟨39774594593929339898414788066762972086825764561879040,39774884926391142365225142190119110377110628785820965,1048448,0,[1048447, 149503, 131071, 15583, 5503, 271, 223, 127]⟩,
      ⟨75669333116493822932120332370207226715786337341931520,75669919696973790337472918316979256269247309325755685,1994624,0,[1994623, 149503, 131071, 8191, 5503, 271, 223, 127]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch135 (replay_cons branch136 (replay_cons branch137 (replay_cons branch199 (replay_cons branch200 rfl)))))
  have branch201 : replayAt 44 ⟨66510920433448837319427553889466121452980797440,66511660494323023082780640224403545985443299515,262112,0,[262111, 131071, 15583, 5503, 271, 223, 127, 73]⟩ = true := by decide +kernel
  have branch202 : replayAt 44 ⟨266043681733795349277710215557864485811923189760,266047403238671748160405759015665975780490216155,1048448,0,[1048447, 131071, 15583, 5503, 271, 223, 127, 73]⟩ = true := by decide +kernel
  have branch132 : replayAt 45 ⟨253750001653677959496045789164426357637120,253753793218609761066039350597279572339365,131072,0,[131071, 15583, 8191, 5503, 271, 223, 127, 73]⟩ = true := by
    apply replay_of_children (ch := [⟨133038080867003510028262854709438766192850370560,133039814985205255800030573006595915143088657755,524288,0,[524287, 131071, 15583, 8191, 5503, 271, 223, 127, 73]⟩,
      ⟨37936640247231469656496829663238398172179988480,37936953347561815108656081032345087903452085595,149504,0,[149503, 131071, 15583, 8191, 5503, 271, 223, 127]⟩,
      ⟨66510920433448837319427553889466121452980797440,66511660494323023082780640224403545985443299515,262112,0,[262111, 131071, 15583, 5503, 271, 223, 127, 73]⟩,
      ⟨266043681733795349277710215557864485811923189760,266047403238671748160405759015665975780490216155,1048448,0,[1048447, 131071, 15583, 5503, 271, 223, 127, 73]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch133 (replay_cons branch134 (replay_cons branch201 (replay_cons branch202 rfl))))
  have branch203 : replayAt 45 ⟨1015000006614711837984183156657705430548480,1015020980882157424602166558633076081994405,524288,0,[524287, 15583, 8191, 5503, 271, 223, 127, 73]⟩ = true := by decide +kernel
  have branch204 : replayAt 45 ⟨289433595636226422550177228265673814179840,289438192640338557794295313473957533729445,149504,0,[149503, 15583, 8191, 5503, 271, 223, 127]⟩ = true := by decide +kernel
  have branch207 : replayAt 43 ⟨46190960524964523547933452039436237769629725968302080,46191009098460936625969251950600464360588351197062835,2454338,0,[2454337, 131071, 74167, 15583, 8191, 271]⟩ = true := by decide +kernel
  have branch208 : replayAt 43 ⟨184763842099858094191733808157744951078518903873208320,184764092854316491437767454757223404687655529869303205,9817352,0,[9817351, 131071, 74167, 15583, 8191, 271]⟩ = true := by decide +kernel
  have branch210 : replayAt 42 ⟨48428820180478004784783731923842844617092746932014379171840,48428824916254073622687584299851205057465775047506938167245,2454338,0,[2454337, 1048447, 131071, 74167, 15583, 271]⟩ = true := by decide +kernel
  have branch211 : replayAt 42 ⟨193715280721912019139134927695371378468370987728057516687360,193715358860829562498452974637846606974558377324881337372635,9817352,0,[9817351, 1048447, 131071, 74167, 15583, 271]⟩ = true := by decide +kernel
  have branch213 : replayAt 41 ⟨84520181949057060690916036475203187752235599527400170296133927567360,84520182237853794543828371244774391564705475255408882357821467548685,2147483648,0,[2147483647, 1994623, 1048447, 131071, 74167, 5503, 271, 223]⟩ = true := by decide +kernel
  have branch215 : replayAt 40 ⟨48035202194618635407302581833758280527864602237443393244893899644216667013120,48035202274229778775579648444019048161094722199701793075752489352909350478835,2147483648,0,[2147483647, 568328191, 1994623, 1048447, 131071, 74167, 5503, 223]⟩ = true := by decide +kernel
  have branch216 : replayAt 40 ⟨64535575604732995763277858357219682066611061062658933844397248472198319964160,64535575719374618489625853486831617351407923129832375783354765423217605321715,2885156864,0,[2885156863, 568328191, 1994623, 1048447, 131071, 74167, 223]⟩ = true := by decide +kernel
  have branch217 : replayAt 40 ⟨56216536561935383028167821928359332425211978972550555653517915661329005281280,56216536658915591783782645448980360931521620891829356035226362426782624058355,2513242112,0,[2513242111, 568328191, 1994623, 1048447, 131071, 74167]⟩ = true := by decide +kernel
  have branch218 : replayAt 40 ⟨13590342869446870163930551860291863982811485115602356517006095332766027612160,13590342875931187636106661977548073584341162195668871238210811038362277577715,607576064,0,[607576063, 568328191, 1994623, 1048447, 131071, 5503, 223]⟩ = true := by decide +kernel
  have branch219 : replayAt 40 ⟨47353850935728938227445516638204463565108768449676960988943113425106627461120,47353851013893565167464020937532347812207048405005522506888929840234234334835,2117022848,0,[2117022847, 568328191, 1994623, 1048447, 131071, 5503]⟩ = true := by decide +kernel
  have branch220 : replayAt 40 ⟨18258705276017120730495563204879425658547754538857365213155405912160998522880,18258705292412424387936438319597786029172854599023496664216128761852238579805,816282002,0,[816282001, 568328191, 1994623, 1048447, 131071, 223]⟩ = true := by decide +kernel
  have branch221 : replayAt 40 ⟨91373557192837530529041383442875330716448666103988698353109364309355145461760,91373557364456491686899916917882161847096168096188243021278793294937251068915,4084987904,0,[4084987903, 568328191, 1048447, 131071, 74167, 5503, 223]⟩ = true := by decide +kernel
  have branch222 : replayAt 40 ⟨79594934585948317609282142608442182616281455239021405206028860316352333742080,79594934732561129764220599140872046175812553030490912262011746080663409220955,3558407432,0,[3558407431, 568328191, 1048447, 131071, 74167, 5503]⟩ = true := by decide +kernel
  have branch214 : replayAt 41 ⟨22368134090033655710193599496855531133648288546802193506105756221440,22368134137521457352256917299831269989221353171823148730944673569805,568328192,0,[568328191, 1994623, 1048447, 131071, 74167, 5503, 223]⟩ = true := by
    apply replay_of_children (ch := [⟨48035202194618635407302581833758280527864602237443393244893899644216667013120,48035202274229778775579648444019048161094722199701793075752489352909350478835,2147483648,0,[2147483647, 568328191, 1994623, 1048447, 131071, 74167, 5503, 223]⟩,
      ⟨64535575604732995763277858357219682066611061062658933844397248472198319964160,64535575719374618489625853486831617351407923129832375783354765423217605321715,2885156864,0,[2885156863, 568328191, 1994623, 1048447, 131071, 74167, 223]⟩,
      ⟨56216536561935383028167821928359332425211978972550555653517915661329005281280,56216536658915591783782645448980360931521620891829356035226362426782624058355,2513242112,0,[2513242111, 568328191, 1994623, 1048447, 131071, 74167]⟩,
      ⟨13590342869446870163930551860291863982811485115602356517006095332766027612160,13590342875931187636106661977548073584341162195668871238210811038362277577715,607576064,0,[607576063, 568328191, 1994623, 1048447, 131071, 5503, 223]⟩,
      ⟨47353850935728938227445516638204463565108768449676960988943113425106627461120,47353851013893565167464020937532347812207048405005522506888929840234234334835,2117022848,0,[2117022847, 568328191, 1994623, 1048447, 131071, 5503]⟩,
      ⟨18258705276017120730495563204879425658547754538857365213155405912160998522880,18258705292412424387936438319597786029172854599023496664216128761852238579805,816282002,0,[816282001, 568328191, 1994623, 1048447, 131071, 223]⟩,
      ⟨91373557192837530529041383442875330716448666103988698353109364309355145461760,91373557364456491686899916917882161847096168096188243021278793294937251068915,4084987904,0,[4084987903, 568328191, 1048447, 131071, 74167, 5503, 223]⟩,
      ⟨79594934585948317609282142608442182616281455239021405206028860316352333742080,79594934732561129764220599140872046175812553030490912262011746080663409220955,3558407432,0,[3558407431, 568328191, 1048447, 131071, 74167, 5503]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch215 (replay_cons branch216 (replay_cons branch217 (replay_cons branch218 (replay_cons branch219 (replay_cons branch220 (replay_cons branch221 (replay_cons branch222 rfl))))))))
  have branch223 : replayAt 41 ⟨113553359683999268794460680840586704638806763720528109653228760596480,113553360085518999865389140069653200348472460571346839599858535652365,2885156864,0,[2885156863, 1994623, 1048447, 131071, 74167, 271, 223]⟩ = true := by decide +kernel
  have branch224 : replayAt 41 ⟨98915621912233738051424733700979824743960579334678783018242240675840,98915622256921602862706920426159822382489593749238027918320107451405,2513242112,0,[2513242111, 1994623, 1048447, 131071, 74167, 271]⟩ = true := by decide +kernel
  have branch225 : replayAt 41 ⟨26177864783413420910093850422817902837513004882517529490179342991360,26177864845692723030397627092951828340412267343529885495490700340935,665125598,0,[665125597, 1994623, 1048447, 131071, 74167]⟩ = true := by decide +kernel
  have branch227 : replayAt 40 ⟨51352439477171937445995885996084386414756312761538055621454766128237683671040,51352439568117738058550122748602434150104162410225248198195324510112293127155,2147483648,0,[2147483647, 607576063, 1994623, 1048447, 131071, 5503, 271, 223]⟩ = true := by decide +kernel
  have branch228 : replayAt 40 ⟨68992303330780559513016445467883881455176755157896464864469135254807610654720,68992303461180977249910663686475437243075125657861643411574544448609063338995,2885156864,0,[2885156863, 607576063, 1994623, 1048447, 131071, 271, 223]⟩ = true := by decide +kernel
  have branch229 : replayAt 40 ⟨60098764229547128013291669294289474861345376563323873690533660788367567093760,60098764340055601966973000235380467091932307508631450252497016459061613718515,2513242112,0,[2513242111, 607576063, 1994623, 1048447, 131071, 271]⟩ = true := by decide +kernel
  have branch230 : replayAt 40 ⟨15905044049030538761330119510500437194750583055332782978647091868796494807040,15905044060692087166558419593677806911719509189485356352191043966258045038905,665125598,0,[665125597, 607576063, 1994623, 1048447, 131071]⟩ = true := by decide +kernel
  have branch231 : replayAt 40 ⟨108721913466874433548372885917987970220403086278510526796905878989317383127040,108721913686137019918060190089783863741237517749969423942355219404318616855155,4546590848,0,[4546590847, 607576063, 1994623, 1048447, 5503, 223]⟩ = true := by decide +kernel
  have branch232 : replayAt 40 ⟨97683674704814072975487377274673297008285981015546151273568124751094659153920,97683674899387722531467527001478514010556090458423622349847140444822264388595,4084987904,0,[4084987903, 607576063, 1048447, 131071, 5503, 271, 223]⟩ = true := by decide +kernel
  have branch233 : replayAt 40 ⟨85091638512396633880990957547859942315811616275260905210959733669898863247360,85091638678806008989579174138683928494855179190370986593257910627637956820315,3558407432,0,[3558407431, 607576063, 1048447, 131071, 5503, 271]⟩ = true := by decide +kernel
  have branch234 : replayAt 40 ⟨116230968397058189390303401379651520079554340288236549717033301058338601041920,116230968633116080400362386779819200549420467902093326411921042008612846707595,4860608504,0,[4860608503, 1994623, 1048447, 131071, 5503, 271, 223]⟩ = true := by decide +kernel
  have branch226 : replayAt 41 ⟨23912843073332653122952154835725383094864111748308900567449054740480,23912843126817877025049179687002493924045309580057187833940848868365,607576064,0,[607576063, 1994623, 1048447, 131071, 5503, 271, 223]⟩ = true := by
    apply replay_of_children (ch := [⟨51352439477171937445995885996084386414756312761538055621454766128237683671040,51352439568117738058550122748602434150104162410225248198195324510112293127155,2147483648,0,[2147483647, 607576063, 1994623, 1048447, 131071, 5503, 271, 223]⟩,
      ⟨68992303330780559513016445467883881455176755157896464864469135254807610654720,68992303461180977249910663686475437243075125657861643411574544448609063338995,2885156864,0,[2885156863, 607576063, 1994623, 1048447, 131071, 271, 223]⟩,
      ⟨60098764229547128013291669294289474861345376563323873690533660788367567093760,60098764340055601966973000235380467091932307508631450252497016459061613718515,2513242112,0,[2513242111, 607576063, 1994623, 1048447, 131071, 271]⟩,
      ⟨15905044049030538761330119510500437194750583055332782978647091868796494807040,15905044060692087166558419593677806911719509189485356352191043966258045038905,665125598,0,[665125597, 607576063, 1994623, 1048447, 131071]⟩,
      ⟨108721913466874433548372885917987970220403086278510526796905878989317383127040,108721913686137019918060190089783863741237517749969423942355219404318616855155,4546590848,0,[4546590847, 607576063, 1994623, 1048447, 5503, 223]⟩,
      ⟨97683674704814072975487377274673297008285981015546151273568124751094659153920,97683674899387722531467527001478514010556090458423622349847140444822264388595,4084987904,0,[4084987903, 607576063, 1048447, 131071, 5503, 271, 223]⟩,
      ⟨85091638512396633880990957547859942315811616275260905210959733669898863247360,85091638678806008989579174138683928494855179190370986593257910627637956820315,3558407432,0,[3558407431, 607576063, 1048447, 131071, 5503, 271]⟩,
      ⟨116230968397058189390303401379651520079554340288236549717033301058338601041920,116230968633116080400362386779819200549420467902093326411921042008612846707595,4860608504,0,[4860608503, 1994623, 1048447, 131071, 5503, 271, 223]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch227 (replay_cons branch228 (replay_cons branch229 (replay_cons branch230 (replay_cons branch231 (replay_cons branch232 (replay_cons branch233 (replay_cons branch234 rfl))))))))
  have branch235 : replayAt 41 ⟨20830328145910865806321603626432657930291784843253456353676325027840,20830328187428046638504533061585183583086255190419307825352747479405,529255712,0,[529255711, 1994623, 1048447, 131071, 5503, 271]⟩ = true := by decide +kernel
  have branch236 : replayAt 41 ⟨83321312583643463225286414505730631721167139373013825414705300111360,83321312867785517202091460104136111404347085089441784363093348364685,2117022848,0,[2117022847, 1994623, 1048447, 131071, 5503, 271]⟩ = true := by decide +kernel
  have branch237 : replayAt 41 ⟨32127044783337302279200612319579292766366505603257783159832067440640,32127044868714640952830084614961122048532789743353583993189823592355,816282002,0,[816282001, 1994623, 1048447, 131071, 271, 223]⟩ = true := by decide +kernel
  have branch238 : replayAt 41 ⟨178943707477710039525804765603781208570459889411493548891527561871360,178943708133111590207694192998159415212573174973763612445599621004685,4546590848,0,[4546590847, 1994623, 1048447, 74167, 5503, 223]⟩ = true := by decide +kernel
  have branch239 : replayAt 41 ⟨160776041869901696745392815992621620143821171032086858631692450529280,160776042454766231518682339862817330923315342096391349028256796951565,4084987904,0,[4084987903, 1048447, 131071, 74167, 5503, 271, 223]⟩ = true := by decide +kernel
  have branch240 : replayAt 41 ⟨140051005222609681149307023306072739422156723203731912011200845578240,140051005727008058560692793683486389250419135077694768553213905380005,3558407432,0,[3558407431, 1048447, 131071, 74167, 5503, 271]⟩ = true := by decide +kernel
  have branch212 : replayAt 42 ⟨39357776729882257380949350295217329520841873962152828600320,39357776882691109285931792357334021442588184353894119482355,1994624,0,[1994623, 1048447, 131071, 74167, 5503, 271, 223]⟩ = true := by
    apply replay_of_children (ch := [⟨84520181949057060690916036475203187752235599527400170296133927567360,84520182237853794543828371244774391564705475255408882357821467548685,2147483648,0,[2147483647, 1994623, 1048447, 131071, 74167, 5503, 271, 223]⟩,
      ⟨22368134090033655710193599496855531133648288546802193506105756221440,22368134137521457352256917299831269989221353171823148730944673569805,568328192,0,[568328191, 1994623, 1048447, 131071, 74167, 5503, 223]⟩,
      ⟨113553359683999268794460680840586704638806763720528109653228760596480,113553360085518999865389140069653200348472460571346839599858535652365,2885156864,0,[2885156863, 1994623, 1048447, 131071, 74167, 271, 223]⟩,
      ⟨98915621912233738051424733700979824743960579334678783018242240675840,98915622256921602862706920426159822382489593749238027918320107451405,2513242112,0,[2513242111, 1994623, 1048447, 131071, 74167, 271]⟩,
      ⟨26177864783413420910093850422817902837513004882517529490179342991360,26177864845692723030397627092951828340412267343529885495490700340935,665125598,0,[665125597, 1994623, 1048447, 131071, 74167]⟩,
      ⟨23912843073332653122952154835725383094864111748308900567449054740480,23912843126817877025049179687002493924045309580057187833940848868365,607576064,0,[607576063, 1994623, 1048447, 131071, 5503, 271, 223]⟩,
      ⟨20830328145910865806321603626432657930291784843253456353676325027840,20830328187428046638504533061585183583086255190419307825352747479405,529255712,0,[529255711, 1994623, 1048447, 131071, 5503, 271]⟩,
      ⟨83321312583643463225286414505730631721167139373013825414705300111360,83321312867785517202091460104136111404347085089441784363093348364685,2117022848,0,[2117022847, 1994623, 1048447, 131071, 5503, 271]⟩,
      ⟨32127044783337302279200612319579292766366505603257783159832067440640,32127044868714640952830084614961122048532789743353583993189823592355,816282002,0,[816282001, 1994623, 1048447, 131071, 271, 223]⟩,
      ⟨178943707477710039525804765603781208570459889411493548891527561871360,178943708133111590207694192998159415212573174973763612445599621004685,4546590848,0,[4546590847, 1994623, 1048447, 74167, 5503, 223]⟩,
      ⟨160776041869901696745392815992621620143821171032086858631692450529280,160776042454766231518682339862817330923315342096391349028256796951565,4084987904,0,[4084987903, 1048447, 131071, 74167, 5503, 271, 223]⟩,
      ⟨140051005222609681149307023306072739422156723203731912011200845578240,140051005727008058560692793683486389250419135077694768553213905380005,3558407432,0,[3558407431, 1048447, 131071, 74167, 5503, 271]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch213 (replay_cons branch214 (replay_cons branch223 (replay_cons branch224 (replay_cons branch225 (replay_cons branch226 (replay_cons branch235 (replay_cons branch236 (replay_cons branch237 (replay_cons branch238 (replay_cons branch239 (replay_cons branch240 rfl))))))))))))
  have branch241 : replayAt 42 ⟨666622343362380734389829620625243518759259240233963534417920,666622660428338649821389994444066980265031032272991317470555,33783944,0,[33783943, 1048447, 131071, 74167, 5503, 223]⟩ = true := by decide +kernel
  have branch242 : replayAt 42 ⟨82761072222331986093473854401341696040978394116879506472960,82761094303806644982943856890443819934907893159856194586835,4194272,0,[4194271, 1048447, 74167, 15583, 5503, 271, 223]⟩ = true := by decide +kernel
  have branch244 : replayAt 41 ⟨4837497739450815488462815340073759505640712809456629031939164078080,4837497835142479769778226072026737259040770369820419237534614511015,116916224,0,[116916223, 2096893, 131071, 74167, 15583, 5503, 271]⟩ = true := by decide +kernel
  have branch245 : replayAt 41 ⟨23515011433025488742124178603766615713518083791260026325659434352640,23515012057932642545356222247309437032215276228401937514947320569255,568328192,0,[568328191, 2096893, 131071, 74167, 15583, 5503, 223]⟩ = true := by decide +kernel
  have branch246 : replayAt 41 ⟨1624801639416371925842948780299432285128225255764149753586500239360,1624801644078332406176749819915318854487254871772744146459268136135,39269408,0,[39269407, 2096893, 131071, 74167, 15583, 271]⟩ = true := by decide +kernel
  have branch247 : replayAt 41 ⟨18403986150845228944510754747160496673925592702578772022633787555840,18403986630934727087374093256294309435534192858956948516528274582055,444801152,0,[444801151, 2096893, 131071, 74167, 5503, 271]⟩ = true := by decide +kernel
  have branch248 : replayAt 41 ⟨25138922004053295426907344823938517464605853905477144437488227450880,25138922674972924010545576553272332912973098846877257892180992802215,607576064,0,[607576063, 2096893, 131071, 15583, 5503, 271, 223]⟩ = true := by decide +kernel
  have branch249 : replayAt 41 ⟨21898357839468300313282569905227692947684005550474231287343260631040,21898358418568601184260727889484148312281813107040234492346372582855,529255712,0,[529255711, 2096893, 131071, 15583, 5503, 271]⟩ = true := by decide +kernel
  have branch250 : replayAt 41 ⟨1663244107201768325364231066232260310768600197359449741835768954880,1663244112952971717857042199124972879556114083853366785424511099465,40198514,0,[40198513, 2096893, 131071, 15583, 5503, 223]⟩ = true := by decide +kernel
  have branch252 : replayAt 40 ⟨324636501098269612486814550752669558867882940747924389808792665537548124160,324636502682481667400676387398921565364485941288308501159625285254887986265,116916224,0,[116916223, 67108351, 2096893, 74167, 15583, 5503, 271]⟩ = true := by decide +kernel
  have branch253 : replayAt 40 ⟨1578053664531498923478506605452438573151502725429372370191619952657857249280,1578053682952976110291298782606450505970301064697553391833152535271084348505,568328192,0,[568328191, 67108351, 2096893, 74167, 15583, 5503, 223]⟩ = true := by decide +kernel
  have branch254 : replayAt 40 ⟨1846827065896468164850421402460540381789928863584935629039459291155996344320,1846827087928402549160609818643482721120987925666168166875960063741134273835,665125598,0,[665125597, 67108351, 2096893, 74167, 15583]⟩ = true := by decide +kernel
  have branch255 : replayAt 40 ⟨1235061180814046721528816197358117611288627896893287540622660182390530375680,1235061194628075123468708318550131476902440486880576394936108752076925241305,444801152,0,[444801151, 67108351, 2096893, 74167, 5503, 271]⟩ = true := by decide +kernel
  have branch256 : replayAt 40 ⟨1687031626748553976268888367830244056372917185149334936865801963629717749760,1687031646633941899996020252834369915712651170973934276546002220499517797465,607576064,0,[607576063, 67108351, 2096893, 15583, 5503, 271, 223]⟩ = true := by decide +kernel
  have branch257 : replayAt 40 ⟨1469562706112998190265476976664626658481095829251178480160444679255574446080,1469562723077106605852384602722991433876665524903656627434687184867009922105,529255712,0,[529255711, 67108351, 2096893, 15583, 5503, 271]⟩ = true := by decide +kernel
  have branch258 : replayAt 40 ⟨2266536875487620246925706222697713145073282048309763222063600636194906439680,2266536903157554132685594797733440983786953830104390057416495127952052988055,816282002,0,[816282001, 67108351, 2096893, 15583, 271, 223]⟩ = true := by decide +kernel
  have branch259 : replayAt 40 ⟨1490696125329163052504954914987159554076672952737434453767462150342411550720,1490696142577158583145789115537490943756140313357913139637805646623188420385,536866808,0,[536866807, 2096893, 74167, 15583, 5503, 271, 223]⟩ = true := by decide +kernel
  have branch251 : replayAt 41 ⟨2776659132425193722359820231216751910050421580053118973537775779840,2776659169724304790453899519136207174298522637772078055922361478055,67108352,0,[67108351, 2096893, 74167, 15583, 5503, 271, 223]⟩ = true := by
    apply replay_of_children (ch := [⟨324636501098269612486814550752669558867882940747924389808792665537548124160,324636502682481667400676387398921565364485941288308501159625285254887986265,116916224,0,[116916223, 67108351, 2096893, 74167, 15583, 5503, 271]⟩,
      ⟨1578053664531498923478506605452438573151502725429372370191619952657857249280,1578053682952976110291298782606450505970301064697553391833152535271084348505,568328192,0,[568328191, 67108351, 2096893, 74167, 15583, 5503, 223]⟩,
      ⟨1846827065896468164850421402460540381789928863584935629039459291155996344320,1846827087928402549160609818643482721120987925666168166875960063741134273835,665125598,0,[665125597, 67108351, 2096893, 74167, 15583]⟩,
      ⟨1235061180814046721528816197358117611288627896893287540622660182390530375680,1235061194628075123468708318550131476902440486880576394936108752076925241305,444801152,0,[444801151, 67108351, 2096893, 74167, 5503, 271]⟩,
      ⟨1687031626748553976268888367830244056372917185149334936865801963629717749760,1687031646633941899996020252834369915712651170973934276546002220499517797465,607576064,0,[607576063, 67108351, 2096893, 15583, 5503, 271, 223]⟩,
      ⟨1469562706112998190265476976664626658481095829251178480160444679255574446080,1469562723077106605852384602722991433876665524903656627434687184867009922105,529255712,0,[529255711, 67108351, 2096893, 15583, 5503, 271]⟩,
      ⟨2266536875487620246925706222697713145073282048309763222063600636194906439680,2266536903157554132685594797733440983786953830104390057416495127952052988055,816282002,0,[816282001, 67108351, 2096893, 15583, 271, 223]⟩,
      ⟨1490696125329163052504954914987159554076672952737434453767462150342411550720,1490696142577158583145789115537490943756140313357913139637805646623188420385,536866808,0,[536866807, 2096893, 74167, 15583, 5503, 271, 223]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch252 (replay_cons branch253 (replay_cons branch254 (replay_cons branch255 (replay_cons branch256 (replay_cons branch257 (replay_cons branch258 (replay_cons branch259 rfl))))))))
  have branch243 : replayAt 42 ⟨41375760984641579670438341731544114062738741968408328273920,41375762156997491868842068837844148104585711512596667081305,2096894,0,[2096893, 131071, 74167, 15583, 5503, 271, 223]⟩ = true := by
    apply replay_of_children (ch := [⟨4837497739450815488462815340073759505640712809456629031939164078080,4837497835142479769778226072026737259040770369820419237534614511015,116916224,0,[116916223, 2096893, 131071, 74167, 15583, 5503, 271]⟩,
      ⟨23515011433025488742124178603766615713518083791260026325659434352640,23515012057932642545356222247309437032215276228401937514947320569255,568328192,0,[568328191, 2096893, 131071, 74167, 15583, 5503, 223]⟩,
      ⟨1624801639416371925842948780299432285128225255764149753586500239360,1624801644078332406176749819915318854487254871772744146459268136135,39269408,0,[39269407, 2096893, 131071, 74167, 15583, 271]⟩,
      ⟨18403986150845228944510754747160496673925592702578772022633787555840,18403986630934727087374093256294309435534192858956948516528274582055,444801152,0,[444801151, 2096893, 131071, 74167, 5503, 271]⟩,
      ⟨25138922004053295426907344823938517464605853905477144437488227450880,25138922674972924010545576553272332912973098846877257892180992802215,607576064,0,[607576063, 2096893, 131071, 15583, 5503, 271, 223]⟩,
      ⟨21898357839468300313282569905227692947684005550474231287343260631040,21898358418568601184260727889484148312281813107040234492346372582855,529255712,0,[529255711, 2096893, 131071, 15583, 5503, 271]⟩,
      ⟨1663244107201768325364231066232260310768600197359449741835768954880,1663244112952971717857042199124972879556114083853366785424511099465,40198514,0,[40198513, 2096893, 131071, 15583, 5503, 223]⟩,
      ⟨2776659132425193722359820231216751910050421580053118973537775779840,2776659169724304790453899519136207174298522637772078055922361478055,67108352,0,[67108351, 2096893, 74167, 15583, 5503, 271, 223]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch244 (replay_cons branch245 (replay_cons branch246 (replay_cons branch247 (replay_cons branch248 (replay_cons branch249 (replay_cons branch250 (replay_cons branch251 rfl))))))))
  have branch209 : replayAt 43 ⟨19731927786832133465229211267495693183698719138119680,19731937756002567545812813928914898425711617861567885,1048448,0,[1048447, 131071, 74167, 15583, 5503, 271, 223]⟩ = true := by
    apply replay_of_children (ch := [⟨48428820180478004784783731923842844617092746932014379171840,48428824916254073622687584299851205057465775047506938167245,2454338,0,[2454337, 1048447, 131071, 74167, 15583, 271]⟩,
      ⟨193715280721912019139134927695371378468370987728057516687360,193715358860829562498452974637846606974558377324881337372635,9817352,0,[9817351, 1048447, 131071, 74167, 15583, 271]⟩,
      ⟨39357776729882257380949350295217329520841873962152828600320,39357776882691109285931792357334021442588184353894119482355,1994624,0,[1994623, 1048447, 131071, 74167, 5503, 271, 223]⟩,
      ⟨666622343362380734389829620625243518759259240233963534417920,666622660428338649821389994444066980265031032272991317470555,33783944,0,[33783943, 1048447, 131071, 74167, 5503, 223]⟩,
      ⟨82761072222331986093473854401341696040978394116879506472960,82761094303806644982943856890443819934907893159856194586835,4194272,0,[4194271, 1048447, 74167, 15583, 5503, 271, 223]⟩,
      ⟨41375760984641579670438341731544114062738741968408328273920,41375762156997491868842068837844148104585711512596667081305,2096894,0,[2096893, 131071, 74167, 15583, 5503, 271, 223]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch210 (replay_cons branch211 (replay_cons branch212 (replay_cons branch241 (replay_cons branch242 (replay_cons branch243 rfl))))))
  have branch260 : replayAt 43 ⟨37539083225760607470231571136782491378534628290723840,37539119175972757121658789006343688753545180971373965,1994624,0,[1994623, 131071, 74167, 8191, 5503, 271, 223]⟩ = true := by decide +kernel
  have branch261 : replayAt 43 ⟨78936744809787405854628798377546331378359626912235520,78936841160122204539613215441928700196488609495621805,4194272,0,[4194271, 74167, 15583, 8191, 5503, 271, 223]⟩ = true := by decide +kernel
  have branch206 : replayAt 44 ⟨18820130122649986899902724090747174093229916160,18820157581644630148984940515748434041693683955,131072,0,[131071, 74167, 15583, 8191, 5503, 271, 223]⟩ = true := by
    apply replay_of_children (ch := [⟨46190960524964523547933452039436237769629725968302080,46191009098460936625969251950600464360588351197062835,2454338,0,[2454337, 131071, 74167, 15583, 8191, 271]⟩,
      ⟨184763842099858094191733808157744951078518903873208320,184764092854316491437767454757223404687655529869303205,9817352,0,[9817351, 131071, 74167, 15583, 8191, 271]⟩,
      ⟨19731927786832133465229211267495693183698719138119680,19731937756002567545812813928914898425711617861567885,1048448,0,[1048447, 131071, 74167, 15583, 5503, 271, 223]⟩,
      ⟨37539083225760607470231571136782491378534628290723840,37539119175972757121658789006343688753545180971373965,1994624,0,[1994623, 131071, 74167, 8191, 5503, 271, 223]⟩,
      ⟨78936744809787405854628798377546331378359626912235520,78936841160122204539613215441928700196488609495621805,4194272,0,[4194271, 74167, 15583, 8191, 5503, 271, 223]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch207 (replay_cons branch208 (replay_cons branch209 (replay_cons branch260 (replay_cons branch261 rfl)))))
  have branch262 : replayAt 44 ⟨75280520490599947599610896362988696372919664640,75281061089086969710468887154139353773279035635,524288,0,[524287, 74167, 15583, 8191, 5503, 271, 223]⟩ = true := by decide +kernel
  have branch264 : replayAt 43 ⟨19731927786832133465229211267495693183698719138119680,19731994203121674717780710480858620156867941309325485,524288,0,[524287, 262111, 74167, 15583, 5503, 271, 223]⟩ = true := by decide +kernel
  have branch265 : replayAt 43 ⟨92370643959957131928985084388433160051522725929287680,92371093421173978683075787916654624699728950878633235,2454338,0,[2454337, 262111, 74167, 15583, 271]⟩ = true := by decide +kernel
  have branch266 : replayAt 43 ⟨75069001636280550729654980268892916719135044025712640,75069359860940981162233498220367210159993293173835565,1994624,0,[1994623, 262111, 74167, 5503, 271, 223]⟩ = true := by decide +kernel
  have branch269 : replayAt 41 ⟨25387452972650540624288897516580743690861593982194441878220308480,25387479652133577939419768784588470549063727495052051650521316345,2454338,0,[2454337, 524287, 524221, 74167, 15583, 271]⟩ = true := by decide +kernel
  have branch270 : replayAt 41 ⟨101549811890602162497155590066322974763446375928777767512881233920,101549949640311511221621401827519369154815061740615389949830481935,9817352,0,[9817351, 524287, 524221, 74167, 15583, 271]⟩ = true := by decide +kernel
  have branch271 : replayAt 41 ⟨20632212432892336728756030310459418916074768852187680114516951040,20632232177642122345162574443697914708528266219090209869026861255,1994624,0,[1994623, 524287, 524221, 74167, 5503, 271, 223]⟩ = true := by decide +kernel
  have branch273 : replayAt 40 ⟨26620623113344067984573106424551136734901505048285554698012981744107520,26620625701276662220671205213762286329043399930669214955342088243825685,2454338,0,[2454337, 1048573, 524221, 74167, 15583, 271]⟩ = true := by decide +kernel
  have branch274 : replayAt 40 ⟨106482492453376271938292425698204546939606020193142218792051926976430080,106482535344190362256189218178487467472771893734542301285863597934028755,9817352,0,[9817351, 1048573, 524221, 74167, 15583, 271]⟩ = true := by decide +kernel
  have branch276 : replayAt 39 ⟨46459523497623777802979529707648517509556543383875935023652846400475112753070080,46459523629747238444151585729739792737491889726471965428121098295103107317752405,2147483648,0,[2147483647, 1994623, 1048573, 524221, 74167, 5503, 271, 223]⟩ = true := by decide +kernel
  have branch277 : replayAt 39 ⟨12295440300640667758405715381614011958095530524443728897861251342313237847736320,12295440319698044160338290691330433822490338882388377471997859792312138216890965,568328192,0,[568328191, 1994623, 1048573, 524221, 74167, 5503, 223]⟩ = true := by decide +kernel
  have branch278 : replayAt 39 ⟨62418642042828039367626062495407664027121498594108708602334378354935191767613440,62418642227768226610594250443897152629061339274156430319975479627582155632796245,2885156864,0,[2885156863, 1994623, 1048573, 524221, 74167, 271, 223]⟩ = true := by decide +kernel
  have branch279 : replayAt 39 ⟨54372488966994737417893015376859019836125367915961882884064712395119327203819520,54372489125306169068955842402002101103904976921827807974404606883054618388871765,2513242112,0,[2513242111, 1994623, 1048573, 524221, 74167, 271]⟩ = true := by decide +kernel
  have branch280 : replayAt 39 ⟨14389594248101146328368171061649213257412084673071943614825719784255212570542080,14389594274089128339363635962993603321804739888190558458367811772131336947626655,665125598,0,[665125597, 1994623, 1048573, 524221, 74167]⟩ = true := by decide +kernel
  have branch281 : replayAt 39 ⟨13144544522278834260229426497753782646679993260009485141369860301910544157245440,13144544544146322348698129962003051884418524214466338906975586570962492699804245,607576064,0,[607576063, 1994623, 1048573, 524221, 5503, 271, 223]⟩ = true := by decide +kernel
  have branch282 : replayAt 39 ⟨11450130579953828281371726988277709102381400378836387447365151747367388074475520,11450130596213650903319768700977161783376274740925892407611731290764833880835765,529255712,0,[529255711, 1994623, 1048573, 524221, 5503, 271]⟩ = true := by decide +kernel
  have branch283 : replayAt 39 ⟨45800522319815313125486907953110836409525601515345549789460606989469552297902080,45800522449757808386899274265411115649960059522700398712897161062044644483560405,2117022848,0,[2117022847, 1994623, 1048573, 524221, 5503, 271]⟩ = true := by decide +kernel
  have branch284 : replayAt 39 ⟨17659772584497174056162728031528092261884766335408251155507407529642022582353920,17659772621307816143484785822350452210491336732025824180848587289216481257169115,816282002,0,[816282001, 1994623, 1048573, 524221, 271, 223]⟩ = true := by decide +kernel
  have branch285 : replayAt 39 ⟨46459390575860841333583502201212052298114999166165295424992309673962965397667840,46459390707983862069983088572684271037732664900966004570037977173190356792629845,2147477504,0,[2147477503, 1994623, 524221, 74167, 5503, 271, 223]⟩ = true := by decide +kernel
  have branch286 : replayAt 39 ⟨88376268517876465370857656940516480389084054216362733025249015279631491494051840,88376268788723456105561566031452290109281388205722601082283772359068454191925845,4084987904,0,[4084987903, 1048573, 524221, 74167, 5503, 271, 223]⟩ = true := by decide +kernel
  have branch287 : replayAt 39 ⟨76984015154243952256645537100528027838928687852534724471213009403741494543646720,76984015387388263511837527464598959143315410170809277036884096254622761274363565,3558407432,0,[3558407431, 1048573, 524221, 74167, 5503, 271]⟩ = true := by decide +kernel
  have branch275 : replayAt 40 ⟨21634401519607649093018625726759674730504184674413844488399497419816960,21634401591206733153834156172151653519665609694150078632995102986739115,1994624,0,[1994623, 1048573, 524221, 74167, 5503, 271, 223]⟩ = true := by
    apply replay_of_children (ch := [⟨46459523497623777802979529707648517509556543383875935023652846400475112753070080,46459523629747238444151585729739792737491889726471965428121098295103107317752405,2147483648,0,[2147483647, 1994623, 1048573, 524221, 74167, 5503, 271, 223]⟩,
      ⟨12295440300640667758405715381614011958095530524443728897861251342313237847736320,12295440319698044160338290691330433822490338882388377471997859792312138216890965,568328192,0,[568328191, 1994623, 1048573, 524221, 74167, 5503, 223]⟩,
      ⟨62418642042828039367626062495407664027121498594108708602334378354935191767613440,62418642227768226610594250443897152629061339274156430319975479627582155632796245,2885156864,0,[2885156863, 1994623, 1048573, 524221, 74167, 271, 223]⟩,
      ⟨54372488966994737417893015376859019836125367915961882884064712395119327203819520,54372489125306169068955842402002101103904976921827807974404606883054618388871765,2513242112,0,[2513242111, 1994623, 1048573, 524221, 74167, 271]⟩,
      ⟨14389594248101146328368171061649213257412084673071943614825719784255212570542080,14389594274089128339363635962993603321804739888190558458367811772131336947626655,665125598,0,[665125597, 1994623, 1048573, 524221, 74167]⟩,
      ⟨13144544522278834260229426497753782646679993260009485141369860301910544157245440,13144544544146322348698129962003051884418524214466338906975586570962492699804245,607576064,0,[607576063, 1994623, 1048573, 524221, 5503, 271, 223]⟩,
      ⟨11450130579953828281371726988277709102381400378836387447365151747367388074475520,11450130596213650903319768700977161783376274740925892407611731290764833880835765,529255712,0,[529255711, 1994623, 1048573, 524221, 5503, 271]⟩,
      ⟨45800522319815313125486907953110836409525601515345549789460606989469552297902080,45800522449757808386899274265411115649960059522700398712897161062044644483560405,2117022848,0,[2117022847, 1994623, 1048573, 524221, 5503, 271]⟩,
      ⟨17659772584497174056162728031528092261884766335408251155507407529642022582353920,17659772621307816143484785822350452210491336732025824180848587289216481257169115,816282002,0,[816282001, 1994623, 1048573, 524221, 271, 223]⟩,
      ⟨46459390575860841333583502201212052298114999166165295424992309673962965397667840,46459390707983862069983088572684271037732664900966004570037977173190356792629845,2147477504,0,[2147477503, 1994623, 524221, 74167, 5503, 271, 223]⟩,
      ⟨88376268517876465370857656940516480389084054216362733025249015279631491494051840,88376268788723456105561566031452290109281388205722601082283772359068454191925845,4084987904,0,[4084987903, 1048573, 524221, 74167, 5503, 271, 223]⟩,
      ⟨76984015154243952256645537100528027838928687852534724471213009403741494543646720,76984015387388263511837527464598959143315410170809277036884096254622761274363565,3558407432,0,[3558407431, 1048573, 524221, 74167, 5503, 271]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch276 (replay_cons branch277 (replay_cons branch278 (replay_cons branch279 (replay_cons branch280 (replay_cons branch281 (replay_cons branch282 (replay_cons branch283 (replay_cons branch284 (replay_cons branch285 (replay_cons branch286 (replay_cons branch287 rfl))))))))))))
  have branch288 : replayAt 40 ⟨366432675738354556513002973246991990747914627922884491022266487548149760,366432849814946270089808130946584717946264701132702114626485545681125715,33783944,0,[33783943, 1048573, 524221, 74167, 5503, 223]⟩ = true := by decide +kernel
  have branch272 : replayAt 41 ⟨10846355764097719215761279181820571060262076799644366300816343040,10846361237791168132441146107385532764670621813821498414986242005,1048574,0,[1048573, 524221, 74167, 15583, 5503, 271, 223]⟩ = true := by
    apply replay_of_children (ch := [⟨26620623113344067984573106424551136734901505048285554698012981744107520,26620625701276662220671205213762286329043399930669214955342088243825685,2454338,0,[2454337, 1048573, 524221, 74167, 15583, 271]⟩,
      ⟨106482492453376271938292425698204546939606020193142218792051926976430080,106482535344190362256189218178487467472771893734542301285863597934028755,9817352,0,[9817351, 1048573, 524221, 74167, 15583, 271]⟩,
      ⟨21634401519607649093018625726759674730504184674413844488399497419816960,21634401591206733153834156172151653519665609694150078632995102986739115,1994624,0,[1994623, 1048573, 524221, 74167, 5503, 271, 223]⟩,
      ⟨366432675738354556513002973246991990747914627922884491022266487548149760,366432849814946270089808130946584717946264701132702114626485545681125715,33783944,0,[33783943, 1048573, 524221, 74167, 5503, 223]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch273 (replay_cons branch274 (replay_cons branch275 (replay_cons branch288 rfl))))
  have branch268 : replayAt 42 ⟨10343910648268714669409387589069127272144909944023374888960,10343925733154647442229721828986186717253469061115915072185,524288,0,[524287, 524221, 74167, 15583, 5503, 271, 223]⟩ = true := by
    apply replay_of_children (ch := [⟨25387452972650540624288897516580743690861593982194441878220308480,25387479652133577939419768784588470549063727495052051650521316345,2454338,0,[2454337, 524287, 524221, 74167, 15583, 271]⟩,
      ⟨101549811890602162497155590066322974763446375928777767512881233920,101549949640311511221621401827519369154815061740615389949830481935,9817352,0,[9817351, 524287, 524221, 74167, 15583, 271]⟩,
      ⟨20632212432892336728756030310459418916074768852187680114516951040,20632232177642122345162574443697914708528266219090209869026861255,1994624,0,[1994623, 524287, 524221, 74167, 5503, 271, 223]⟩,
      ⟨10846355764097719215761279181820571060262076799644366300816343040,10846361237791168132441146107385532764670621813821498414986242005,1048574,0,[1048573, 524221, 74167, 15583, 5503, 271, 223]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch269 (replay_cons branch270 (replay_cons branch271 (replay_cons branch272 rfl))))
  have branch289 : replayAt 42 ⟨48422723717976647614076418908273208028529346432103046184960,48422866964341244279220672617456604014716610358547993084935,2454338,0,[2454337, 524221, 74167, 15583, 271]⟩ = true := by decide +kernel
  have branch290 : replayAt 42 ⟨39352822175774262864601193066519582588338411049247131566080,39352934895662342085847206670579119277281844140881253719865,1994624,0,[1994623, 524221, 74167, 5503, 271, 223]⟩ = true := by decide +kernel
  have branch267 : replayAt 43 ⟨19729443832909993494814658334863905472078151596113920,19729510236100928388897153332022702674782073675517255,524222,0,[524221, 74167, 15583, 5503, 271, 223]⟩ = true := by
    apply replay_of_children (ch := [⟨10343910648268714669409387589069127272144909944023374888960,10343925733154647442229721828986186717253469061115915072185,524288,0,[524287, 524221, 74167, 15583, 5503, 271, 223]⟩,
      ⟨48422723717976647614076418908273208028529346432103046184960,48422866964341244279220672617456604014716610358547993084935,2454338,0,[2454337, 524221, 74167, 15583, 271]⟩,
      ⟨39352822175774262864601193066519582588338411049247131566080,39352934895662342085847206670579119277281844140881253719865,1994624,0,[1994623, 524221, 74167, 5503, 271, 223]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch268 (replay_cons branch289 (replay_cons branch290 rfl)))
  have branch263 : replayAt 44 ⟨37635665486969248705347464117995630614659727360,37635863950701952781168921756325486149509603155,262112,0,[262111, 74167, 15583, 5503, 271, 223]⟩ = true := by
    apply replay_of_children (ch := [⟨19731927786832133465229211267495693183698719138119680,19731994203121674717780710480858620156867941309325485,524288,0,[524287, 262111, 74167, 15583, 5503, 271, 223]⟩,
      ⟨92370643959957131928985084388433160051522725929287680,92371093421173978683075787916654624699728950878633235,2454338,0,[2454337, 262111, 74167, 15583, 271]⟩,
      ⟨75069001636280550729654980268892916719135044025712640,75069359860940981162233498220367210159993293173835565,1994624,0,[1994623, 262111, 74167, 5503, 271, 223]⟩,
      ⟨19729443832909993494814658334863905472078151596113920,19729510236100928388897153332022702674782073675517255,524222,0,[524221, 74167, 15583, 5503, 271, 223]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch264 (replay_cons branch265 (replay_cons branch266 (replay_cons branch267 rfl))))
  have branch291 : replayAt 44 ⟨150542661947876994821389856471982522458638909440,150543886565316260239204812116447562204542712435,1048448,0,[1048447, 74167, 15583, 5503, 271, 223]⟩ = true := by decide +kernel
  have branch205 : replayAt 45 ⟨143586197835159201812001984334924118753280,143587502816371509708363715205868834766605,74168,0,[74167, 15583, 8191, 5503, 271, 223]⟩ = true := by
    apply replay_of_children (ch := [⟨18820130122649986899902724090747174093229916160,18820157581644630148984940515748434041693683955,131072,0,[131071, 74167, 15583, 8191, 5503, 271, 223]⟩,
      ⟨75280520490599947599610896362988696372919664640,75281061089086969710468887154139353773279035635,524288,0,[524287, 74167, 15583, 8191, 5503, 271, 223]⟩,
      ⟨37635665486969248705347464117995630614659727360,37635863950701952781168921756325486149509603155,262112,0,[262111, 74167, 15583, 5503, 271, 223]⟩,
      ⟨150542661947876994821389856471982522458638909440,150543886565316260239204812116447562204542712435,1048448,0,[1048447, 74167, 15583, 5503, 271, 223]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch206 (replay_cons branch262 (replay_cons branch263 (replay_cons branch291 rfl))))
  have branch292 : replayAt 45 ⟨507438052623358439021511489024857493995520,507447570357462925305984086673661954096965,262112,0,[262111, 15583, 5503, 271, 223, 127, 73]⟩ = true := by decide +kernel
  have branch131 : replayAt 46 ⟨1935958874921249080627790749850664960,1936002572793446003052081319264212315,15584,0,[15583, 8191, 5503, 271, 223, 127, 73]⟩ = true := by
    apply replay_of_children (ch := [⟨253750001653677959496045789164426357637120,253753793218609761066039350597279572339365,131072,0,[131071, 15583, 8191, 5503, 271, 223, 127, 73]⟩,
      ⟨1015000006614711837984183156657705430548480,1015020980882157424602166558633076081994405,524288,0,[524287, 15583, 8191, 5503, 271, 223, 127, 73]⟩,
      ⟨289433595636226422550177228265673814179840,289438192640338557794295313473957533729445,149504,0,[149503, 15583, 8191, 5503, 271, 223, 127]⟩,
      ⟨143586197835159201812001984334924118753280,143587502816371509708363715205868834766605,74168,0,[74167, 15583, 8191, 5503, 271, 223]⟩,
      ⟨507438052623358439021511489024857493995520,507447570357462925305984086673661954096965,262112,0,[262111, 15583, 5503, 271, 223, 127, 73]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch132 (replay_cons branch203 (replay_cons branch204 (replay_cons branch205 (replay_cons branch292 rfl)))))
  have branch293 : replayAt 46 ⟨2035092292669398257112709706368942080,2035144589933224602194451908545662705,16382,0,[16381, 5503, 487, 271, 223, 127, 73]⟩ = true := by decide +kernel
  have branch105 : replayAt 47 ⟨124227340536527790081352075837440,124238116716514535266128557996805,8192,0,[8191, 5503, 487, 271, 223, 127, 73]⟩ = true := by
    apply replay_of_children (ch := [⟨16282725978803770501542979284164935680,16284014196150276651866736225199228155,131072,0,[131071, 8191, 5503, 487, 271, 223, 127, 73]⟩,
      ⟨18572484319573050728322460746000629760,18573971163469072565892017806196337915,149504,0,[149503, 8191, 5503, 487, 271, 223, 127]⟩,
      ⟨2303423348228298283688430190177812480,2303498922040895998369289593818761505,18542,0,[18541, 8191, 5503, 487, 271, 223]⟩,
      ⟨9213693392913193134753720760711249920,9214368402513733537082956760949036435,74168,0,[74167, 8191, 5503, 487, 271, 223]⟩,
      ⟨4309197988531075982341940806649118720,4309447554545739684776201291235175035,34688,0,[34687, 8191, 5503, 487, 223, 127, 73]⟩,
      ⟨1935958874921249080627790749850664960,1936002572793446003052081319264212315,15584,0,[15583, 8191, 5503, 271, 223, 127, 73]⟩,
      ⟨2035092292669398257112709706368942080,2035144589933224602194451908545662705,16382,0,[16381, 5503, 487, 271, 223, 127, 73]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch106 (replay_cons branch107 (replay_cons branch108 (replay_cons branch129 (replay_cons branch130 (replay_cons branch131 (replay_cons branch293 rfl)))))))
  have branch295 : replayAt 46 ⟨18572484319573050728322460746000629760,18574233260240756288413004096207592315,131072,0,[131071, 9343, 5503, 487, 271, 223, 127]⟩ = true := by decide +kernel
  have branch296 : replayAt 46 ⟨4915178955668258542358776232584151040,4915537602505291890472964065927266555,34688,0,[34687, 9343, 5503, 487, 223, 127]⟩ = true := by decide +kernel
  have branch298 : replayAt 45 ⟨289433595636226422550177228265673814179840,289442276894331705242339842831202911044645,131072,0,[131071, 15583, 9343, 5503, 271, 223, 127]⟩ = true := by decide +kernel
  have branch301 : replayAt 43 ⟨14033352356799759956827315585972220219248492979159040,14033358661232076585475498786275077316262308420103515,1397762,0,[1397761, 131071, 34687, 15583, 9343, 223]⟩ = true := by decide +kernel
  have branch302 : replayAt 43 ⟨24641240752490917089547176186392166211751290821672960,24641259411682219743265250114010917771466856823785755,2454338,0,[2454337, 131071, 34687, 15583, 9343, 127]⟩ = true := by decide +kernel
  have branch303 : replayAt 43 ⟨98564963009963668358188704745568664847005163286691840,98565067766381654874112579679170055943673553511946365,9817352,0,[9817351, 131071, 34687, 15583, 9343, 127]⟩ = true := by decide +kernel
  have branch304 : replayAt 43 ⟨20025770775947095717387314523756014101541110761390080,20025784059608694401368256673048077276297646312804645,1994624,0,[1994623, 131071, 34687, 9343, 5503, 223, 127]⟩ = true := by decide +kernel
  have branch305 : replayAt 43 ⟨42109956384748793280717331417943023235306021443338240,42109995389343759836079920508447978452937825994212165,4194272,0,[4194271, 34687, 15583, 9343, 5503, 223, 127]⟩ = true := by decide +kernel
  have branch300 : replayAt 44 ⟨10039872565429422145420547694079693266270289920,10039884258633683859741042128285935375405601115,131072,0,[131071, 34687, 15583, 9343, 5503, 223, 127]⟩ = true := by
    apply replay_of_children (ch := [⟨14033352356799759956827315585972220219248492979159040,14033358661232076585475498786275077316262308420103515,1397762,0,[1397761, 131071, 34687, 15583, 9343, 223]⟩,
      ⟨24641240752490917089547176186392166211751290821672960,24641259411682219743265250114010917771466856823785755,2454338,0,[2454337, 131071, 34687, 15583, 9343, 127]⟩,
      ⟨98564963009963668358188704745568664847005163286691840,98565067766381654874112579679170055943673553511946365,9817352,0,[9817351, 131071, 34687, 15583, 9343, 127]⟩,
      ⟨20025770775947095717387314523756014101541110761390080,20025784059608694401368256673048077276297646312804645,1994624,0,[1994623, 131071, 34687, 9343, 5503, 223, 127]⟩,
      ⟨42109956384748793280717331417943023235306021443338240,42109995389343759836079920508447978452937825994212165,4194272,0,[4194271, 34687, 15583, 9343, 5503, 223, 127]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch301 (replay_cons branch302 (replay_cons branch303 (replay_cons branch304 (replay_cons branch305 rfl)))))
  have branch306 : replayAt 44 ⟨40159490261717688581682190776318773065081159680,40159766831002114958854756233740859535406584155,524288,0,[524287, 34687, 15583, 9343, 5503, 223, 127]⟩ = true := by decide +kernel
  have branch307 : replayAt 44 ⟨107065981726072387365931057632234346155155128320,107066846680288367262594309849433340069598220965,1397762,0,[1397761, 34687, 15583, 9343, 223]⟩ = true := by decide +kernel
  have branch299 : replayAt 45 ⟨76598148845134141124119168808591409807360,76598822459839963529240199039344594726565,34688,0,[34687, 15583, 9343, 5503, 223, 127]⟩ = true := by
    apply replay_of_children (ch := [⟨10039872565429422145420547694079693266270289920,10039884258633683859741042128285935375405601115,131072,0,[131071, 34687, 15583, 9343, 5503, 223, 127]⟩,
      ⟨40159490261717688581682190776318773065081159680,40159766831002114958854756233740859535406584155,524288,0,[524287, 34687, 15583, 9343, 5503, 223, 127]⟩,
      ⟨107065981726072387365931057632234346155155128320,107066846680288367262594309849433340069598220965,1397762,0,[1397761, 34687, 15583, 9343, 223]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch300 (replay_cons branch306 (replay_cons branch307 rfl)))
  have branch297 : replayAt 46 ⟨2208203091707049732591073824048414720,2208286172336609206020705135622699995,15584,0,[15583, 9343, 5503, 271, 223, 127]⟩ = true := by
    apply replay_of_children (ch := [⟨289433595636226422550177228265673814179840,289442276894331705242339842831202911044645,131072,0,[131071, 15583, 9343, 5503, 271, 223, 127]⟩,
      ⟨76598148845134141124119168808591409807360,76598822459839963529240199039344594726565,34688,0,[34687, 15583, 9343, 5503, 223, 127]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch298 (replay_cons branch299 rfl))
  have branch294 : replayAt 47 ⟨141696810299477010561542211502080,141711234828762703331881225413765,9344,0,[9343, 5503, 487, 271, 223, 127]⟩ = true := by
    apply replay_of_children (ch := [⟨18572484319573050728322460746000629760,18574233260240756288413004096207592315,131072,0,[131071, 9343, 5503, 487, 271, 223, 127]⟩,
      ⟨4915178955668258542358776232584151040,4915537602505291890472964065927266555,34688,0,[34687, 9343, 5503, 487, 223, 127]⟩,
      ⟨2208203091707049732591073824048414720,2208286172336609206020705135622699995,15584,0,[15583, 9343, 5503, 271, 223, 127]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch295 (replay_cons branch296 (replay_cons branch297 rfl)))
  have branch308 : replayAt 47 ⟨281179607938024692833060325949440,281223162256244170231875179321055,18542,0,[18541, 5503, 487, 271, 223]⟩ = true := by decide +kernel
  have branch309 : replayAt 47 ⟨1124718431752098771332241303797760,1124938151936727327198505281522285,74168,0,[74167, 5503, 487, 271, 223]⟩ = true := by decide +kernel
  have branch310 : replayAt 47 ⟨526025145084359861125725196124160,526119833298222400778439908586885,34688,0,[34687, 5503, 487, 223, 127, 73]⟩ = true := by decide +kernel
  have branch311 : replayAt 47 ⟨236323104848785288162572113018880,236357291270106947021374840588965,15584,0,[15583, 5503, 271, 223, 127, 73]⟩ = true := by decide +kernel
  have branch104 : replayAt 48 ⟨15164470280337865000165048320,15167637250215423668188079355,5504,0,[5503, 487, 271, 223, 127, 73]⟩ = true := by
    apply replay_of_children (ch := [⟨124227340536527790081352075837440,124238116716514535266128557996805,8192,0,[8191, 5503, 487, 271, 223, 127, 73]⟩,
      ⟨141696810299477010561542211502080,141711234828762703331881225413765,9344,0,[9343, 5503, 487, 271, 223, 127]⟩,
      ⟨281179607938024692833060325949440,281223162256244170231875179321055,18542,0,[18541, 5503, 487, 271, 223]⟩,
      ⟨1124718431752098771332241303797760,1124938151936727327198505281522285,74168,0,[74167, 5503, 487, 271, 223]⟩,
      ⟨526025145084359861125725196124160,526119833298222400778439908586885,34688,0,[34687, 5503, 487, 223, 127, 73]⟩,
      ⟨236323104848785288162572113018880,236357291270106947021374840588965,15584,0,[15583, 5503, 271, 223, 127, 73]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch105 (replay_cons branch294 (replay_cons branch308 (replay_cons branch309 (replay_cons branch310 (replay_cons branch311 rfl))))))
  have branch312 : replayAt 48 ⟨25744333266620096395629035520,25751632714657950814443253755,9344,0,[9343, 487, 271, 223, 127, 43]⟩ = true := by decide +kernel
  have branch315 : replayAt 46 ⟨18572484319573050728322460746000629760,18574369818141974658144194673010277145,131072,0,[131071, 8191, 6277, 487, 271, 223, 127]⟩ = true := by decide +kernel
  have branch316 : replayAt 46 ⟨4915178955668258542358776232584151040,4915573741574342722395096402886279065,34688,0,[34687, 8191, 6277, 487, 223, 127]⟩ = true := by decide +kernel
  have branch318 : replayAt 45 ⟨289433595636226422550177228265673814179840,289444404876106391097860985589519148750535,131072,0,[131071, 15583, 8191, 6277, 271, 223, 127]⟩ = true := by decide +kernel
  have branch321 : replayAt 43 ⟨5263784707583860877778248109433654223186317761576960,5263819497661897314503387401393323201214486868345415,524288,0,[524287, 131071, 34687, 15583, 8191, 6277, 223, 127]⟩ = true := by decide +kernel
  have branch322 : replayAt 43 ⟨2631571077869836697380470597190616561408638231511040,2631583450193610688424083326816429431959080365427495,262112,0,[262111, 131071, 34687, 15583, 6277, 223, 127]⟩ = true := by decide +kernel
  have branch323 : replayAt 43 ⟨10526284311479346789521882388762466245634552926044160,10526363920648658566203497341777739158788459591132615,1048448,0,[1048447, 131071, 34687, 15583, 6277, 223, 127]⟩ = true := by decide +kernel
  have branch324 : replayAt 43 ⟨20025770775947095717387314523756014101541110761390080,20025931289322196825682670157240890015537374454830535,1994624,0,[1994623, 131071, 34687, 8191, 6277, 223, 127]⟩ = true := by decide +kernel
  have branch320 : replayAt 44 ⟨10039872565429422145420547694079693266270289920,10039958071937502388011504007143650712709807545,131072,0,[131071, 34687, 15583, 8191, 6277, 223, 127]⟩ = true := by
    apply replay_of_children (ch := [⟨5263784707583860877778248109433654223186317761576960,5263819497661897314503387401393323201214486868345415,524288,0,[524287, 131071, 34687, 15583, 8191, 6277, 223, 127]⟩,
      ⟨2631571077869836697380470597190616561408638231511040,2631583450193610688424083326816429431959080365427495,262112,0,[262111, 131071, 34687, 15583, 6277, 223, 127]⟩,
      ⟨10526284311479346789521882388762466245634552926044160,10526363920648658566203497341777739158788459591132615,1048448,0,[1048447, 131071, 34687, 15583, 6277, 223, 127]⟩,
      ⟨20025770775947095717387314523756014101541110761390080,20025931289322196825682670157240890015537374454830535,1994624,0,[1994623, 131071, 34687, 8191, 6277, 223, 127]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch321 (replay_cons branch322 (replay_cons branch323 (replay_cons branch324 rfl))))
  have branch325 : replayAt 44 ⟨40159490261717688581682190776318773065081159680,40160062085906854410993945276936341381499239865,524288,0,[524287, 34687, 15583, 8191, 6277, 223, 127]⟩ = true := by decide +kernel
  have branch326 : replayAt 44 ⟨20077293990095799998325123574757511607426744320,20077541562920941233561072447882669941932848345,262112,0,[262111, 34687, 15583, 6277, 223, 127]⟩ = true := by decide +kernel
  have branch319 : replayAt 45 ⟨76598148845134141124119168808591409807360,76599385614952982643082787246176886669895,34688,0,[34687, 15583, 8191, 6277, 223, 127]⟩ = true := by
    apply replay_of_children (ch := [⟨10039872565429422145420547694079693266270289920,10039958071937502388011504007143650712709807545,131072,0,[131071, 34687, 15583, 8191, 6277, 223, 127]⟩,
      ⟨40159490261717688581682190776318773065081159680,40160062085906854410993945276936341381499239865,524288,0,[524287, 34687, 15583, 8191, 6277, 223, 127]⟩,
      ⟨20077293990095799998325123574757511607426744320,20077541562920941233561072447882669941932848345,262112,0,[262111, 34687, 15583, 6277, 223, 127]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch320 (replay_cons branch325 (replay_cons branch326 rfl)))
  have branch327 : replayAt 45 ⟨578796528773518219508911542168978079088640,578820352377574919524924970388983479168935,262112,0,[262111, 15583, 6277, 271, 223, 127]⟩ = true := by decide +kernel
  have branch317 : replayAt 46 ⟨2208203091707049732591073824048414720,2208302407672989380548412582413494585,15584,0,[15583, 8191, 6277, 271, 223, 127]⟩ = true := by
    apply replay_of_children (ch := [⟨289433595636226422550177228265673814179840,289444404876106391097860985589519148750535,131072,0,[131071, 15583, 8191, 6277, 271, 223, 127]⟩,
      ⟨76598148845134141124119168808591409807360,76599385614952982643082787246176886669895,34688,0,[34687, 15583, 8191, 6277, 223, 127]⟩,
      ⟨578796528773518219508911542168978079088640,578820352377574919524924970388983479168935,262112,0,[262111, 15583, 6277, 271, 223, 127]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch318 (replay_cons branch319 (replay_cons branch327 rfl)))
  have branch328 : replayAt 46 ⟨1778861756499634390589600923197112320,1778914209299816190337176612143784735,12554,0,[12553, 8191, 487, 271, 223, 127]⟩ = true := by decide +kernel
  have branch329 : replayAt 46 ⟨2321277146326032387019184508827074560,2321388804472260735594144035969675595,16382,0,[16381, 6277, 487, 271, 223, 127]⟩ = true := by decide +kernel
  have branch314 : replayAt 47 ⟨141696810299477010561542211502080,141712276690816234393147184907495,8192,0,[8191, 6277, 487, 271, 223, 127]⟩ = true := by
    apply replay_of_children (ch := [⟨18572484319573050728322460746000629760,18574369818141974658144194673010277145,131072,0,[131071, 8191, 6277, 487, 271, 223, 127]⟩,
      ⟨4915178955668258542358776232584151040,4915573741574342722395096402886279065,34688,0,[34687, 8191, 6277, 487, 223, 127]⟩,
      ⟨2208203091707049732591073824048414720,2208302407672989380548412582413494585,15584,0,[15583, 8191, 6277, 271, 223, 127]⟩,
      ⟨1778861756499634390589600923197112320,1778914209299816190337176612143784735,12554,0,[12553, 8191, 487, 271, 223, 127]⟩,
      ⟨2321277146326032387019184508827074560,2321388804472260735594144035969675595,16382,0,[16381, 6277, 487, 271, 223, 127]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch315 (replay_cons branch316 (replay_cons branch317 (replay_cons branch328 (replay_cons branch329 rfl)))))
  have branch330 : replayAt 47 ⟨599997431111847966596530301829120,600118879449925860382748919898215,34688,0,[34687, 6277, 487, 223, 127]⟩ = true := by decide +kernel
  have branch331 : replayAt 47 ⟨269556041468145719310433816412160,269601075286654789469956364596935,15584,0,[15583, 6277, 271, 223, 127]⟩ = true := by decide +kernel
  have branch332 : replayAt 47 ⟨217146210510209276195019643944960,217179124563522914215257796623585,12554,0,[12553, 487, 271, 223, 127]⟩ = true := by decide +kernel
  have branch313 : replayAt 48 ⟨17296973913510377265813258240,17300973836017120546105137945,6278,0,[6277, 487, 271, 223, 127]⟩ = true := by
    apply replay_of_children (ch := [⟨141696810299477010561542211502080,141712276690816234393147184907495,8192,0,[8191, 6277, 487, 271, 223, 127]⟩,
      ⟨599997431111847966596530301829120,600118879449925860382748919898215,34688,0,[34687, 6277, 487, 223, 127]⟩,
      ⟨269556041468145719310433816412160,269601075286654789469956364596935,15584,0,[15583, 6277, 271, 223, 127]⟩,
      ⟨217146210510209276195019643944960,217179124563522914215257796623585,12554,0,[12553, 487, 271, 223, 127]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch314 (replay_cons branch330 (replay_cons branch331 (replay_cons branch332 rfl))))
  have branch333 : replayAt 48 ⟨69187895654041509063253032960,69212164090525077908753563635,25112,0,[25111, 487, 271, 223, 127]⟩ = true := by decide +kernel
  have branch334 : replayAt 48 ⟨51086411325949253785076367360,51103609350580441619457601185,18542,0,[18541, 487, 271, 223, 43]⟩ = true := by decide +kernel
  have branch335 : replayAt 48 ⟨95571428976082823605691351040,95606002779978629979727404795,34688,0,[34687, 487, 223, 127, 73, 43]⟩ = true := by decide +kernel
  have branch336 : replayAt 48 ⟨42936610619328722413258014720,42950625344377057427107912155,15584,0,[15583, 271, 223, 127, 73, 43]⟩ = true := by decide +kernel
  have branch102 : replayAt 49 ⟨2755172652677664425902080,2756248818865241444337285,488,0,[487, 271, 223, 127, 73, 43]⟩ = true := by
    apply replay_of_children (ch := [⟨22570374370735426976989839360,22576434075325192670566701435,8192,0,[8191, 487, 271, 223, 127, 73, 43]⟩,
      ⟨15164470280337865000165048320,15167637250215423668188079355,5504,0,[5503, 487, 271, 223, 127, 73]⟩,
      ⟨25744333266620096395629035520,25751632714657950814443253755,9344,0,[9343, 487, 271, 223, 127, 43]⟩,
      ⟨17296973913510377265813258240,17300973836017120546105137945,6278,0,[6277, 487, 271, 223, 127]⟩,
      ⟨69187895654041509063253032960,69212164090525077908753563635,25112,0,[25111, 487, 271, 223, 127]⟩,
      ⟨51086411325949253785076367360,51103609350580441619457601185,18542,0,[18541, 487, 271, 223, 43]⟩,
      ⟨95571428976082823605691351040,95606002779978629979727404795,34688,0,[34687, 487, 223, 127, 73, 43]⟩,
      ⟨42936610619328722413258014720,42950625344377057427107912155,15584,0,[15583, 271, 223, 127, 73, 43]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch103 (replay_cons branch104 (replay_cons branch312 (replay_cons branch313 (replay_cons branch333 (replay_cons branch334 (replay_cons branch335 (replay_cons branch336 rfl))))))))
  have branch337 : replayAt 49 ⟨11020690610710657703608320,11041974220957055560373805,1952,0,[1951, 271, 223, 127, 73, 43]⟩ = true := by decide +kernel
  have branch338 : replayAt 49 ⟨35444618675226182921748480,35525613626318522681940735,6278,0,[6277, 271, 223, 127, 61]⟩ = true := by decide +kernel
  have branch339 : replayAt 49 ⟨10072188549952773229117440,10091153273176027710992565,1784,0,[1783, 271, 127, 73, 61, 43]⟩ = true := by decide +kernel
  have branch341 : replayAt 48 ⟨25067915797005330781820682240,25079775841377678100157259705,8192,0,[8191, 541, 223, 127, 73, 61, 43]⟩ = true := by decide +kernel
  have branch342 : replayAt 48 ⟨16842505926112956619035770880,16849469717385101035913246265,5504,0,[5503, 541, 223, 127, 73, 61]⟩ = true := by decide +kernel
  have branch344 : replayAt 47 ⟨782921146172070490977823547719680,782979888285248666080381452378855,131072,0,[131071, 1951, 541, 223, 127, 73, 43]⟩ = true := by decide +kernel
  have branch345 : replayAt 47 ⟨893019432352517903771579984117760,893087275128056788496427648183015,149504,0,[149503, 1951, 541, 223, 127, 43]⟩ = true := by decide +kernel
  have branch347 : replayAt 46 ⟨19660715822673034169435104930336604160,19661407974730879253944458650685427905,131072,0,[131071, 25111, 1951, 541, 223, 127]⟩ = true := by decide +kernel
  have branch348 : replayAt 46 ⟨10387155527408311997719132585265725440,10387450450718993489771894074082091585,69248,0,[69247, 25111, 1951, 223, 127]⟩ = true := by decide +kernel
  have branch349 : replayAt 46 ⟨20612011749700869120473903723886673920,20612744650088076774589877978856014715,137414,0,[137413, 25111, 1951, 223]⟩ = true := by decide +kernel
  have branch350 : replayAt 46 ⟨37459039619174892250554579803795619840,37460494154356175534250809297706737985,249728,0,[249727, 25111, 541, 223, 127]⟩ = true := by decide +kernel
  have branch351 : replayAt 46 ⟨7533267746324807144602736204615516160,7533440424647400927835636089570331155,50222,0,[50221, 1951, 541, 223, 127]⟩ = true := by decide +kernel
  have branch346 : replayAt 47 ⟨149999357777961991649132575457280,150005782932386868597511719989055,25112,0,[25111, 1951, 541, 223, 127]⟩ = true := by
    apply replay_of_children (ch := [⟨19660715822673034169435104930336604160,19661407974730879253944458650685427905,131072,0,[131071, 25111, 1951, 541, 223, 127]⟩,
      ⟨10387155527408311997719132585265725440,10387450450718993489771894074082091585,69248,0,[69247, 25111, 1951, 223, 127]⟩,
      ⟨20612011749700869120473903723886673920,20612744650088076774589877978856014715,137414,0,[137413, 25111, 1951, 223]⟩,
      ⟨37459039619174892250554579803795619840,37460494154356175534250809297706737985,249728,0,[249727, 25111, 541, 223, 127]⟩,
      ⟨7533267746324807144602736204615516160,7533440424647400927835636089570331155,50222,0,[50221, 1951, 541, 223, 127]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch347 (replay_cons branch348 (replay_cons branch349 (replay_cons branch350 (replay_cons branch351 rfl)))))
  have branch352 : replayAt 47 ⟨599997431111847966596530301829120,600041052853708087691221366641735,100448,0,[100447, 1951, 541, 223, 127]⟩ = true := by decide +kernel
  have branch354 : replayAt 46 ⟨14516923892322531043710804221818306560,14517230108696795517796352508556350555,131072,0,[131071, 18541, 1951, 541, 223, 43]⟩ = true := by decide +kernel
  have branch355 : replayAt 46 ⟨33985054493037292523960669356205015040,33985919899621469388722580724897120635,306848,0,[306847, 18541, 1951, 541]⟩ = true := by decide +kernel
  have branch358 : replayAt 44 ⟨527049920712828848551958030976273137096133181440,527052421688317445640498649846200762467387698395,524288,0,[524287, 131071, 69247, 18541, 1951, 223, 43]⟩ = true := by decide +kernel
  have branch360 : replayAt 43 ⟨161724214070890106520471217889007459571674274458501120,161724454437795143242450089209357165360830513089410565,524288,0,[524287, 306847, 131071, 69247, 18541, 1951]⟩ = true := by decide +kernel
  have branch361 : replayAt 43 ⟨1232515397079322647739997445708802943845064490111467520,1232519271317070327342211368199288423520908123097013765,3995648,0,[3995647, 306847, 131071, 69247, 18541]⟩ = true := by decide +kernel
  have branch362 : replayAt 43 ⟨732062659445403677977552942109396315409768731136491520,732064835330904657782311876635963250321093089658725765,2373248,0,[2373247, 306847, 131071, 69247, 1951]⟩ = true := by decide +kernel
  have branch363 : replayAt 43 ⟨683527627671321240614201075754400607480452177943592960,683529638846802555272922807602099939145087359492728485,2215904,0,[2215903, 306847, 131071, 18541, 1951]⟩ = true := by decide +kernel
  have branch359 : replayAt 44 ⟨308464458600788319626753268983855170386646794240,308465505415536038929918325667730013066947135995,306848,0,[306847, 131071, 69247, 18541, 1951]⟩ = true := by
    apply replay_of_children (ch := [⟨161724214070890106520471217889007459571674274458501120,161724454437795143242450089209357165360830513089410565,524288,0,[524287, 306847, 131071, 69247, 18541, 1951]⟩,
      ⟨1232515397079322647739997445708802943845064490111467520,1232519271317070327342211368199288423520908123097013765,3995648,0,[3995647, 306847, 131071, 69247, 18541]⟩,
      ⟨732062659445403677977552942109396315409768731136491520,732064835330904657782311876635963250321093089658725765,2373248,0,[2373247, 306847, 131071, 69247, 1951]⟩,
      ⟨683527627671321240614201075754400607480452177943592960,683529638846802555272922807602099939145087359492728485,2215904,0,[2215903, 306847, 131071, 18541, 1951]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch360 (replay_cons branch361 (replay_cons branch362 (replay_cons branch363 rfl))))
  have branch367 : replayAt 41 ⟨1860208092240088166822298435808522491353394564742176837718895493120,1860208374202394862606460585491083096774947388957657324014184567955,5955242,0,[5955241, 2373247, 524287, 249727, 131071, 223]⟩ = true := by decide +kernel
  have branch368 : replayAt 41 ⟨7440832368960352667289193743234089965413578258968707350875581972480,7440834433904337262441273425170160072872588729674671354635387237085,23820968,0,[23820967, 2373247, 524287, 249727, 131071, 223]⟩ = true := by decide +kernel
  have branch369 : replayAt 41 ⟨1310143016095067014175762346006339162514938087797322011346122833920,1310143122314319924714929596697811321387892674709692242858063665605,4194272,0,[4194271, 2373247, 524287, 249727, 69247, 223, 43]⟩ = true := by decide +kernel
  have branch370 : replayAt 41 ⟨5240602051402937336719548283759378813753380574169683342330681098240,5240603413384287495368944132583558916053943435692156904527670516165,16777184,0,[16777183, 2373247, 249727, 131071, 69247, 223, 43]⟩ = true := by decide +kernel
  have branch371 : replayAt 41 ⟨1482637741433349819082589522268706654418735490712443576125321379840,1482637902763808853176139626223242263623018842907583049087695855215,4746494,0,[4746493, 524287, 249727, 131071, 69247, 223, 43]⟩ = true := by decide +kernel
  have branch366 : replayAt 42 ⟨312364819471666838530205562730871808627322712451009856143360,312364919270671810361068609228590933057948014019526216321755,2373248,0,[2373247, 524287, 249727, 131071, 69247, 223, 43]⟩ = true := by
    apply replay_of_children (ch := [⟨1860208092240088166822298435808522491353394564742176837718895493120,1860208374202394862606460585491083096774947388957657324014184567955,5955242,0,[5955241, 2373247, 524287, 249727, 131071, 223]⟩,
      ⟨7440832368960352667289193743234089965413578258968707350875581972480,7440834433904337262441273425170160072872588729674671354635387237085,23820968,0,[23820967, 2373247, 524287, 249727, 131071, 223]⟩,
      ⟨1310143016095067014175762346006339162514938087797322011346122833920,1310143122314319924714929596697811321387892674709692242858063665605,4194272,0,[4194271, 2373247, 524287, 249727, 69247, 223, 43]⟩,
      ⟨5240602051402937336719548283759378813753380574169683342330681098240,5240603413384287495368944132583558916053943435692156904527670516165,16777184,0,[16777183, 2373247, 249727, 131071, 69247, 223, 43]⟩,
      ⟨1482637741433349819082589522268706654418735490712443576125321379840,1482637902763808853176139626223242263623018842907583049087695855215,4746494,0,[4746493, 524287, 249727, 131071, 69247, 223, 43]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch367 (replay_cons branch368 (replay_cons branch369 (replay_cons branch370 (replay_cons branch371 rfl)))))
  have branch372 : replayAt 42 ⟨1249459277886667354120822250923487234509290849804039424573440,1249460071940347574319626679308782722658325482158088136551515,9492992,0,[9492991, 524287, 249727, 131071, 69247, 223, 43]⟩ = true := by decide +kernel
  have branch373 : replayAt 42 ⟨839480452330104628549927449839217985685929789712088988385280,839480942647364427587757523648698814708160339847467296450995,6378104,0,[6378103, 524287, 249727, 131071, 69247, 223]⟩ = true := by decide +kernel
  have branch375 : replayAt 41 ⟨2768681811706177736665746509110359056898075631244170177069983989760,2768682321792832010977583717560369561486751410890553976048911743045,9492992,0,[9492991, 2215903, 524287, 249727, 131071, 223, 43]⟩ = true := by decide +kernel
  have branch376 : replayAt 41 ⟨1860208092240088166822298435808522491353394564742176837718895493120,1860208339255122777184994659925722649608256621549022324607649173485,6378104,0,[6378103, 2215903, 524287, 249727, 131071, 223]⟩ = true := by decide +kernel
  have branch378 : replayAt 40 ⟨143021492128890997762831842928795703130178563076483145815321818053832867840,143021498221860622217975520296564558522230601390028163510709347036812311835,116916224,0,[116916223, 4194271, 2215903, 524287, 249727, 18541, 43]⟩ = true := by decide +kernel
  have branch379 : replayAt 40 ⟨185801673595975896126728223076149182436704087584155970190714814219178475520,185801681877361840259102449007119220811610654033709405628691310197572672795,151887872,0,[151887871, 4194271, 2215903, 524287, 249727, 223, 43]⟩ = true := by decide +kernel
  have branch380 : replayAt 40 ⟨156409088446221457216572255286046824882593986570736873576858847994015907840,156409095224032362315613844570225045557184610309837933806326945750815191835,127860224,0,[127860223, 4194271, 2215903, 524287, 18541, 223, 43]⟩ = true := by decide +kernel
  have branch383 : replayAt 38 ⟨728904911933187174378689655471501360864308224643334319281033095338786845295524562222448640,728904916463632979901491224342124263789976106319277993143228413460915261845626714169188595,151887872,0,[151887871, 116916223, 33554167, 2215903, 524287, 249727, 43]⟩ = true := by decide +kernel
  have branch384 : replayAt 38 ⟨2915619647732748697514758621886005443457232898573337277124132381355147381182098248889794560,2915619680251433627385508003246080084988354594085708407227225053268604204184973233579753715,607551488,0,[607551487, 116916223, 33554167, 2215903, 524287, 249727, 43]⟩ = true := by decide +kernel
  have branch385 : replayAt 38 ⟨613597017900662833369515639636250810179335998649971514316563803865990313747625068598394880,613597020955257738785206792298293763442751594817301727813971767930362439300273181447317235,127860224,0,[127860223, 116916223, 33554167, 2215903, 524287, 18541, 43]⟩ = true := by decide +kernel
  have branch386 : replayAt 38 ⟨3658111741056026706253004657331189684024912118339984552194153350155654973405024298561699840,3658111783078029977403001674967408177309928440822764072436714819091649329159377709627676795,762270632,0,[762270631, 116916223, 33554167, 524287, 249727, 18541]⟩ = true := by decide +kernel
  have branch387 : replayAt 38 ⟨5152811072025859769261508687853781063582116683371471330848504752458355676366143680183009280,5152811133178845975362180058459256838754589525639751609422517497779495137839051820898775635,1073733344,0,[1073733343, 116916223, 2215903, 524287, 249727, 18541, 43]⟩ = true := by decide +kernel
  have branch382 : replayAt 39 ⟨4798967174503486192621683813382423060508137375466912323855805257043741091425157120,4798967235926514368625861009942816722936198811551437133141647718934155458967666445,116916224,0,[116916223, 33554167, 2215903, 524287, 249727, 18541, 43]⟩ = true := by
    apply replay_of_children (ch := [⟨728904911933187174378689655471501360864308224643334319281033095338786845295524562222448640,728904916463632979901491224342124263789976106319277993143228413460915261845626714169188595,151887872,0,[151887871, 116916223, 33554167, 2215903, 524287, 249727, 43]⟩,
      ⟨2915619647732748697514758621886005443457232898573337277124132381355147381182098248889794560,2915619680251433627385508003246080084988354594085708407227225053268604204184973233579753715,607551488,0,[607551487, 116916223, 33554167, 2215903, 524287, 249727, 43]⟩,
      ⟨613597017900662833369515639636250810179335998649971514316563803865990313747625068598394880,613597020955257738785206792298293763442751594817301727813971767930362439300273181447317235,127860224,0,[127860223, 116916223, 33554167, 2215903, 524287, 18541, 43]⟩,
      ⟨3658111741056026706253004657331189684024912118339984552194153350155654973405024298561699840,3658111783078029977403001674967408177309928440822764072436714819091649329159377709627676795,762270632,0,[762270631, 116916223, 33554167, 524287, 249727, 18541]⟩,
      ⟨5152811072025859769261508687853781063582116683371471330848504752458355676366143680183009280,5152811133178845975362180058459256838754589525639751609422517497779495137839051820898775635,1073733344,0,[1073733343, 116916223, 2215903, 524287, 249727, 18541, 43]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch383 (replay_cons branch384 (replay_cons branch385 (replay_cons branch386 (replay_cons branch387 rfl)))))
  have branch388 : replayAt 39 ⟨6234420570520539342586788087438586460543818321085483561982236916399103389581967360,6234420662593872707481246844093862524022659424426309025935848213818156457599786765,151887872,0,[151887871, 33554167, 2215903, 524287, 249727, 223, 43]⟩ = true := by decide +kernel
  have branch389 : replayAt 39 ⟨24937682282082157370347152349754345842175273284341934247928947665596413558327869440,24937682773514105287043937463204572431221581577140996140691485160862613601407336205,607551488,0,[607551487, 33554167, 2215903, 524287, 249727, 223, 43]⟩ = true := by decide +kernel
  have branch390 : replayAt 39 ⟨5248176830451373740649677838006903217977138901184248939792682697877672766335877120,5248176901466084298542613648221374406208380464166223773872439994322793332968626445,127860224,0,[127860223, 33554167, 2215903, 524287, 18541, 223, 43]⟩ = true := by decide +kernel
  have branch391 : replayAt 39 ⟨31288315820531688623924466268523944837843139018413599742959140984194417477979996160,31288316447564594841581579957192152686201028242443001878676108268496231948575500165,762270632,0,[762270631, 33554167, 524287, 249727, 18541, 223]⟩ = true := by decide +kernel
  have branch381 : replayAt 40 ⟨41046203942606683847587173302675452985106133563353126456220526391989370880,41046204819039650028943040778376981293145253345649364101863329257002729715,33554168,0,[33554167, 2215903, 524287, 249727, 18541, 223, 43]⟩ = true := by
    apply replay_of_children (ch := [⟨4798967174503486192621683813382423060508137375466912323855805257043741091425157120,4798967235926514368625861009942816722936198811551437133141647718934155458967666445,116916224,0,[116916223, 33554167, 2215903, 524287, 249727, 18541, 43]⟩,
      ⟨6234420570520539342586788087438586460543818321085483561982236916399103389581967360,6234420662593872707481246844093862524022659424426309025935848213818156457599786765,151887872,0,[151887871, 33554167, 2215903, 524287, 249727, 223, 43]⟩,
      ⟨24937682282082157370347152349754345842175273284341934247928947665596413558327869440,24937682773514105287043937463204572431221581577140996140691485160862613601407336205,607551488,0,[607551487, 33554167, 2215903, 524287, 249727, 223, 43]⟩,
      ⟨5248176830451373740649677838006903217977138901184248939792682697877672766335877120,5248176901466084298542613648221374406208380464166223773872439994322793332968626445,127860224,0,[127860223, 33554167, 2215903, 524287, 18541, 223, 43]⟩,
      ⟨31288315820531688623924466268523944837843139018413599742959140984194417477979996160,31288316447564594841581579957192152686201028242443001878676108268496231948575500165,762270632,0,[762270631, 33554167, 524287, 249727, 18541, 223]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch382 (replay_cons branch388 (replay_cons branch389 (replay_cons branch390 (replay_cons branch391 rfl)))))
  have branch377 : replayAt 41 ⟨1223281827241452800963122474164027937903456094138681264760328028160,1223281889818324204828063255999679005386879470011857665900730876645,4194272,0,[4194271, 2215903, 524287, 249727, 18541, 223, 43]⟩ = true := by
    apply replay_of_children (ch := [⟨143021492128890997762831842928795703130178563076483145815321818053832867840,143021498221860622217975520296564558522230601390028163510709347036812311835,116916224,0,[116916223, 4194271, 2215903, 524287, 249727, 18541, 43]⟩,
      ⟨185801673595975896126728223076149182436704087584155970190714814219178475520,185801681877361840259102449007119220811610654033709405628691310197572672795,151887872,0,[151887871, 4194271, 2215903, 524287, 249727, 223, 43]⟩,
      ⟨156409088446221457216572255286046824882593986570736873576858847994015907840,156409095224032362315613844570225045557184610309837933806326945750815191835,127860224,0,[127860223, 4194271, 2215903, 524287, 18541, 223, 43]⟩,
      ⟨41046203942606683847587173302675452985106133563353126456220526391989370880,41046204819039650028943040778376981293145253345649364101863329257002729715,33554168,0,[33554167, 2215903, 524287, 249727, 18541, 223, 43]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch378 (replay_cons branch379 (replay_cons branch380 (replay_cons branch381 rfl))))
  have branch392 : replayAt 41 ⟨4893155307878474755350554986320663727900063974698345051593396715520,4893156433160342271095477803289883418270698928927565298181596218085,16777184,0,[16777183, 2215903, 249727, 131071, 18541, 223, 43]⟩ = true := by decide +kernel
  have branch374 : replayAt 42 ⟨291655340245328104844684005749752981662480662708255750881280,291655424701533163886659506741381042232816971056914936087995,2215904,0,[2215903, 524287, 249727, 131071, 18541, 223, 43]⟩ = true := by
    apply replay_of_children (ch := [⟨2768681811706177736665746509110359056898075631244170177069983989760,2768682321792832010977583717560369561486751410890553976048911743045,9492992,0,[9492991, 2215903, 524287, 249727, 131071, 223, 43]⟩,
      ⟨1860208092240088166822298435808522491353394564742176837718895493120,1860208339255122777184994659925722649608256621549022324607649173485,6378104,0,[6378103, 2215903, 524287, 249727, 131071, 223]⟩,
      ⟨1223281827241452800963122474164027937903456094138681264760328028160,1223281889818324204828063255999679005386879470011857665900730876645,4194272,0,[4194271, 2215903, 524287, 249727, 18541, 223, 43]⟩,
      ⟨4893155307878474755350554986320663727900063974698345051593396715520,4893156433160342271095477803289883418270698928927565298181596218085,16777184,0,[16777183, 2215903, 249727, 131071, 18541, 223, 43]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch375 (replay_cons branch376 (replay_cons branch377 (replay_cons branch392 rfl))))
  have branch393 : replayAt 42 ⟨783823726909319281770088265452461138217916781028437330493440,783824175992804315187783060714322233115620661885449480822765,5955242,0,[5955241, 524287, 249727, 131071, 18541, 223]⟩ = true := by decide +kernel
  have branch394 : replayAt 42 ⟨3135294907637277127080353061809844552871667124113749321973760,3135297098828877593626484485251707922889016073621781194555555,23820968,0,[23820967, 524287, 249727, 131071, 18541, 223]⟩ = true := by decide +kernel
  have branch395 : replayAt 42 ⟨552046400584796453710595077297585065915967521218735678423040,552046677954009812175019960711131762259845972505049934902715,4194272,0,[4194271, 524287, 249727, 69247, 18541, 223, 43]⟩ = true := by decide +kernel
  have branch396 : replayAt 42 ⟨2208198237774955393081358662794355589366716236217067639930880,2208199742118830233586703841860353733114986950659647691339195,16777184,0,[16777183, 249727, 131071, 69247, 18541, 223, 43]⟩ = true := by decide +kernel
  have branch365 : replayAt 43 ⟨131619122599773322691183375159642737980743147134648320,131619220110958450747464806330142177808693327757088165,524288,0,[524287, 249727, 131071, 69247, 18541, 223, 43]⟩ = true := by
    apply replay_of_children (ch := [⟨312364819471666838530205562730871808627322712451009856143360,312364919270671810361068609228590933057948014019526216321755,2373248,0,[2373247, 524287, 249727, 131071, 69247, 223, 43]⟩,
      ⟨1249459277886667354120822250923487234509290849804039424573440,1249460071940347574319626679308782722658325482158088136551515,9492992,0,[9492991, 524287, 249727, 131071, 69247, 223, 43]⟩,
      ⟨839480452330104628549927449839217985685929789712088988385280,839480942647364427587757523648698814708160339847467296450995,6378104,0,[6378103, 524287, 249727, 131071, 69247, 223]⟩,
      ⟨291655340245328104844684005749752981662480662708255750881280,291655424701533163886659506741381042232816971056914936087995,2215904,0,[2215903, 524287, 249727, 131071, 18541, 223, 43]⟩,
      ⟨783823726909319281770088265452461138217916781028437330493440,783824175992804315187783060714322233115620661885449480822765,5955242,0,[5955241, 524287, 249727, 131071, 18541, 223]⟩,
      ⟨3135294907637277127080353061809844552871667124113749321973760,3135297098828877593626484485251707922889016073621781194555555,23820968,0,[23820967, 524287, 249727, 131071, 18541, 223]⟩,
      ⟨552046400584796453710595077297585065915967521218735678423040,552046677954009812175019960711131762259845972505049934902715,4194272,0,[4194271, 524287, 249727, 69247, 18541, 223, 43]⟩,
      ⟨2208198237774955393081358662794355589366716236217067639930880,2208199742118830233586703841860353733114986950659647691339195,16777184,0,[16777183, 249727, 131071, 69247, 18541, 223, 43]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch366 (replay_cons branch372 (replay_cons branch373 (replay_cons branch374 (replay_cons branch393 (replay_cons branch394 (replay_cons branch395 (replay_cons branch396 rfl))))))))
  have branch397 : replayAt 43 ⟨595788611358007123051081777059310548071523117925662720,595789938088626668906664878642024183429968727089411365,2373248,0,[2373247, 249727, 131071, 69247, 223, 43]⟩ = true := by decide +kernel
  have branch398 : replayAt 43 ⟨556288414469391069115989696025377238583527875343810560,556289636595096128430915713609875969140598510084962885,2215904,0,[2215903, 249727, 131071, 18541, 223, 43]⟩ = true := by decide +kernel
  have branch399 : replayAt 43 ⟨1495025113886488498249222308068201328693231164986490880,1495028821986439326528758219666560935357200658962456595,5955242,0,[5955241, 249727, 131071, 18541, 223]⟩ = true := by decide +kernel
  have branch400 : replayAt 43 ⟨1052944947404473216458501963229341632682738344609710080,1052947484782208622710500090048259373701514575995685445,4194272,0,[4194271, 249727, 69247, 18541, 223, 43]⟩ = true := by decide +kernel
  have branch364 : replayAt 44 ⟨251043553542658467657438993758473850213514608640,251044218359330768734423715121950721281842440795,249728,0,[249727, 131071, 69247, 18541, 223, 43]⟩ = true := by
    apply replay_of_children (ch := [⟨131619122599773322691183375159642737980743147134648320,131619220110958450747464806330142177808693327757088165,524288,0,[524287, 249727, 131071, 69247, 18541, 223, 43]⟩,
      ⟨595788611358007123051081777059310548071523117925662720,595789938088626668906664878642024183429968727089411365,2373248,0,[2373247, 249727, 131071, 69247, 223, 43]⟩,
      ⟨556288414469391069115989696025377238583527875343810560,556289636595096128430915713609875969140598510084962885,2215904,0,[2215903, 249727, 131071, 18541, 223, 43]⟩,
      ⟨1495025113886488498249222308068201328693231164986490880,1495028821986439326528758219666560935357200658962456595,5955242,0,[5955241, 249727, 131071, 18541, 223]⟩,
      ⟨1052944947404473216458501963229341632682738344609710080,1052947484782208622710500090048259373701514575995685445,4194272,0,[4194271, 249727, 69247, 18541, 223, 43]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch365 (replay_cons branch397 (replay_cons branch398 (replay_cons branch399 (replay_cons branch400 rfl)))))
  have branch401 : replayAt 44 ⟨2385750141586074140869593225666767635473487626240,2385765007742961990119870413059157333528087579995,2373248,0,[2373247, 131071, 69247, 1951, 223, 43]⟩ = true := by decide +kernel
  have branch402 : replayAt 44 ⟨2227577261938553422587734238953490351836910059520,2227591075835196548354465931236414040694832797755,2215904,0,[2215903, 131071, 18541, 1951, 223, 43]⟩ = true := by decide +kernel
  have branch357 : replayAt 45 ⟨1005267945695550629714885770752474092666880,1005274633336926999220844022160001606882085,131072,0,[131071, 69247, 18541, 1951, 223, 43]⟩ = true := by
    apply replay_of_children (ch := [⟨527049920712828848551958030976273137096133181440,527052421688317445640498649846200762467387698395,524288,0,[524287, 131071, 69247, 18541, 1951, 223, 43]⟩,
      ⟨308464458600788319626753268983855170386646794240,308465505415536038929918325667730013066947135995,306848,0,[306847, 131071, 69247, 18541, 1951]⟩,
      ⟨251043553542658467657438993758473850213514608640,251044218359330768734423715121950721281842440795,249728,0,[249727, 131071, 69247, 18541, 223, 43]⟩,
      ⟨2385750141586074140869593225666767635473487626240,2385765007742961990119870413059157333528087579995,2373248,0,[2373247, 131071, 69247, 1951, 223, 43]⟩,
      ⟨2227577261938553422587734238953490351836910059520,2227591075835196548354465931236414040694832797755,2215904,0,[2215903, 131071, 18541, 1951, 223, 43]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch358 (replay_cons branch359 (replay_cons branch364 (replay_cons branch401 (replay_cons branch402 rfl)))))
  have branch403 : replayAt 45 ⟨4021071782782202518859543083009896370667520,4021121542433623346434364961327835771966245,524288,0,[524287, 69247, 18541, 1951, 223, 43]⟩ = true := by decide +kernel
  have branch404 : replayAt 45 ⟨2353397053533846432699228431578484881489920,2353422995289087890760872547456950912611845,306848,0,[306847, 69247, 18541, 1951]⟩ = true := by decide +kernel
  have branch405 : replayAt 45 ⟨1915310314503925076732170057361403276165120,1915329999460832439932736571186232814900645,249728,0,[249727, 69247, 18541, 223, 43]⟩ = true := by decide +kernel
  have branch406 : replayAt 45 ⟨1062191611260678015989176864125008750837760,1062199111891501788367315051849799746259055,138494,0,[138493, 18541, 1951, 223, 43]⟩ = true := by decide +kernel
  have branch356 : replayAt 46 ⟨7669585767330555951804243246097367040,7669695305116516996290895943114812635,69248,0,[69247, 18541, 1951, 223, 43]⟩ = true := by
    apply replay_of_children (ch := [⟨1005267945695550629714885770752474092666880,1005274633336926999220844022160001606882085,131072,0,[131071, 69247, 18541, 1951, 223, 43]⟩,
      ⟨4021071782782202518859543083009896370667520,4021121542433623346434364961327835771966245,524288,0,[524287, 69247, 18541, 1951, 223, 43]⟩,
      ⟨2353397053533846432699228431578484881489920,2353422995289087890760872547456950912611845,306848,0,[306847, 69247, 18541, 1951]⟩,
      ⟨1915310314503925076732170057361403276165120,1915329999460832439932736571186232814900645,249728,0,[249727, 69247, 18541, 223, 43]⟩,
      ⟨1062191611260678015989176864125008750837760,1062199111891501788367315051849799746259055,138494,0,[138493, 18541, 1951, 223, 43]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch357 (replay_cons branch403 (replay_cons branch404 (replay_cons branch405 (replay_cons branch406 rfl)))))
  have branch407 : replayAt 46 ⟨20612011749700869120473903723886673920,20612493037504861763841388185791384115,186104,0,[186103, 18541, 1951, 223]⟩ = true := by decide +kernel
  have branch408 : replayAt 46 ⟨27658709486251228580351346715593277440,27659393178922299015592539332913091035,249728,0,[249727, 18541, 541, 223, 43]⟩ = true := by decide +kernel
  have branch353 : replayAt 47 ⟨110755339754657982206045564436480,110758521020643739025385878711205,18542,0,[18541, 1951, 541, 223, 43]⟩ = true := by
    apply replay_of_children (ch := [⟨14516923892322531043710804221818306560,14517230108696795517796352508556350555,131072,0,[131071, 18541, 1951, 541, 223, 43]⟩,
      ⟨33985054493037292523960669356205015040,33985919899621469388722580724897120635,306848,0,[306847, 18541, 1951, 541]⟩,
      ⟨7669585767330555951804243246097367040,7669695305116516996290895943114812635,69248,0,[69247, 18541, 1951, 223, 43]⟩,
      ⟨20612011749700869120473903723886673920,20612493037504861763841388185791384115,186104,0,[186103, 18541, 1951, 223]⟩,
      ⟨27658709486251228580351346715593277440,27659393178922299015592539332913091035,249728,0,[249727, 18541, 541, 223, 43]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch354 (replay_cons branch355 (replay_cons branch356 (replay_cons branch407 (replay_cons branch408 rfl)))))
  have branch409 : replayAt 47 ⟨443021359018631928824182257745920,443052005206735569402718001530335,74168,0,[74167, 1951, 541, 223, 43]⟩ = true := by decide +kernel
  have branch410 : replayAt 47 ⟨413633144608486460565432167301120,413661361583329755476559837285735,69248,0,[69247, 1951, 223, 127, 73, 43]⟩ = true := by decide +kernel
  have branch411 : replayAt 47 ⟨1111639076135307362769598949621760,1111724989887539062825165211466015,186104,0,[186103, 1951, 223, 127, 73]⟩ = true := by decide +kernel
  have branch412 : replayAt 47 ⟨820803271332465320184529456988160,820865144760785184763246305557565,137414,0,[137413, 1951, 223, 73, 43]⟩ = true := by decide +kernel
  have branch415 : replayAt 45 ⟨6406711934689568999699576223332442015006720,6406769899591593268506998222817966390865695,524288,0,[524287, 131071, 15607, 541, 223, 127, 73, 43]⟩ = true := by decide +kernel
  have branch417 : replayAt 44 ⟨957829061083829323731085443693093411011564666880,957831320298641968421601755305954429333593999585,524288,0,[524287, 149503, 131071, 15607, 541, 223, 127, 43]⟩ = true := by decide +kernel
  have branch418 : replayAt 44 ⟨1277027466449900375218617580080074003304236974080,1277031087377701194995257517678579266289622937185,699008,0,[699007, 149503, 131071, 15607, 541, 223]⟩ = true := by decide +kernel
  have branch419 : replayAt 44 ⟨560584891768361778885338032200504926647332372480,560585456323878700185705985100462530594360184385,306848,0,[306847, 149503, 131071, 15607, 541, 127]⟩ = true := by decide +kernel
  have branch422 : replayAt 42 ⟨5350071020535624876630173737823803311086341426871994270351360,5350072448784374584220331692459719854541851891638745016630785,11184128,0,[11184127, 524287, 499423, 149503, 131071, 541, 223]⟩ = true := by decide +kernel
  have branch424 : replayAt 41 ⟨23710829953923260893240721343796654827910846152194038990930622545920,23710830933666454972943145638193151091468251684848896515600493748735,11184128,0,[11184127, 4431871, 524287, 499423, 149503, 131071, 223]⟩ = true := by decide +kernel
  have branch425 : replayAt 41 ⟨247867397987469532663125123617407696541983956260108642723722281615360,247867428271857558237319710492957364493696782181203710072486686358015,116916224,0,[116916223, 4431871, 524287, 499423, 149503, 131071, 127, 43]⟩ = true := by decide +kernel
  have branch426 : replayAt 41 ⟨142272577956906964316881275739460325258611175426397403615650413281280,142272594436574815115204264090705067033151942876111933397358140717055,67108352,0,[67108351, 4431871, 524287, 499423, 149503, 223, 127, 43]⟩ = true := by decide +kernel
  have branch427 : replayAt 41 ⟨70580536720809314329077820386372895733764137809189336949951572213760,70580543827966584244996262266203919761564497036227777350074498680065,33292034,0,[33292033, 4431871, 524287, 499423, 149503, 223, 43]⟩ = true := by decide +kernel
  have branch428 : replayAt 41 ⟨322024001689806438346853884725802260786442154096245040993922680094720,322024041668904516234354530759637625727664876183715753955161026979335,151895048,0,[151895047, 4431871, 524287, 499423, 131071, 223, 43]⟩ = true := by decide +kernel
  have branch429 : replayAt 41 ⟨135526160823088911429739983241198461180641349087474861918233202524160,135526176420777885918447158096198446091841190391135713323755970783615,63926144,0,[63926143, 4431871, 524287, 149503, 131071, 223, 127, 43]⟩ = true := by decide +kernel
  have branch430 : replayAt 41 ⟨35568348013334796408437380033347591929594207209632382234360817909760,35568350543246064359098139977095957977606352038631916839847387150815,16777184,0,[16777183, 4431871, 499423, 149503, 131071, 223, 127, 43]⟩ = true := by decide +kernel
  have branch431 : replayAt 41 ⟨300664197430426650848595864260933850338846106617865168286413572014080,300664234617094941902046123469696415363982960363451090848200446130655,141819872,0,[141819871, 524287, 499423, 149503, 131071, 223, 127, 43]⟩ = true := by decide +kernel
  have branch423 : replayAt 42 ⟨2120042792243012677719775859485572306389094094076358835568640,2120043069402417817049390232978680507782882980929034203170305,4431872,0,[4431871, 524287, 499423, 149503, 131071, 223, 127, 43]⟩ = true := by
    apply replay_of_children (ch := [⟨23710829953923260893240721343796654827910846152194038990930622545920,23710830933666454972943145638193151091468251684848896515600493748735,11184128,0,[11184127, 4431871, 524287, 499423, 149503, 131071, 223]⟩,
      ⟨247867397987469532663125123617407696541983956260108642723722281615360,247867428271857558237319710492957364493696782181203710072486686358015,116916224,0,[116916223, 4431871, 524287, 499423, 149503, 131071, 127, 43]⟩,
      ⟨142272577956906964316881275739460325258611175426397403615650413281280,142272594436574815115204264090705067033151942876111933397358140717055,67108352,0,[67108351, 4431871, 524287, 499423, 149503, 223, 127, 43]⟩,
      ⟨70580536720809314329077820386372895733764137809189336949951572213760,70580543827966584244996262266203919761564497036227777350074498680065,33292034,0,[33292033, 4431871, 524287, 499423, 149503, 223, 43]⟩,
      ⟨322024001689806438346853884725802260786442154096245040993922680094720,322024041668904516234354530759637625727664876183715753955161026979335,151895048,0,[151895047, 4431871, 524287, 499423, 131071, 223, 43]⟩,
      ⟨135526160823088911429739983241198461180641349087474861918233202524160,135526176420777885918447158096198446091841190391135713323755970783615,63926144,0,[63926143, 4431871, 524287, 149503, 131071, 223, 127, 43]⟩,
      ⟨35568348013334796408437380033347591929594207209632382234360817909760,35568350543246064359098139977095957977606352038631916839847387150815,16777184,0,[16777183, 4431871, 499423, 149503, 131071, 223, 127, 43]⟩,
      ⟨300664197430426650848595864260933850338846106617865168286413572014080,300664234617094941902046123469696415363982960363451090848200446130655,141819872,0,[141819871, 524287, 499423, 149503, 131071, 223, 127, 43]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch424 (replay_cons branch425 (replay_cons branch426 (replay_cons branch427 (replay_cons branch428 (replay_cons branch429 (replay_cons branch430 (replay_cons branch431 rfl))))))))
  have branch432 : replayAt 42 ⟨19852627280095945865873955777936672701137718035252153197527040,19852633876639459426316740828508482914208110552447308577190905,41501192,0,[41501191, 524287, 499423, 149503, 131071, 127]⟩ = true := by decide +kernel
  have branch433 : replayAt 42 ⟨2006383785972763940340578368174051581061727067963568831856640,2006384022627361757581293097625297142461732388714428108662305,4194272,0,[4194271, 524287, 499423, 149503, 541, 223, 127, 43]⟩ = true := by decide +kernel
  have branch434 : replayAt 42 ⟨15925671301158813776453340797381534424677458601960827602862080,15925676498247937326017896790363239309439398627854415742262015,33292034,0,[33292033, 524287, 499423, 149503, 541, 223, 43]⟩ = true := by decide +kernel
  have branch435 : replayAt 42 ⟨8025581066721872023478426279763402898277343571662805747630080,8025583448445603303683284097640919146249146700937801853855265,16777184,0,[16777183, 499423, 149503, 131071, 541, 223, 127, 43]⟩ = true := by decide +kernel
  have branch421 : replayAt 43 ⟨478362821002730376175073616630979483701039672191877120,478362991477508667795021613440165678961071516054739455,524288,0,[524287, 499423, 149503, 131071, 541, 223, 127, 43]⟩ = true := by
    apply replay_of_children (ch := [⟨5350071020535624876630173737823803311086341426871994270351360,5350072448784374584220331692459719854541851891638745016630785,11184128,0,[11184127, 524287, 499423, 149503, 131071, 541, 223]⟩,
      ⟨2120042792243012677719775859485572306389094094076358835568640,2120043069402417817049390232978680507782882980929034203170305,4431872,0,[4431871, 524287, 499423, 149503, 131071, 223, 127, 43]⟩,
      ⟨19852627280095945865873955777936672701137718035252153197527040,19852633876639459426316740828508482914208110552447308577190905,41501192,0,[41501191, 524287, 499423, 149503, 131071, 127]⟩,
      ⟨2006383785972763940340578368174051581061727067963568831856640,2006384022627361757581293097625297142461732388714428108662305,4194272,0,[4194271, 524287, 499423, 149503, 541, 223, 127, 43]⟩,
      ⟨15925671301158813776453340797381534424677458601960827602862080,15925676498247937326017896790363239309439398627854415742262015,33292034,0,[33292033, 524287, 499423, 149503, 541, 223, 43]⟩,
      ⟨8025581066721872023478426279763402898277343571662805747630080,8025583448445603303683284097640919146249146700937801853855265,16777184,0,[16777183, 499423, 149503, 131071, 541, 223, 127, 43]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch422 (replay_cons branch423 (replay_cons branch432 (replay_cons branch433 (replay_cons branch434 (replay_cons branch435 rfl))))))
  have branch436 : replayAt 43 ⟨637778165404275044993182866313910879026215246542929920,637778696751433663908116495251589092908162356157744255,699008,0,[699007, 499423, 149503, 131071, 541, 223]⟩ = true := by decide +kernel
  have branch437 : replayAt 43 ⟨4043660721288705211104919165583748448160350978996961280,4043668962614785064381512860282022075281063579545238015,4431872,0,[4431871, 499423, 149503, 131071, 223, 127, 43]⟩ = true := by decide +kernel
  have branch438 : replayAt 43 ⟨3826873371072318916970402466152289545176939140250337280,3826881121651617830656287677598905070050816420613954015,4194272,0,[4194271, 499423, 149503, 541, 223, 127, 43]⟩ = true := by decide +kernel
  have branch420 : replayAt 44 ⟨912404672627888443327090485822638480569915146240,912406738060468155409196896814465510228312958465,499424,0,[499423, 149503, 131071, 541, 223, 127, 43]⟩ = true := by
    apply replay_of_children (ch := [⟨478362821002730376175073616630979483701039672191877120,478362991477508667795021613440165678961071516054739455,524288,0,[524287, 499423, 149503, 131071, 541, 223, 127, 43]⟩,
      ⟨637778165404275044993182866313910879026215246542929920,637778696751433663908116495251589092908162356157744255,699008,0,[699007, 499423, 149503, 131071, 541, 223]⟩,
      ⟨4043660721288705211104919165583748448160350978996961280,4043668962614785064381512860282022075281063579545238015,4431872,0,[4431871, 499423, 149503, 131071, 223, 127, 43]⟩,
      ⟨3826873371072318916970402466152289545176939140250337280,3826881121651617830656287677598905070050816420613954015,4194272,0,[4194271, 499423, 149503, 541, 223, 127, 43]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch421 (replay_cons branch436 (replay_cons branch437 (replay_cons branch438 rfl))))
  have branch439 : replayAt 44 ⟨7662574027424230547531561290911709379559130398720,7662604889345540414951429304615336238120423810305,4194272,0,[4194271, 149503, 15607, 541, 223, 127, 43]⟩ = true := by decide +kernel
  have branch416 : replayAt 45 ⟨1826913950126322410070582282434641668341760,1826921743813296855389513291967861933127455,149504,0,[149503, 131071, 15607, 541, 223, 127, 43]⟩ = true := by
    apply replay_of_children (ch := [⟨957829061083829323731085443693093411011564666880,957831320298641968421601755305954429333593999585,524288,0,[524287, 149503, 131071, 15607, 541, 223, 127, 43]⟩,
      ⟨1277027466449900375218617580080074003304236974080,1277031087377701194995257517678579266289622937185,699008,0,[699007, 149503, 131071, 15607, 541, 223]⟩,
      ⟨560584891768361778885338032200504926647332372480,560585456323878700185705985100462530594360184385,306848,0,[306847, 149503, 131071, 15607, 541, 127]⟩,
      ⟨912404672627888443327090485822638480569915146240,912406738060468155409196896814465510228312958465,499424,0,[499423, 149503, 131071, 541, 223, 127, 43]⟩,
      ⟨7662574027424230547531561290911709379559130398720,7662604889345540414951429304615336238120423810305,4194272,0,[4194271, 149503, 15607, 541, 223, 127, 43]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch417 (replay_cons branch418 (replay_cons branch419 (replay_cons branch420 (replay_cons branch439 rfl)))))
  have branch440 : replayAt 45 ⟨8541761200034115309413912537992789512683520,8541842554180860551261563431359767137044895,699008,0,[699007, 131071, 15607, 541, 223, 73]⟩ = true := by decide +kernel
  have branch441 : replayAt 45 ⟨3749631392928361641730910425142504057733120,3749660249786818325958047564934901176527295,306848,0,[306847, 131071, 15607, 541, 127, 73]⟩ = true := by decide +kernel
  have branch442 : replayAt 45 ⟨2274159847056326959839038721975442483445760,2274172540276021114483017679746192446578455,186104,0,[186103, 131071, 15607, 223, 127, 73]⟩ = true := by decide +kernel
  have branch443 : replayAt 45 ⟨1679176166140427464532313474946983694172160,1679182341375200235377478645841085542208805,137414,0,[137413, 131071, 15607, 223, 73, 43]⟩ = true := by decide +kernel
  have branch444 : replayAt 45 ⟨6102878000775152794086382209323084871106560,6102932637207736001345771635448556284678655,499424,0,[499423, 131071, 541, 223, 127, 73, 43]⟩ = true := by decide +kernel
  have branch414 : replayAt 46 ⟨12219833249453676223181869932808765440,12219967116467875931516513327276789985,131072,0,[131071, 15607, 541, 223, 127, 73, 43]⟩ = true := by
    apply replay_of_children (ch := [⟨6406711934689568999699576223332442015006720,6406769899591593268506998222817966390865695,524288,0,[524287, 131071, 15607, 541, 223, 127, 73, 43]⟩,
      ⟨1826913950126322410070582282434641668341760,1826921743813296855389513291967861933127455,149504,0,[149503, 131071, 15607, 541, 223, 127, 43]⟩,
      ⟨8541761200034115309413912537992789512683520,8541842554180860551261563431359767137044895,699008,0,[699007, 131071, 15607, 541, 223, 73]⟩,
      ⟨3749631392928361641730910425142504057733120,3749660249786818325958047564934901176527295,306848,0,[306847, 131071, 15607, 541, 127, 73]⟩,
      ⟨2274159847056326959839038721975442483445760,2274172540276021114483017679746192446578455,186104,0,[186103, 131071, 15607, 223, 127, 73]⟩,
      ⟨1679176166140427464532313474946983694172160,1679182341375200235377478645841085542208805,137414,0,[137413, 131071, 15607, 223, 73, 43]⟩,
      ⟨6102878000775152794086382209323084871106560,6102932637207736001345771635448556284678655,499424,0,[499423, 131071, 541, 223, 127, 73, 43]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch415 (replay_cons branch416 (replay_cons branch440 (replay_cons branch441 (replay_cons branch442 (replay_cons branch443 (replay_cons branch444 rfl)))))))
  have branch445 : replayAt 46 ⟨48879332997814704892727479731235061760,48880148160856278417857483522807992545,524288,0,[524287, 15607, 541, 223, 127, 73, 43]⟩ = true := by decide +kernel
  have branch446 : replayAt 46 ⟨13938247300158099442066820392109998080,13938413102923582298063746305192315105,149504,0,[149503, 15607, 541, 223, 127, 43]⟩ = true := by decide +kernel
  have branch447 : replayAt 46 ⟨9364759904793723062638644950948904960,9364840711887822124596891869177558145,100448,0,[100447, 15607, 541, 223, 127]⟩ = true := by decide +kernel
  have branch448 : replayAt 46 ⟨65168466186783716655074405960027996160,65169584074134328350753129459298907745,699008,0,[699007, 15607, 541, 223, 73]⟩ = true := by decide +kernel
  have branch449 : replayAt 46 ⟨6914677371562807145087836678898319360,6914712645261522031668219849883938345,74168,0,[74167, 15607, 541, 223, 43]⟩ = true := by decide +kernel
  have branch450 : replayAt 46 ⟨28607417243410962232444079781665832960,28607855664386617374995594486460782145,306848,0,[306847, 15607, 541, 127, 73]⟩ = true := by decide +kernel
  have branch452 : replayAt 45 ⟨3384796051432672684411592516428565556756480,3384803619694814711601377161503885059763615,524288,0,[524287, 69247, 15607, 223, 127, 73, 43]⟩ = true := by decide +kernel
  have branch453 : replayAt 45 ⟨4512785946502398810930592463920018678087680,4512798188381579835304601955668071464618015,699008,0,[699007, 69247, 15607, 223, 73]⟩ = true := by decide +kernel
  have branch454 : replayAt 45 ⟨1981006429271722312672287636720795600814080,1981008181191780093366319931403949781194815,306848,0,[306847, 69247, 15607, 127, 73]⟩ = true := by decide +kernel
  have branch457 : replayAt 43 ⟨64698571540619283377678706649339975170565615663951380480,64698584966795312927684293473119585993227671054061150335,38273024,0,[38273023, 524287, 499423, 69247, 223, 127, 43]⟩ = true := by decide +kernel
  have branch458 : replayAt 43 ⟨10867338188463395254844470257506323954430943256054333440,10867339037135190265846758815109356844027421750897031295,6428672,0,[6428671, 524287, 499423, 69247, 223, 127]⟩ = true := by decide +kernel
  have branch459 : replayAt 43 ⟨18906191094997961607743119489086344413873010870121922560,18906193821923331292329925287287616030112892127252236415,11184128,0,[11184127, 524287, 499423, 69247, 223, 73]⟩ = true := by decide +kernel
  have branch460 : replayAt 43 ⟨14089630325740332219943702717580873499058722942442536960,14089631927290901833632808424919828307183774702142770815,8334848,0,[8334847, 524287, 499423, 69247, 127, 43]⟩ = true := by decide +kernel
  have branch461 : replayAt 43 ⟨37865881500427142841098701053498597528720317907814318080,37865888657226611820936490656131652669517599603430267935,22399904,0,[22399903, 524287, 499423, 69247, 127]⟩ = true := by decide +kernel
  have branch462 : replayAt 43 ⟨27959110177640971748950785080199545849694653338909409280,27959115019753399326226623059793392518545172561227144135,16539464,0,[16539463, 524287, 499423, 69247, 43]⟩ = true := by decide +kernel
  have branch463 : replayAt 43 ⟨10067029210409416888005873179601086457519257379762339840,10067029872091449012396421875197947034648795549691963945,5955242,0,[5955241, 524287, 499423, 223, 127, 73]⟩ = true := by decide +kernel
  have branch464 : replayAt 43 ⟨40268116841637667552023492718404345830077029519049359360,40268124559712130526116030637075546527859546805739538215,23820968,0,[23820967, 524287, 499423, 223, 127, 73]⟩ = true := by decide +kernel
  have branch465 : replayAt 43 ⟨108063846768416578694651757514626091675170535476434042880,108063870326757502953056381342456521145556470189430132735,63926144,0,[63926143, 524287, 69247, 223, 127, 73, 43]⟩ = true := by decide +kernel
  have branch466 : replayAt 43 ⟨28360963567293067597048436892208994042174736913064263680,28360968503297319590616742184808157826796628997343293535,16777184,0,[16777183, 499423, 69247, 223, 127, 73, 43]⟩ = true := by decide +kernel
  have branch456 : replayAt 44 ⟨1690448383190711122739575180924819924617548267520,1690448778158843447712094586129754788202323894145,524288,0,[524287, 499423, 69247, 223, 127, 73, 43]⟩ = true := by
    apply replay_of_children (ch := [⟨64698571540619283377678706649339975170565615663951380480,64698584966795312927684293473119585993227671054061150335,38273024,0,[38273023, 524287, 499423, 69247, 223, 127, 43]⟩,
      ⟨10867338188463395254844470257506323954430943256054333440,10867339037135190265846758815109356844027421750897031295,6428672,0,[6428671, 524287, 499423, 69247, 223, 127]⟩,
      ⟨18906191094997961607743119489086344413873010870121922560,18906193821923331292329925287287616030112892127252236415,11184128,0,[11184127, 524287, 499423, 69247, 223, 73]⟩,
      ⟨14089630325740332219943702717580873499058722942442536960,14089631927290901833632808424919828307183774702142770815,8334848,0,[8334847, 524287, 499423, 69247, 127, 43]⟩,
      ⟨37865881500427142841098701053498597528720317907814318080,37865888657226611820936490656131652669517599603430267935,22399904,0,[22399903, 524287, 499423, 69247, 127]⟩,
      ⟨27959110177640971748950785080199545849694653338909409280,27959115019753399326226623059793392518545172561227144135,16539464,0,[16539463, 524287, 499423, 69247, 43]⟩,
      ⟨10067029210409416888005873179601086457519257379762339840,10067029872091449012396421875197947034648795549691963945,5955242,0,[5955241, 524287, 499423, 223, 127, 73]⟩,
      ⟨40268116841637667552023492718404345830077029519049359360,40268124559712130526116030637075546527859546805739538215,23820968,0,[23820967, 524287, 499423, 223, 127, 73]⟩,
      ⟨108063846768416578694651757514626091675170535476434042880,108063870326757502953056381342456521145556470189430132735,63926144,0,[63926143, 524287, 69247, 223, 127, 73, 43]⟩,
      ⟨28360963567293067597048436892208994042174736913064263680,28360968503297319590616742184808157826796628997343293535,16777184,0,[16777183, 499423, 69247, 223, 127, 73, 43]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch457 (replay_cons branch458 (replay_cons branch459 (replay_cons branch460 (replay_cons branch461 (replay_cons branch462 (replay_cons branch463 (replay_cons branch464 (replay_cons branch465 (replay_cons branch466 rfl))))))))))
  have branch467 : replayAt 44 ⟨20727802636076727399529400362980506810056578170880,20727843790014229355003574025503887840109370918785,6428672,0,[6428671, 499423, 69247, 223, 127]⟩ = true := by decide +kernel
  have branch468 : replayAt 44 ⟨2253793608546014023750200210700791408285261496320,2253795209636093746087330222505615255073922905345,699008,0,[699007, 499423, 69247, 223, 73]⟩ = true := by decide +kernel
  have branch469 : replayAt 44 ⟨7144682567798289374777060702728332844237754204160,7144694640280067353025296316118236813886085529505,2215904,0,[2215903, 499423, 223, 127, 73, 43]⟩ = true := by decide +kernel
  have branch470 : replayAt 44 ⟨19201334400957902694713350638582394518888964423680,19201372286727401237101858095275959607331090699735,5955242,0,[5955241, 499423, 223, 127, 73]⟩ = true := by decide +kernel
  have branch455 : replayAt 45 ⟨3224274412518903966406965600824012612567040,3224281315689390443997456710026673917534335,499424,0,[499423, 69247, 223, 127, 73, 43]⟩ = true := by
    apply replay_of_children (ch := [⟨1690448383190711122739575180924819924617548267520,1690448778158843447712094586129754788202323894145,524288,0,[524287, 499423, 69247, 223, 127, 73, 43]⟩,
      ⟨20727802636076727399529400362980506810056578170880,20727843790014229355003574025503887840109370918785,6428672,0,[6428671, 499423, 69247, 223, 127]⟩,
      ⟨2253793608546014023750200210700791408285261496320,2253795209636093746087330222505615255073922905345,699008,0,[699007, 499423, 69247, 223, 73]⟩,
      ⟨7144682567798289374777060702728332844237754204160,7144694640280067353025296316118236813886085529505,2215904,0,[2215903, 499423, 223, 127, 73, 43]⟩,
      ⟨19201334400957902694713350638582394518888964423680,19201372286727401237101858095275959607331090699735,5955242,0,[5955241, 499423, 223, 127, 73]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch456 (replay_cons branch467 (replay_cons branch468 (replay_cons branch469 (replay_cons branch470 rfl)))))
  have branch471 : replayAt 45 ⟨14305845469577532066494723326729057562787840,14305898287183544516422544248299010686103935,2215904,0,[2215903, 15607, 223, 127, 73, 43]⟩ = true := by decide +kernel
  have branch451 : replayAt 46 ⟨6455986121049256676505265267235880960,6456012870231027493722669380518466145,69248,0,[69247, 15607, 223, 127, 73, 43]⟩ = true := by
    apply replay_of_children (ch := [⟨3384796051432672684411592516428565556756480,3384803619694814711601377161503885059763615,524288,0,[524287, 69247, 15607, 223, 127, 73, 43]⟩,
      ⟨4512785946502398810930592463920018678087680,4512798188381579835304601955668071464618015,699008,0,[699007, 69247, 15607, 223, 73]⟩,
      ⟨1981006429271722312672287636720795600814080,1981008181191780093366319931403949781194815,306848,0,[306847, 69247, 15607, 127, 73]⟩,
      ⟨3224274412518903966406965600824012612567040,3224281315689390443997456710026673917534335,499424,0,[499423, 69247, 223, 127, 73, 43]⟩,
      ⟨14305845469577532066494723326729057562787840,14305898287183544516422544248299010686103935,2215904,0,[2215903, 15607, 223, 127, 73, 43]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch452 (replay_cons branch453 (replay_cons branch454 (replay_cons branch455 (replay_cons branch471 rfl)))))
  have branch472 : replayAt 46 ⟨17350462700319877318107900405696430080,17350691917174822153512353455350096105,186104,0,[186103, 15607, 223, 127, 73]⟩ = true := by decide +kernel
  have branch473 : replayAt 46 ⟨12811097458957118717440135764671201280,12811242314281574378599985090836916955,137414,0,[137413, 15607, 223, 73, 43]⟩ = true := by decide +kernel
  have branch474 : replayAt 46 ⟨46561264043999883988085801767906836480,46562036127043632850483872370307362305,499424,0,[499423, 541, 223, 127, 73, 43]⟩ = true := by decide +kernel
  have branch413 : replayAt 47 ⟨93229928966168794427351912939520,93231661591563930476737900277535,15608,0,[15607, 541, 223, 127, 73, 43]⟩ = true := by
    apply replay_of_children (ch := [⟨12219833249453676223181869932808765440,12219967116467875931516513327276789985,131072,0,[131071, 15607, 541, 223, 127, 73, 43]⟩,
      ⟨48879332997814704892727479731235061760,48880148160856278417857483522807992545,524288,0,[524287, 15607, 541, 223, 127, 73, 43]⟩,
      ⟨13938247300158099442066820392109998080,13938413102923582298063746305192315105,149504,0,[149503, 15607, 541, 223, 127, 43]⟩,
      ⟨9364759904793723062638644950948904960,9364840711887822124596891869177558145,100448,0,[100447, 15607, 541, 223, 127]⟩,
      ⟨65168466186783716655074405960027996160,65169584074134328350753129459298907745,699008,0,[699007, 15607, 541, 223, 73]⟩,
      ⟨6914677371562807145087836678898319360,6914712645261522031668219849883938345,74168,0,[74167, 15607, 541, 223, 43]⟩,
      ⟨28607417243410962232444079781665832960,28607855664386617374995594486460782145,306848,0,[306847, 15607, 541, 127, 73]⟩,
      ⟨6455986121049256676505265267235880960,6456012870231027493722669380518466145,69248,0,[69247, 15607, 223, 127, 73, 43]⟩,
      ⟨17350462700319877318107900405696430080,17350691917174822153512353455350096105,186104,0,[186103, 15607, 223, 127, 73]⟩,
      ⟨12811097458957118717440135764671201280,12811242314281574378599985090836916955,137414,0,[137413, 15607, 223, 73, 43]⟩,
      ⟨46561264043999883988085801767906836480,46562036127043632850483872370307362305,499424,0,[499423, 541, 223, 127, 73, 43]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch414 (replay_cons branch445 (replay_cons branch446 (replay_cons branch447 (replay_cons branch448 (replay_cons branch449 (replay_cons branch450 (replay_cons branch451 (replay_cons branch472 (replay_cons branch473 (replay_cons branch474 rfl)))))))))))
  have branch343 : replayAt 48 ⟨5973214311005176475355709440,5973708053537767058162228505,1952,0,[1951, 541, 223, 127, 73, 43]⟩ = true := by
    apply replay_of_children (ch := [⟨782921146172070490977823547719680,782979888285248666080381452378855,131072,0,[131071, 1951, 541, 223, 127, 73, 43]⟩,
      ⟨893019432352517903771579984117760,893087275128056788496427648183015,149504,0,[149503, 1951, 541, 223, 127, 43]⟩,
      ⟨149999357777961991649132575457280,150005782932386868597511719989055,25112,0,[25111, 1951, 541, 223, 127]⟩,
      ⟨599997431111847966596530301829120,600041052853708087691221366641735,100448,0,[100447, 1951, 541, 223, 127]⟩,
      ⟨110755339754657982206045564436480,110758521020643739025385878711205,18542,0,[18541, 1951, 541, 223, 43]⟩,
      ⟨443021359018631928824182257745920,443052005206735569402718001530335,74168,0,[74167, 1951, 541, 223, 43]⟩,
      ⟨413633144608486460565432167301120,413661361583329755476559837285735,69248,0,[69247, 1951, 223, 127, 73, 43]⟩,
      ⟨1111639076135307362769598949621760,1111724989887539062825165211466015,186104,0,[186103, 1951, 223, 127, 73]⟩,
      ⟨820803271332465320184529456988160,820865144760785184763246305557565,137414,0,[137413, 1951, 223, 73, 43]⟩,
      ⟨93229928966168794427351912939520,93231661591563930476737900277535,15608,0,[15607, 541, 223, 127, 73, 43]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch344 (replay_cons branch345 (replay_cons branch346 (replay_cons branch352 (replay_cons branch353 (replay_cons branch409 (replay_cons branch410 (replay_cons branch411 (replay_cons branch412 (replay_cons branch413 rfl))))))))))
  have branch475 : replayAt 48 ⟨64212053843305647110073876480,64247214806449495736247073665,20984,0,[20983, 541, 223, 127, 73]⟩ = true := by decide +kernel
  have branch476 : replayAt 48 ⟨28593091455959205423014215680,28607049894517353984833265465,9344,0,[9343, 541, 223, 127, 61, 43]⟩ = true := by decide +kernel
  have branch477 : replayAt 48 ⟨19210983321972591143587676160,19219356971838320770929937635,6278,0,[6277, 541, 223, 127, 61]⟩ = true := by decide +kernel
  have branch478 : replayAt 48 ⟨76843933287890364574350704640,76886613496866667656336094305,25112,0,[25111, 541, 223, 127, 61]⟩ = true := by decide +kernel
  have branch479 : replayAt 48 ⟨47412388593603588273135943680,47437549396955727848337983715,15494,0,[15493, 541, 223, 73, 43]⟩ = true := by decide +kernel
  have branch480 : replayAt 48 ⟨56739415857919048261293834240,56770128662554453626543248955,18542,0,[18541, 541, 223, 61, 43]⟩ = true := by decide +kernel
  have branch483 : replayAt 46 ⟨375148295492584164208824577613396705280,375157618163615972558804237203043544705,524288,0,[524287, 131071, 1783, 541, 127, 73, 61, 43]⟩ = true := by decide +kernel
  have branch484 : replayAt 46 ⟨357563219141369281511535925537768734720,357572071270427649862256024232853556865,499712,0,[499711, 131071, 1783, 541, 127, 73, 43]⟩ = true := by decide +kernel
  have branch485 : replayAt 46 ⟨240237787860607486015563199970688368640,240243500592436809371223415822367231745,335744,0,[335743, 131071, 1783, 541, 127, 73]⟩ = true := by decide +kernel
  have branch486 : replayAt 46 ⟨106975881136557203075172633460070154240,106978028042494051436443989407646230145,149504,0,[149503, 131071, 1783, 541, 127, 61, 43]⟩ = true := by decide +kernel
  have branch487 : replayAt 46 ⟨407845546833124336724095665066517463040,407855744418138010072698570694490553345,569984,0,[569983, 131071, 1783, 541, 127, 43]⟩ = true := by decide +kernel
  have branch488 : replayAt 46 ⟨133164593476012960998380831131293450240,133167441140259864046049482356415499145,186104,0,[186103, 131071, 1783, 127, 73, 61]⟩ = true := by decide +kernel
  have branch489 : replayAt 46 ⟨188907911675274200486075132535090708480,188912250920815816656396649642779464505,264008,0,[264007, 131071, 1783, 127, 73, 43]⟩ = true := by decide +kernel
  have branch490 : replayAt 46 ⟨98325019601474686318571892753920163840,98326935027412393664582502802438020795,137414,0,[137413, 131071, 1783, 73, 61, 43]⟩ = true := by decide +kernel
  have branch491 : replayAt 46 ⟨163303078824042374214925347139815997440,163306732934737897573824984077786034945,228224,0,[228223, 131071, 541, 127, 73, 61, 43]⟩ = true := by decide +kernel
  have branch492 : replayAt 46 ⟨109719256084903470175652967609563873280,109721476398145257052433810718181240455,153338,0,[153337, 131071, 541, 127, 73, 61]⟩ = true := by decide +kernel
  have branch493 : replayAt 46 ⟨186267574283673333088899224081352622080,186271842878991886368706915517616661155,260318,0,[260317, 131071, 541, 127, 61, 43]⟩ = true := by decide +kernel
  have branch482 : replayAt 47 ⟨715538588509720161836289553858560,715557734911634224306161009529215,131072,0,[131071, 1783, 541, 127, 73, 61, 43]⟩ = true := by
    apply replay_of_children (ch := [⟨375148295492584164208824577613396705280,375157618163615972558804237203043544705,524288,0,[524287, 131071, 1783, 541, 127, 73, 61, 43]⟩,
      ⟨357563219141369281511535925537768734720,357572071270427649862256024232853556865,499712,0,[499711, 131071, 1783, 541, 127, 73, 43]⟩,
      ⟨240237787860607486015563199970688368640,240243500592436809371223415822367231745,335744,0,[335743, 131071, 1783, 541, 127, 73]⟩,
      ⟨106975881136557203075172633460070154240,106978028042494051436443989407646230145,149504,0,[149503, 131071, 1783, 541, 127, 61, 43]⟩,
      ⟨407845546833124336724095665066517463040,407855744418138010072698570694490553345,569984,0,[569983, 131071, 1783, 541, 127, 43]⟩,
      ⟨133164593476012960998380831131293450240,133167441140259864046049482356415499145,186104,0,[186103, 131071, 1783, 127, 73, 61]⟩,
      ⟨188907911675274200486075132535090708480,188912250920815816656396649642779464505,264008,0,[264007, 131071, 1783, 127, 73, 43]⟩,
      ⟨98325019601474686318571892753920163840,98326935027412393664582502802438020795,137414,0,[137413, 131071, 1783, 73, 61, 43]⟩,
      ⟨163303078824042374214925347139815997440,163306732934737897573824984077786034945,228224,0,[228223, 131071, 541, 127, 73, 61, 43]⟩,
      ⟨109719256084903470175652967609563873280,109721476398145257052433810718181240455,153338,0,[153337, 131071, 541, 127, 73, 61]⟩,
      ⟨186267574283673333088899224081352622080,186271842878991886368706915517616661155,260318,0,[260317, 131071, 541, 127, 61, 43]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch483 (replay_cons branch484 (replay_cons branch485 (replay_cons branch486 (replay_cons branch487 (replay_cons branch488 (replay_cons branch489 (replay_cons branch490 (replay_cons branch491 (replay_cons branch492 (replay_cons branch493 rfl)))))))))))
  have branch495 : replayAt 46 ⟨89390804785342320377883981384442183680,89390845975600174248949158334706021505,524288,0,[524287, 31231, 1783, 541, 127, 73, 43]⟩ = true := by decide +kernel
  have branch496 : replayAt 46 ⟨1096084907114021654946007099866265681920,1096087332298545544309063994836287937665,6428672,0,[6428671, 31231, 1783, 541, 127]⟩ = true := by decide +kernel
  have branch497 : replayAt 46 ⟨119180465071473245015533306235458682880,119180576807867353188683305746791074305,699008,0,[699007, 31231, 1783, 541, 73]⟩ = true := by decide +kernel
  have branch498 : replayAt 46 ⟨755631646701096801944300530140362833920,755633265644063499283530881555315905665,4431872,0,[4431871, 31231, 1783, 127, 73, 43]⟩ = true := by decide +kernel
  have branch499 : replayAt 46 ⟨579083920653013393872841641628564193280,579085121505950948657144225434772419155,3396398,0,[3396397, 31231, 1783, 127]⟩ = true := by decide +kernel
  have branch500 : replayAt 46 ⟨308864490148890691660895181711951790080,308865051083931237769916328176351874105,1811528,0,[1811527, 31231, 541, 73, 43]⟩ = true := by decide +kernel
  have branch494 : replayAt 47 ⟨170499429293331757312553370255360,170499833060137242100126759455615,31232,0,[31231, 1783, 541, 127, 73, 43]⟩ = true := by
    apply replay_of_children (ch := [⟨89390804785342320377883981384442183680,89390845975600174248949158334706021505,524288,0,[524287, 31231, 1783, 541, 127, 73, 43]⟩,
      ⟨1096084907114021654946007099866265681920,1096087332298545544309063994836287937665,6428672,0,[6428671, 31231, 1783, 541, 127]⟩,
      ⟨119180465071473245015533306235458682880,119180576807867353188683305746791074305,699008,0,[699007, 31231, 1783, 541, 73]⟩,
      ⟨755631646701096801944300530140362833920,755633265644063499283530881555315905665,4431872,0,[4431871, 31231, 1783, 127, 73, 43]⟩,
      ⟨579083920653013393872841641628564193280,579085121505950948657144225434772419155,3396398,0,[3396397, 31231, 1783, 127]⟩,
      ⟨308864490148890691660895181711951790080,308865051083931237769916328176351874105,1811528,0,[1811527, 31231, 541, 73, 43]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch495 (replay_cons branch496 (replay_cons branch497 (replay_cons branch498 (replay_cons branch499 (replay_cons branch500 rfl))))))
  have branch501 : replayAt 47 ⟨1832868864903316391109948730245120,1832926433707203037828531222180095,335744,0,[335743, 1783, 541, 127, 73]⟩ = true := by decide +kernel
  have branch502 : replayAt 47 ⟨816161202518899559594517772369920,816183809099602897944198101850495,149504,0,[149503, 1783, 541, 127, 61, 43]⟩ = true := by decide +kernel
  have branch503 : replayAt 47 ⟨548358307942385641602566628311040,548371705401415438417963965516255,100448,0,[100447, 1783, 541, 127, 61]⟩ = true := by decide +kernel
  have branch505 : replayAt 46 ⟨53070066032588924963073923630581678080,53070770525191175514115043593753288905,131072,0,[131071, 74167, 1783, 541, 61, 43]⟩ = true := by decide +kernel
  have branch506 : replayAt 46 ⟨212280264130355699852295694522326712320,212284296803571391358644046819190595785,524288,0,[524287, 74167, 1783, 541, 61, 43]⟩ = true := by decide +kernel
  have branch507 : replayAt 46 ⟨202329626749245276421719333841592647680,202333451411172627868360984117600764105,499712,0,[499711, 74167, 1783, 541, 43]⟩ = true := by decide +kernel
  have branch508 : replayAt 46 ⟨135940217972149170095842677424820060160,135942654808762127706628675155431105865,335744,0,[335743, 74167, 1783, 541]⟩ = true := by decide +kernel
  have branch509 : replayAt 46 ⟨75352108527594980555175090662733250560,75353278811099734775071159584715675665,186104,0,[186103, 74167, 1783, 61]⟩ = true := by decide +kernel
  have branch510 : replayAt 46 ⟨106894851632169623578271640242482053120,106896681295207533885870789984481880385,264008,0,[264007, 74167, 1783, 43]⟩ = true := by decide +kernel
  have branch511 : replayAt 46 ⟨92406179429791067587071099446608527360,92407706217017537436640275835975592265,228224,0,[228223, 74167, 541, 61, 43]⟩ = true := by decide +kernel
  have branch512 : replayAt 46 ⟨62085401804390873535063394940690104320,62086294756439176322816324278714193535,153338,0,[153337, 74167, 541, 61]⟩ = true := by decide +kernel
  have branch504 : replayAt 47 ⟨404892471562110328392592801136640,404900935563100727957481392480055,74168,0,[74167, 1783, 541, 61, 43]⟩ = true := by
    apply replay_of_children (ch := [⟨53070066032588924963073923630581678080,53070770525191175514115043593753288905,131072,0,[131071, 74167, 1783, 541, 61, 43]⟩,
      ⟨212280264130355699852295694522326712320,212284296803571391358644046819190595785,524288,0,[524287, 74167, 1783, 541, 61, 43]⟩,
      ⟨202329626749245276421719333841592647680,202333451411172627868360984117600764105,499712,0,[499711, 74167, 1783, 541, 43]⟩,
      ⟨135940217972149170095842677424820060160,135942654808762127706628675155431105865,335744,0,[335743, 74167, 1783, 541]⟩,
      ⟨75352108527594980555175090662733250560,75353278811099734775071159584715675665,186104,0,[186103, 74167, 1783, 61]⟩,
      ⟨106894851632169623578271640242482053120,106896681295207533885870789984481880385,264008,0,[264007, 74167, 1783, 43]⟩,
      ⟨92406179429791067587071099446608527360,92407706217017537436640275835975592265,228224,0,[228223, 74167, 541, 61, 43]⟩,
      ⟨62085401804390873535063394940690104320,62086294756439176322816324278714193535,153338,0,[153337, 74167, 541, 61]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch505 (replay_cons branch506 (replay_cons branch507 (replay_cons branch508 (replay_cons branch509 (replay_cons branch510 (replay_cons branch511 (replay_cons branch512 rfl))))))))
  have branch515 : replayAt 45 ⟨25978269166270468203132684350572495047229440,25978539584975915251779517013599156340187135,524288,0,[524287, 131071, 69247, 1783, 127, 73, 61, 43]⟩ = true := by decide +kernel
  have branch516 : replayAt 45 ⟨24760537799101540006110839771639409341890560,24760793219263303470011642910052410252230655,499712,0,[499711, 131071, 69247, 1783, 127, 73, 43]⟩ = true := by decide +kernel
  have branch517 : replayAt 45 ⟨16635986333771347191605720471570228151582720,16636141685524471738529107875451463696646015,335744,0,[335743, 131071, 69247, 1783, 127, 73]⟩ = true := by decide +kernel
  have branch519 : replayAt 44 ⟨3883855153434100078241148841147990299540990197760,3883869603572654257886793132084114670326997243905,524288,0,[524287, 149503, 131071, 69247, 1783, 127, 61, 43]⟩ = true := by decide +kernel
  have branch522 : replayAt 42 ⟨1356641035948781314678477022153471087422623392116778163240960,1356641427752699643934567270766972421385800276123397250125185,699008,0,[699007, 524287, 499711, 149503, 131071, 69247, 1783]⟩ = true := by decide +kernel
  have branch523 : replayAt 42 ⟨21706256575180501034855632354455537398761974273868450611855360,21706291956228646366372554275280801145448194774586152237174785,11184128,0,[11184127, 524287, 499711, 149503, 131071, 69247, 1783]⟩ = true := by decide +kernel
  have branch524 : replayAt 42 ⟨3515829894035867854755413561772731030340897540907289920143360,3515833998361339339774644380257538550537769459826567474041785,1811528,0,[1811527, 524287, 499711, 149503, 131071, 69247, 43]⟩ = true := by decide +kernel
  have branch525 : replayAt 42 ⟨4300646484908682461890702176939269931823585517025752493588480,4300651938652245827428823200617943009821159143274193730168865,2215904,0,[2215903, 524287, 499711, 149503, 131071, 1783, 127, 43]⟩ = true := by decide +kernel
  have branch526 : replayAt 42 ⟨11557987428192084116331262100524287941775886077006709826519040,11558005360248774018349653620249261609262846612668222726285655,5955242,0,[5955241, 524287, 499711, 149503, 131071, 1783, 127]⟩ = true := by decide +kernel
  have branch527 : replayAt 42 ⟨8140280956914608848938960894098041059310138739614458461552640,8140293012547432698478100221209601884985761101013806024374305,4194272,0,[4194271, 524287, 499711, 149503, 69247, 1783, 127, 43]⟩ = true := by decide +kernel
  have branch529 : replayAt 41 ⟨22760616282063318692122709840440860672369438412247336731875622256640,22760631675418540406326368354094015499486049939372125409791075831805,11184128,0,[11184127, 1048573, 499711, 149503, 131071, 69247, 1783]⟩ = true := by decide +kernel
  have branch530 : replayAt 41 ⟨3686607815308766099932303020122279667408676298059320620724403568640,3686608603163744675525518181739787970553040535798723335958416622805,1811528,0,[1811527, 1048573, 499711, 149503, 131071, 69247, 43]⟩ = true := by decide +kernel
  have branch532 : replayAt 40 ⟨50435340661889236143149481226272264927346128055452522453510118860977602560,50435352011454969941999818614941991227357636518804510811932274308924194915,11184128,0,[11184127, 2215903, 1048573, 499711, 149503, 131071, 1783]⟩ = true := by decide +kernel
  have branch533 : replayAt 40 ⟨130706704069983296574470239864016640066072887097197452811931020245818408960,130706740660434200109716817115399311256373641476402570087891345680934681315,28984448,0,[28984447, 2215903, 1048573, 499711, 149503, 131071, 43]⟩ = true := by decide +kernel
  have branch535 : replayAt 39 ⟨548219469093016981289996441894928800963207660310936554800403544148469269785477120,548219491856580012928382064239422984622581529608872484045110122340519586733746365,28984448,0,[28984447, 4194271, 2215903, 1048573, 499711, 149503, 43]⟩ = true := by decide +kernel
  have branch536 : replayAt 39 ⟨3890968924991468708640803273548688447329883609965770060799461488440288920018616320,3890969201884158070196636376453871868293296367285291737828544655566064950299271965,205716128,0,[205716127, 4194271, 2215903, 1048573, 499711, 1783, 127]⟩ = true := by decide +kernel
  have branch537 : replayAt 39 ⟨2872982869034398406961523347329554841923809409684027893729834936232073795595141120,2872983068535733606475817919921127820797384842335324789223639566181441123625473365,151895048,0,[151895047, 4194271, 2215903, 1048573, 499711, 1783, 43]⟩ = true := by decide +kernel
  have branch538 : replayAt 39 ⟨1209813148325350129779524962245162166118880693609542515427261209100718188286443520,1209813221385899491647992886447709767979188105139387960690944597667759909646981565,63963008,0,[63963007, 4194271, 2215903, 1048573, 149503, 1783, 127, 43]⟩ = true := by decide +kernel
  have branch539 : replayAt 39 ⟨634652354490860043877923682753753990262572247467334806483599307744386052175953920,634652383825395247411865088310787051057573484690308288833471985109953109681033765,33554168,0,[33554167, 2215903, 1048573, 499711, 149503, 1783, 127, 43]⟩ = true := by decide +kernel
  have branch534 : replayAt 40 ⟨18914262886532011280325105446028463297393404225291320186618822071355965440,18914264324469603057404616491024409905856804154616870352748497231653913795,4194272,0,[4194271, 2215903, 1048573, 499711, 149503, 1783, 127, 43]⟩ = true := by
    apply replay_of_children (ch := [⟨548219469093016981289996441894928800963207660310936554800403544148469269785477120,548219491856580012928382064239422984622581529608872484045110122340519586733746365,28984448,0,[28984447, 4194271, 2215903, 1048573, 499711, 149503, 43]⟩,
      ⟨3890968924991468708640803273548688447329883609965770060799461488440288920018616320,3890969201884158070196636376453871868293296367285291737828544655566064950299271965,205716128,0,[205716127, 4194271, 2215903, 1048573, 499711, 1783, 127]⟩,
      ⟨2872982869034398406961523347329554841923809409684027893729834936232073795595141120,2872983068535733606475817919921127820797384842335324789223639566181441123625473365,151895048,0,[151895047, 4194271, 2215903, 1048573, 499711, 1783, 43]⟩,
      ⟨1209813148325350129779524962245162166118880693609542515427261209100718188286443520,1209813221385899491647992886447709767979188105139387960690944597667759909646981565,63963008,0,[63963007, 4194271, 2215903, 1048573, 149503, 1783, 127, 43]⟩,
      ⟨634652354490860043877923682753753990262572247467334806483599307744386052175953920,634652383825395247411865088310787051057573484690308288833471985109953109681033765,33554168,0,[33554167, 2215903, 1048573, 499711, 149503, 1783, 127, 43]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch535 (replay_cons branch536 (replay_cons branch537 (replay_cons branch538 (replay_cons branch539 rfl)))))
  have branch540 : replayAt 40 ⟨150131961661847839537580524477850927423060146038249853981286900191387975680,150132004360463292067683606178887548847299475210362408661820995957731568285,33292034,0,[33292033, 2215903, 1048573, 499711, 149503, 1783, 43]⟩ = true := by decide +kernel
  have branch531 : replayAt 41 ⟨4509546087266636803794581144481918029491984359929761395212046827520,4509547505268401364004523429941558355637202306340451142224357279645,2215904,0,[2215903, 1048573, 499711, 149503, 131071, 1783, 127, 43]⟩ = true := by
    apply replay_of_children (ch := [⟨50435340661889236143149481226272264927346128055452522453510118860977602560,50435352011454969941999818614941991227357636518804510811932274308924194915,11184128,0,[11184127, 2215903, 1048573, 499711, 149503, 131071, 1783]⟩,
      ⟨130706704069983296574470239864016640066072887097197452811931020245818408960,130706740660434200109716817115399311256373641476402570087891345680934681315,28984448,0,[28984447, 2215903, 1048573, 499711, 149503, 131071, 43]⟩,
      ⟨18914262886532011280325105446028463297393404225291320186618822071355965440,18914264324469603057404616491024409905856804154616870352748497231653913795,4194272,0,[4194271, 2215903, 1048573, 499711, 149503, 1783, 127, 43]⟩,
      ⟨150131961661847839537580524477850927423060146038249853981286900191387975680,150132004360463292067683606178887548847299475210362408661820995957731568285,33292034,0,[33292033, 2215903, 1048573, 499711, 149503, 1783, 43]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch532 (replay_cons branch533 (replay_cons branch534 (replay_cons branch540 rfl))))
  have branch541 : replayAt 41 ⟨12119405109529086410197936825795154704259707967311233749632375848960,12119412354612137718742951345545628993409570861185356308769528120315,5955242,0,[5955241, 1048573, 499711, 149503, 131071, 1783, 127]⟩ = true := by decide +kernel
  have branch542 : replayAt 41 ⟨48477620438116345640791747303180618817038831869244934998529503395840,48477655523698878080270995831209522040544220623222125437818677692405,23820968,0,[23820967, 1048573, 499711, 149503, 131071, 1783, 127]⟩ = true := by decide +kernel
  have branch543 : replayAt 41 ⟨8535686964115779059167321980567959305725069418752491166864097935360,8535691465045899146941276983254415877345174474973349624396238116765,4194272,0,[4194271, 1048573, 499711, 149503, 69247, 1783, 127, 43]⟩ = true := by decide +kernel
  have branch528 : replayAt 42 ⟨2035081884082810809400850011770328511294706070267376833658880,2035083442401766396816342335355635312392826900067580188403715,1048574,0,[1048573, 499711, 149503, 131071, 69247, 1783, 127, 43]⟩ = true := by
    apply replay_of_children (ch := [⟨22760616282063318692122709840440860672369438412247336731875622256640,22760631675418540406326368354094015499486049939372125409791075831805,11184128,0,[11184127, 1048573, 499711, 149503, 131071, 69247, 1783]⟩,
      ⟨3686607815308766099932303020122279667408676298059320620724403568640,3686608603163744675525518181739787970553040535798723335958416622805,1811528,0,[1811527, 1048573, 499711, 149503, 131071, 69247, 43]⟩,
      ⟨4509546087266636803794581144481918029491984359929761395212046827520,4509547505268401364004523429941558355637202306340451142224357279645,2215904,0,[2215903, 1048573, 499711, 149503, 131071, 1783, 127, 43]⟩,
      ⟨12119405109529086410197936825795154704259707967311233749632375848960,12119412354612137718742951345545628993409570861185356308769528120315,5955242,0,[5955241, 1048573, 499711, 149503, 131071, 1783, 127]⟩,
      ⟨48477620438116345640791747303180618817038831869244934998529503395840,48477655523698878080270995831209522040544220623222125437818677692405,23820968,0,[23820967, 1048573, 499711, 149503, 131071, 1783, 127]⟩,
      ⟨8535686964115779059167321980567959305725069418752491166864097935360,8535691465045899146941276983254415877345174474973349624396238116765,4194272,0,[4194271, 1048573, 499711, 149503, 69247, 1783, 127, 43]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch529 (replay_cons branch530 (replay_cons branch531 (replay_cons branch541 (replay_cons branch542 (replay_cons branch543 rfl))))))
  have branch521 : replayAt 43 ⟨1940809026432861018298040969707744528564227293703045120,1940812363470894631862867282826885026023774119749011455,524288,0,[524287, 499711, 149503, 131071, 69247, 1783, 127, 43]⟩ = true := by
    apply replay_of_children (ch := [⟨1356641035948781314678477022153471087422623392116778163240960,1356641427752699643934567270766972421385800276123397250125185,699008,0,[699007, 524287, 499711, 149503, 131071, 69247, 1783]⟩,
      ⟨21706256575180501034855632354455537398761974273868450611855360,21706291956228646366372554275280801145448194774586152237174785,11184128,0,[11184127, 524287, 499711, 149503, 131071, 69247, 1783]⟩,
      ⟨3515829894035867854755413561772731030340897540907289920143360,3515833998361339339774644380257538550537769459826567474041785,1811528,0,[1811527, 524287, 499711, 149503, 131071, 69247, 43]⟩,
      ⟨4300646484908682461890702176939269931823585517025752493588480,4300651938652245827428823200617943009821159143274193730168865,2215904,0,[2215903, 524287, 499711, 149503, 131071, 1783, 127, 43]⟩,
      ⟨11557987428192084116331262100524287941775886077006709826519040,11558005360248774018349653620249261609262846612668222726285655,5955242,0,[5955241, 524287, 499711, 149503, 131071, 1783, 127]⟩,
      ⟨8140280956914608848938960894098041059310138739614458461552640,8140293012547432698478100221209601884985761101013806024374305,4194272,0,[4194271, 524287, 499711, 149503, 69247, 1783, 127, 43]⟩,
      ⟨2035081884082810809400850011770328511294706070267376833658880,2035083442401766396816342335355635312392826900067580188403715,1048574,0,[1048573, 499711, 149503, 131071, 69247, 1783, 127, 43]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch522 (replay_cons branch523 (replay_cons branch524 (replay_cons branch525 (replay_cons branch526 (replay_cons branch527 (replay_cons branch528 rfl)))))))
  have branch544 : replayAt 43 ⟨2587587425134241704327539486224119353146788391336017920,2587593107883086256066939044391664148425958065188336255,699008,0,[699007, 499711, 149503, 131071, 69247, 1783]⟩ = true := by decide +kernel
  have branch545 : replayAt 43 ⟨6705913341590629300604655383630239544565005380453662720,6705933960524177291778442685509155387293160921072938055,1811528,0,[1811527, 499711, 149503, 131071, 69247, 43]⟩ = true := by decide +kernel
  have branch546 : replayAt 43 ⟨8202832193200459407597927430990733970305605920840744960,8202858241101240022027674156746100913852830879411836895,2215904,0,[2215903, 499711, 149503, 131071, 1783, 127, 43]⟩ = true := by decide +kernel
  have branch547 : replayAt 43 ⟨15526353753880708406331941402622301214809682349423329280,15526406362445440566861471333848830669052944477001730015,4194272,0,[4194271, 499711, 149503, 69247, 1783, 127, 43]⟩ = true := by decide +kernel
  have branch520 : replayAt 44 ⟨3701799443116876637073594989219178254250006282240,3701812868659521658677150649981565489939239614465,499712,0,[499711, 149503, 131071, 69247, 1783, 127, 43]⟩ = true := by
    apply replay_of_children (ch := [⟨1940809026432861018298040969707744528564227293703045120,1940812363470894631862867282826885026023774119749011455,524288,0,[524287, 499711, 149503, 131071, 69247, 1783, 127, 43]⟩,
      ⟨2587587425134241704327539486224119353146788391336017920,2587593107883086256066939044391664148425958065188336255,699008,0,[699007, 499711, 149503, 131071, 69247, 1783]⟩,
      ⟨6705913341590629300604655383630239544565005380453662720,6705933960524177291778442685509155387293160921072938055,1811528,0,[1811527, 499711, 149503, 131071, 69247, 43]⟩,
      ⟨8202832193200459407597927430990733970305605920840744960,8202858241101240022027674156746100913852830879411836895,2215904,0,[2215903, 499711, 149503, 131071, 1783, 127, 43]⟩,
      ⟨15526353753880708406331941402622301214809682349423329280,15526406362445440566861471333848830669052944477001730015,4194272,0,[4194271, 499711, 149503, 69247, 1783, 127, 43]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch521 (replay_cons branch544 (replay_cons branch545 (replay_cons branch546 (replay_cons branch547 rfl)))))
  have branch548 : replayAt 44 ⟨2487146500844151490533821633381635389574222970880,2487153090410965098325317214703620177039669180545,335744,0,[335743, 149503, 131071, 69247, 1783, 127]⟩ = true := by decide +kernel
  have branch549 : replayAt 44 ⟨5178157468970610480291727007204388434031578972160,5178179203345706330392845153281925249646211640705,699008,0,[699007, 149503, 131071, 69247, 1783, 61]⟩ = true := by decide +kernel
  have branch550 : replayAt 44 ⟨19741725350450452456112209214966730904745394831360,19741829047495371236894665389053718327246959898105,2664968,0,[2664967, 149503, 131071, 69247, 1783]⟩ = true := by decide +kernel
  have branch551 : replayAt 44 ⟨1690652768206298935425773531193082691426168340480,1690654875166009976783131355504967512843229551745,228224,0,[228223, 149503, 131071, 69247, 127, 61, 43]⟩ = true := by decide +kernel
  have branch552 : replayAt 44 ⟨13419556347637497799942077403845093863195211202560,13419624463988539959653565131664412805187720344505,1811528,0,[1811527, 149503, 131071, 69247, 61, 43]⟩ = true := by decide +kernel
  have branch553 : replayAt 44 ⟨16415119495230171393918752063169853776386410414080,16415204470386363362078629761494345559439017510945,2215904,0,[2215903, 149503, 131071, 1783, 127, 61, 43]⟩ = true := by decide +kernel
  have branch518 : replayAt 45 ⟨7407865816944313198549554521842938040811520,7407907507858585579819436934511278498850815,149504,0,[149503, 131071, 69247, 1783, 127, 61, 43]⟩ = true := by
    apply replay_of_children (ch := [⟨3883855153434100078241148841147990299540990197760,3883869603572654257886793132084114670326997243905,524288,0,[524287, 149503, 131071, 69247, 1783, 127, 61, 43]⟩,
      ⟨3701799443116876637073594989219178254250006282240,3701812868659521658677150649981565489939239614465,499712,0,[499711, 149503, 131071, 69247, 1783, 127, 43]⟩,
      ⟨2487146500844151490533821633381635389574222970880,2487153090410965098325317214703620177039669180545,335744,0,[335743, 149503, 131071, 69247, 1783, 127]⟩,
      ⟨5178157468970610480291727007204388434031578972160,5178179203345706330392845153281925249646211640705,699008,0,[699007, 149503, 131071, 69247, 1783, 61]⟩,
      ⟨19741725350450452456112209214966730904745394831360,19741829047495371236894665389053718327246959898105,2664968,0,[2664967, 149503, 131071, 69247, 1783]⟩,
      ⟨1690652768206298935425773531193082691426168340480,1690654875166009976783131355504967512843229551745,228224,0,[228223, 149503, 131071, 69247, 127, 61, 43]⟩,
      ⟨13419556347637497799942077403845093863195211202560,13419624463988539959653565131664412805187720344505,1811528,0,[1811527, 149503, 131071, 69247, 61, 43]⟩,
      ⟨16415119495230171393918752063169853776386410414080,16415204470386363362078629761494345559439017510945,2215904,0,[2215903, 149503, 131071, 1783, 127, 61, 43]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch519 (replay_cons branch520 (replay_cons branch548 (replay_cons branch549 (replay_cons branch550 (replay_cons branch551 (replay_cons branch552 (replay_cons branch553 rfl))))))))
  have branch554 : replayAt 45 ⟨28242488427100194069470176614526201280593920,28242786733722802783504157924881387347481215,569984,0,[569983, 131071, 69247, 1783, 127, 43]⟩ = true := by decide +kernel
  have branch555 : replayAt 45 ⟨34635578104737067103834860653924901233623040,34635955153714014637785496968501804309252735,699008,0,[699007, 131071, 69247, 1783, 73, 61]⟩ = true := by decide +kernel
  have branch556 : replayAt 45 ⟨11308411602407286329635150438737978190725120,11308501335531795193294658672434449561836415,228224,0,[228223, 131071, 69247, 127, 73, 61, 43]⟩ = true := by decide +kernel
  have branch557 : replayAt 45 ⟨7597839045367395502723616701027079096893440,7597883076142364615109884090801896357787385,153338,0,[153337, 131071, 69247, 127, 73, 61]⟩ = true := by decide +kernel
  have branch559 : replayAt 44 ⟨6762611072825195741703094124772330765704673361920,6762655489142175330597488530429091581008494421795,524288,0,[524287, 260317, 131071, 69247, 127, 61, 43]⟩ = true := by decide +kernel
  have branch560 : replayAt 44 ⟨6445613678786514691310761587673627761062266798080,6445655408458965369403020847416113279629927417635,499712,0,[499711, 260317, 131071, 69247, 127, 43]⟩ = true := by decide +kernel
  have branch561 : replayAt 44 ⟨4330646690434689558224417941718218651963710504960,4330670495150673909558681774813898675119800686755,335744,0,[335743, 260317, 131071, 69247, 127]⟩ = true := by decide +kernel
  have branch562 : replayAt 44 ⟨9016264421068943834336083255708422439334282526720,9016327937749371148464407214349484192371744216995,699008,0,[699007, 260317, 131071, 69247, 61]⟩ = true := by decide +kernel
  have branch563 : replayAt 44 ⟨6715479380205675048419663823235926925414823362560,6715523397067938302675752490645179523992003380405,520634,0,[520633, 131071, 69247, 127, 61, 43]⟩ = true := by decide +kernel
  have branch558 : replayAt 45 ⟨12898656983995810969740093469185506373795840,12898766303841551155373847778848400935000285,260318,0,[260317, 131071, 69247, 127, 61, 43]⟩ = true := by
    apply replay_of_children (ch := [⟨6762611072825195741703094124772330765704673361920,6762655489142175330597488530429091581008494421795,524288,0,[524287, 260317, 131071, 69247, 127, 61, 43]⟩,
      ⟨6445613678786514691310761587673627761062266798080,6445655408458965369403020847416113279629927417635,499712,0,[499711, 260317, 131071, 69247, 127, 43]⟩,
      ⟨4330646690434689558224417941718218651963710504960,4330670495150673909558681774813898675119800686755,335744,0,[335743, 260317, 131071, 69247, 127]⟩,
      ⟨9016264421068943834336083255708422439334282526720,9016327937749371148464407214349484192371744216995,699008,0,[699007, 260317, 131071, 69247, 61]⟩,
      ⟨6715479380205675048419663823235926925414823362560,6715523397067938302675752490645179523992003380405,520634,0,[520633, 131071, 69247, 127, 61, 43]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch559 (replay_cons branch560 (replay_cons branch561 (replay_cons branch562 (replay_cons branch563 rfl)))))
  have branch565 : replayAt 44 ⟨3597834409913462223324657986448187129070994063360,3597845882742069430964700649764387959021536887555,524288,0,[524287, 138493, 131071, 1783, 127, 73, 61, 43]⟩ = true := by decide +kernel
  have branch568 : replayAt 42 ⟨11557987428192084116331262100524287941775886077006709826519040,11557999357222392499509926885487491445398752019826417181661955,6428672,0,[6428671, 524287, 499711, 138493, 131071, 1783, 127]⟩ = true := by decide +kernel
  have branch569 : replayAt 42 ⟨20107731553156091544850277900912117378158048380545919835176960,20107753636341571214076200204988956696765662487821381388888835,11184128,0,[11184127, 524287, 499711, 138493, 131071, 1783, 73]⟩ = true := by decide +kernel
  have branch570 : replayAt 42 ⟨29953330791375706365434070240166868314224425690847330844016640,29953364567746497542276266727066669548004641023357249005108355,16660352,0,[16660351, 524287, 499711, 138493, 131071, 127, 43]⟩ = true := by decide +kernel
  have branch571 : replayAt 42 ⟨20124894125455552714276015942612114648619536011038050410823680,20124916229024264877945500992359917754399157262523845238480165,11193674,0,[11193673, 524287, 499711, 138493, 131071, 127]⟩ = true := by decide +kernel
  have branch572 : replayAt 42 ⟨3256911824062255743501820993579787907454196971521927240744960,3256913894270061264211486218704690116450019770839119008865835,1811528,0,[1811527, 524287, 499711, 138493, 131071, 73, 43]⟩ = true := by decide +kernel
  have branch573 : replayAt 42 ⟨7540802057783951184750591623416190192022276023411847242711040,7540809215779827807537825554911817113083570310714199967449955,4194272,0,[4194271, 524287, 499711, 138493, 1783, 127, 73, 43]⟩ = true := by decide +kernel
  have branch575 : replayAt 41 ⟨72152737396266188860713298311710688471871749758876182323392749240320,72152752393262667449845616665400317009521740861172690856854678722295,38273024,0,[38273023, 1048573, 499711, 138493, 131071, 1783, 127, 43]⟩ = true := by decide +kernel
  have branch576 : replayAt 41 ⟨12119405109529086410197936825795154704259707967311233749632375848960,12119406060000755770388622564096275367376105601685445743426821140215,6428672,0,[6428671, 1048573, 499711, 138493, 131071, 1783, 127]⟩ = true := by decide +kernel
  have branch577 : replayAt 41 ⟨21084444505619095535549835299671022567684697422582557345250845655040,21084447553719590352657523477545885290397661011842329347091332382455,11184128,0,[11184127, 1048573, 499711, 138493, 131071, 1783, 73]⟩ = true := by decide +kernel
  have branch578 : replayAt 41 ⟨31408283881235989926428664768012733775719562944354549092433904271360,31408289344895648167397251830800478887959870451784780661033483127415,16660352,0,[16660351, 1048573, 499711, 138493, 131071, 127, 43]⟩ = true := by decide +kernel
  have branch579 : replayAt 41 ⟨21102440732705430731819259141008555505561581353238212671479029432320,21102443785016660495861947812061816039483587528236415973248862054545,11193674,0,[11193673, 1048573, 499711, 138493, 131071, 127]⟩ = true := by decide +kernel
  have branch580 : replayAt 41 ⟨54641808944068092063786855144350920404334034163466133352590490992640,54641819843879197673480755215510732511139279312700076395530319675255,28984448,0,[28984447, 1048573, 499711, 138493, 131071, 73, 43]⟩ = true := by decide +kernel
  have branch581 : replayAt 41 ⟨126513423631019981273578669774912131430553056943568868970855776911360,126513451347262564611646029084066184930995791156675008651297143047415,67108352,0,[67108351, 1048573, 499711, 138493, 1783, 127, 73, 43]⟩ = true := by decide +kernel
  have branch582 : replayAt 41 ⟨62762518754451318834939418208647815201875930593098618591010483077120,62762531554336058126589219642510530513658644392098571432551963303945,33292034,0,[33292033, 1048573, 499711, 138493, 1783, 73, 43]⟩ = true := by decide +kernel
  have branch583 : replayAt 41 ⟨120583785574384543228863117417069977548986996815328606408540621373440,120583811903217750814539717118460100073157486863668303741928925057655,63963008,0,[63963007, 1048573, 138493, 131071, 1783, 127, 73, 43]⟩ = true := by decide +kernel
  have branch574 : replayAt 42 ⟨1885211301732159676243855157922997891984488859800474149191680,1885211742831567484226307826935967848934267378387452981094665,1048574,0,[1048573, 499711, 138493, 131071, 1783, 127, 73, 43]⟩ = true := by
    apply replay_of_children (ch := [⟨72152737396266188860713298311710688471871749758876182323392749240320,72152752393262667449845616665400317009521740861172690856854678722295,38273024,0,[38273023, 1048573, 499711, 138493, 131071, 1783, 127, 43]⟩,
      ⟨12119405109529086410197936825795154704259707967311233749632375848960,12119406060000755770388622564096275367376105601685445743426821140215,6428672,0,[6428671, 1048573, 499711, 138493, 131071, 1783, 127]⟩,
      ⟨21084444505619095535549835299671022567684697422582557345250845655040,21084447553719590352657523477545885290397661011842329347091332382455,11184128,0,[11184127, 1048573, 499711, 138493, 131071, 1783, 73]⟩,
      ⟨31408283881235989926428664768012733775719562944354549092433904271360,31408289344895648167397251830800478887959870451784780661033483127415,16660352,0,[16660351, 1048573, 499711, 138493, 131071, 127, 43]⟩,
      ⟨21102440732705430731819259141008555505561581353238212671479029432320,21102443785016660495861947812061816039483587528236415973248862054545,11193674,0,[11193673, 1048573, 499711, 138493, 131071, 127]⟩,
      ⟨54641808944068092063786855144350920404334034163466133352590490992640,54641819843879197673480755215510732511139279312700076395530319675255,28984448,0,[28984447, 1048573, 499711, 138493, 131071, 73, 43]⟩,
      ⟨126513423631019981273578669774912131430553056943568868970855776911360,126513451347262564611646029084066184930995791156675008651297143047415,67108352,0,[67108351, 1048573, 499711, 138493, 1783, 127, 73, 43]⟩,
      ⟨62762518754451318834939418208647815201875930593098618591010483077120,62762531554336058126589219642510530513658644392098571432551963303945,33292034,0,[33292033, 1048573, 499711, 138493, 1783, 73, 43]⟩,
      ⟨120583785574384543228863117417069977548986996815328606408540621373440,120583811903217750814539717118460100073157486863668303741928925057655,63963008,0,[63963007, 1048573, 138493, 131071, 1783, 127, 73, 43]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch575 (replay_cons branch576 (replay_cons branch577 (replay_cons branch578 (replay_cons branch579 (replay_cons branch580 (replay_cons branch581 (replay_cons branch582 (replay_cons branch583 rfl)))))))))
  have branch584 : replayAt 42 ⟨30163380827714554819901682526767966271751821756807586387066880,30163414853552538411454786482998381499129348913367541952463715,16777184,0,[16777183, 499711, 138493, 131071, 1783, 127, 73, 43]⟩ = true := by decide +kernel
  have branch567 : replayAt 43 ⟨1797881028646676034542011491723996486642324585389752320,1797883163910922257416801526394412071390611219616996605,524288,0,[524287, 499711, 138493, 131071, 1783, 127, 73, 43]⟩ = true := by
    apply replay_of_children (ch := [⟨11557987428192084116331262100524287941775886077006709826519040,11557999357222392499509926885487491445398752019826417181661955,6428672,0,[6428671, 524287, 499711, 138493, 131071, 1783, 127]⟩,
      ⟨20107731553156091544850277900912117378158048380545919835176960,20107753636341571214076200204988956696765662487821381388888835,11184128,0,[11184127, 524287, 499711, 138493, 131071, 1783, 73]⟩,
      ⟨29953330791375706365434070240166868314224425690847330844016640,29953364567746497542276266727066669548004641023357249005108355,16660352,0,[16660351, 524287, 499711, 138493, 131071, 127, 43]⟩,
      ⟨20124894125455552714276015942612114648619536011038050410823680,20124916229024264877945500992359917754399157262523845238480165,11193674,0,[11193673, 524287, 499711, 138493, 131071, 127]⟩,
      ⟨3256911824062255743501820993579787907454196971521927240744960,3256913894270061264211486218704690116450019770839119008865835,1811528,0,[1811527, 524287, 499711, 138493, 131071, 73, 43]⟩,
      ⟨7540802057783951184750591623416190192022276023411847242711040,7540809215779827807537825554911817113083570310714199967449955,4194272,0,[4194271, 524287, 499711, 138493, 1783, 127, 73, 43]⟩,
      ⟨1885211301732159676243855157922997891984488859800474149191680,1885211742831567484226307826935967848934267378387452981094665,1048574,0,[1048573, 499711, 138493, 131071, 1783, 127, 73, 43]⟩,
      ⟨30163380827714554819901682526767966271751821756807586387066880,30163414853552538411454786482998381499129348913367541952463715,16777184,0,[16777183, 499711, 138493, 131071, 1783, 127, 73, 43]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch568 (replay_cons branch569 (replay_cons branch570 (replay_cons branch571 (replay_cons branch572 (replay_cons branch573 (replay_cons branch574 (replay_cons branch584 rfl))))))))
  have branch585 : replayAt 43 ⟨2397028392929564898592266786207213089246517226761093120,2397032382561234656571965706875010821909635327198305405,699008,0,[699007, 499711, 138493, 131071, 1783, 73]⟩ = true := by decide +kernel
  have branch586 : replayAt 43 ⟨6212066314816009032252923953208518805416482871097425920,6212082112030359830038673891789592563710371935293301205,1811528,0,[1811527, 499711, 138493, 131071, 73, 43]⟩ = true := by decide +kernel
  have branch587 : replayAt 43 ⟨14382938495223905915738280531723385223431160017799086080,14382979581373995173517225403093758023913563202433399965,4194272,0,[4194271, 499711, 138493, 1783, 127, 73, 43]⟩ = true := by decide +kernel
  have branch566 : replayAt 44 ⟨3429185921948768681606314643333428357395791216640,3429196535315432687472322461541888453062180102915,499712,0,[499711, 138493, 131071, 1783, 127, 73, 43]⟩ = true := by
    apply replay_of_children (ch := [⟨1797881028646676034542011491723996486642324585389752320,1797883163910922257416801526394412071390611219616996605,524288,0,[524287, 499711, 138493, 131071, 1783, 127, 73, 43]⟩,
      ⟨2397028392929564898592266786207213089246517226761093120,2397032382561234656571965706875010821909635327198305405,699008,0,[699007, 499711, 138493, 131071, 1783, 73]⟩,
      ⟨6212066314816009032252923953208518805416482871097425920,6212082112030359830038673891789592563710371935293301205,1811528,0,[1811527, 499711, 138493, 131071, 73, 43]⟩,
      ⟨14382938495223905915738280531723385223431160017799086080,14382979581373995173517225403093758023913563202433399965,4194272,0,[4194271, 499711, 138493, 1783, 127, 73, 43]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch567 (replay_cons branch585 (replay_cons branch586 (replay_cons branch587 rfl))))
  have branch588 : replayAt 44 ⟨2303984291309328957954242650989647177625297223680,2303989170453340664484111736994899561739596555395,335744,0,[335743, 138493, 131071, 1783, 127, 73]⟩ = true := by decide +kernel
  have branch589 : replayAt 44 ⟨3911415192222814277457202640052191720154574356480,3911428263113472125895841343490597977914715908995,569984,0,[569983, 138493, 131071, 1783, 127, 43]⟩ = true := by decide +kernel
  have branch590 : replayAt 44 ⟨4796819754037455371478505191404675271449389301760,4796837337103315029230826831658720384201339028355,699008,0,[699007, 138493, 131071, 1783, 73, 61]⟩ = true := by decide +kernel
  have branch591 : replayAt 44 ⟨18287875312267798603761801042230324472400796712960,18287961648092522883896998011586500687580939627755,2664968,0,[2664967, 138493, 131071, 1783, 73]⟩ = true := by decide +kernel
  have branch593 : replayAt 43 ⟨12521960445613372537454712850562053655012752874023157760,12521967826292835834801609160605043356734706385200459645,7995392,0,[7995391, 228223, 138493, 131071, 127, 73, 43]⟩ = true := by decide +kernel
  have branch594 : replayAt 43 ⟨10068246372638416084802854415449356153454157600296796160,10068252000161316843535218673372694929013860814568421245,6428672,0,[6428671, 228223, 138493, 131071, 127, 61]⟩ = true := by decide +kernel
  have branch595 : replayAt 43 ⟨17515990264727107435204965900850249746420246784077987840,17516001213595809781732027446383823097860662664251549565,11184128,0,[11184127, 228223, 138493, 131071, 73, 61]⟩ = true := by decide +kernel
  have branch596 : replayAt 43 ⟨4173732055267006068544933281061973572389199429018583040,4173733471212619850131624577198305946421784784665129365,2664968,0,[2664967, 228223, 138493, 131071, 73]⟩ = true := by decide +kernel
  have branch597 : replayAt 43 ⟨16694928221068024274179733124247894289556797716074332160,16694938583295305785941233423664714350079808640892385245,10659872,0,[10659871, 228223, 138493, 131071, 73]⟩ = true := by decide +kernel
  have branch599 : replayAt 42 ⟨52520508082143691259415253377152605907717649022434857944350720,52520526516753078849669180055660075804895033684961117075693795,7995392,0,[7995391, 4194271, 228223, 138493, 127, 73, 43]⟩ = true := by decide +kernel
  have branch600 : replayAt 42 ⟨210082032328574765037661013508610423630870596089739431777402880,210082125773563195807056566687627464820585941045640026629234915,31981568,0,[31981567, 4194271, 228223, 138493, 127, 73, 43]⟩ = true := by decide +kernel
  have branch601 : replayAt 42 ⟨42228963849858874708838237794795601932460476506512043823595520,42228977384968606558651305160385566532609895012580706743687395,6428672,0,[6428671, 4194271, 228223, 138493, 127, 61]⟩ = true := by decide +kernel
  have branch602 : replayAt 42 ⟨73466827519617494356472002738890978704417541319548350213652480,73466855926149710689034972489571724088487139453453011045542115,11184128,0,[11184127, 4194271, 228223, 138493, 73, 61]⟩ = true := by decide +kernel
  have branch603 : replayAt 42 ⟨70023069979635424308512377610505464077647969070194521297387520,70023096746696585494105523053107625121823589068044345553931395,10659872,0,[10659871, 4194271, 228223, 138493, 73]⟩ = true := by decide +kernel
  have branch604 : replayAt 42 ⟨191892736872936085590060312684008375673620725743582712996823040,191892821658539217941730611817572443653319241298940237682152035,29212544,0,[29212543, 4194271, 138493, 127, 73, 61, 43]⟩ = true := by decide +kernel
  have branch605 : replayAt 42 ⟨218877652995692722626162544155197053502723640301274032012001280,218877750628015867983929284407464841742114406777187875402757465,33320558,0,[33320557, 4194271, 138493, 127, 61, 43]⟩ = true := by decide +kernel
  have branch606 : replayAt 42 ⟨220412201382197047581725948343689202513816769942463733175418880,220412299745073268522573512957738712064251439077314756822321915,33554168,0,[33554167, 228223, 138493, 127, 73, 61, 43]⟩ = true := by decide +kernel
  have branch598 : replayAt 43 ⟨6568847166235713178217559986696412872279138911817564160,6568850293469459948821662387200335268768598519442153245,4194272,0,[4194271, 228223, 138493, 127, 73, 61, 43]⟩ = true := by
    apply replay_of_children (ch := [⟨52520508082143691259415253377152605907717649022434857944350720,52520526516753078849669180055660075804895033684961117075693795,7995392,0,[7995391, 4194271, 228223, 138493, 127, 73, 43]⟩,
      ⟨210082032328574765037661013508610423630870596089739431777402880,210082125773563195807056566687627464820585941045640026629234915,31981568,0,[31981567, 4194271, 228223, 138493, 127, 73, 43]⟩,
      ⟨42228963849858874708838237794795601932460476506512043823595520,42228977384968606558651305160385566532609895012580706743687395,6428672,0,[6428671, 4194271, 228223, 138493, 127, 61]⟩,
      ⟨73466827519617494356472002738890978704417541319548350213652480,73466855926149710689034972489571724088487139453453011045542115,11184128,0,[11184127, 4194271, 228223, 138493, 73, 61]⟩,
      ⟨70023069979635424308512377610505464077647969070194521297387520,70023096746696585494105523053107625121823589068044345553931395,10659872,0,[10659871, 4194271, 228223, 138493, 73]⟩,
      ⟨191892736872936085590060312684008375673620725743582712996823040,191892821658539217941730611817572443653319241298940237682152035,29212544,0,[29212543, 4194271, 138493, 127, 73, 61, 43]⟩,
      ⟨218877652995692722626162544155197053502723640301274032012001280,218877750628015867983929284407464841742114406777187875402757465,33320558,0,[33320557, 4194271, 138493, 127, 61, 43]⟩,
      ⟨220412201382197047581725948343689202513816769942463733175418880,220412299745073268522573512957738712064251439077314756822321915,33554168,0,[33554167, 228223, 138493, 127, 73, 61, 43]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch599 (replay_cons branch600 (replay_cons branch601 (replay_cons branch602 (replay_cons branch603 (replay_cons branch604 (replay_cons branch605 (replay_cons branch606 rfl))))))))
  have branch592 : replayAt 44 ⟨1566147156463794712936490524862577551546284769280,1566148275461804911704957163521464223167410622595,228224,0,[228223, 138493, 131071, 127, 73, 61, 43]⟩ = true := by
    apply replay_of_children (ch := [⟨12521960445613372537454712850562053655012752874023157760,12521967826292835834801609160605043356734706385200459645,7995392,0,[7995391, 228223, 138493, 131071, 127, 73, 43]⟩,
      ⟨10068246372638416084802854415449356153454157600296796160,10068252000161316843535218673372694929013860814568421245,6428672,0,[6428671, 228223, 138493, 131071, 127, 61]⟩,
      ⟨17515990264727107435204965900850249746420246784077987840,17516001213595809781732027446383823097860662664251549565,11184128,0,[11184127, 228223, 138493, 131071, 73, 61]⟩,
      ⟨4173732055267006068544933281061973572389199429018583040,4173733471212619850131624577198305946421784784665129365,2664968,0,[2664967, 228223, 138493, 131071, 73]⟩,
      ⟨16694928221068024274179733124247894289556797716074332160,16694938583295305785941233423664714350079808640892385245,10659872,0,[10659871, 228223, 138493, 131071, 73]⟩,
      ⟨6568847166235713178217559986696412872279138911817564160,6568850293469459948821662387200335268768598519442153245,4194272,0,[4194271, 228223, 138493, 127, 73, 61, 43]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch593 (replay_cons branch594 (replay_cons branch595 (replay_cons branch596 (replay_cons branch597 (replay_cons branch598 rfl))))))
  have branch607 : replayAt 44 ⟨1786386600341515844443184504921377519732481064960,1786388841717927944161190300436051590690994470505,260318,0,[260317, 138493, 131071, 127, 61, 43]⟩ = true := by decide +kernel
  have branch608 : replayAt 44 ⟨12431293054431370533933393541096709315398635356160,12431349544097207846212458584641107687664213786155,1811528,0,[1811527, 138493, 131071, 73, 61, 43]⟩ = true := by decide +kernel
  have branch564 : replayAt 45 ⟨6862324542834209868096652958771108873502720,6862359514430206034032315601501444741184765,138494,0,[138493, 131071, 1783, 127, 73, 61, 43]⟩ = true := by
    apply replay_of_children (ch := [⟨3597834409913462223324657986448187129070994063360,3597845882742069430964700649764387959021536887555,524288,0,[524287, 138493, 131071, 1783, 127, 73, 61, 43]⟩,
      ⟨3429185921948768681606314643333428357395791216640,3429196535315432687472322461541888453062180102915,499712,0,[499711, 138493, 131071, 1783, 127, 73, 43]⟩,
      ⟨2303984291309328957954242650989647177625297223680,2303989170453340664484111736994899561739596555395,335744,0,[335743, 138493, 131071, 1783, 127, 73]⟩,
      ⟨3911415192222814277457202640052191720154574356480,3911428263113472125895841343490597977914715908995,569984,0,[569983, 138493, 131071, 1783, 127, 43]⟩,
      ⟨4796819754037455371478505191404675271449389301760,4796837337103315029230826831658720384201339028355,699008,0,[699007, 138493, 131071, 1783, 73, 61]⟩,
      ⟨18287875312267798603761801042230324472400796712960,18287961648092522883896998011586500687580939627755,2664968,0,[2664967, 138493, 131071, 1783, 73]⟩,
      ⟨1566147156463794712936490524862577551546284769280,1566148275461804911704957163521464223167410622595,228224,0,[228223, 138493, 131071, 127, 73, 61, 43]⟩,
      ⟨1786386600341515844443184504921377519732481064960,1786388841717927944161190300436051590690994470505,260318,0,[260317, 138493, 131071, 127, 61, 43]⟩,
      ⟨12431293054431370533933393541096709315398635356160,12431349544097207846212458584641107687664213786155,1811528,0,[1811527, 138493, 131071, 73, 61, 43]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch565 (replay_cons branch566 (replay_cons branch588 (replay_cons branch589 (replay_cons branch590 (replay_cons branch591 (replay_cons branch592 (replay_cons branch607 (replay_cons branch608 rfl)))))))))
  have branch514 : replayAt 46 ⟨49549616177121101766839379025597562880,49550226469425935130528731426869551105,131072,0,[131071, 69247, 1783, 127, 73, 61, 43]⟩ = true := by
    apply replay_of_children (ch := [⟨25978269166270468203132684350572495047229440,25978539584975915251779517013599156340187135,524288,0,[524287, 131071, 69247, 1783, 127, 73, 61, 43]⟩,
      ⟨24760537799101540006110839771639409341890560,24760793219263303470011642910052410252230655,499712,0,[499711, 131071, 69247, 1783, 127, 73, 43]⟩,
      ⟨16635986333771347191605720471570228151582720,16636141685524471738529107875451463696646015,335744,0,[335743, 131071, 69247, 1783, 127, 73]⟩,
      ⟨7407865816944313198549554521842938040811520,7407907507858585579819436934511278498850815,149504,0,[149503, 131071, 69247, 1783, 127, 61, 43]⟩,
      ⟨28242488427100194069470176614526201280593920,28242786733722802783504157924881387347481215,569984,0,[569983, 131071, 69247, 1783, 127, 43]⟩,
      ⟨34635578104737067103834860653924901233623040,34635955153714014637785496968501804309252735,699008,0,[699007, 131071, 69247, 1783, 73, 61]⟩,
      ⟨11308411602407286329635150438737978190725120,11308501335531795193294658672434449561836415,228224,0,[228223, 131071, 69247, 127, 73, 61, 43]⟩,
      ⟨7597839045367395502723616701027079096893440,7597883076142364615109884090801896357787385,153338,0,[153337, 131071, 69247, 127, 73, 61]⟩,
      ⟨12898656983995810969740093469185506373795840,12898766303841551155373847778848400935000285,260318,0,[260317, 131071, 69247, 127, 61, 43]⟩,
      ⟨6862324542834209868096652958771108873502720,6862359514430206034032315601501444741184765,138494,0,[138493, 131071, 1783, 127, 73, 61, 43]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch515 (replay_cons branch516 (replay_cons branch517 (replay_cons branch518 (replay_cons branch554 (replay_cons branch555 (replay_cons branch556 (replay_cons branch557 (replay_cons branch558 (replay_cons branch564 rfl))))))))))
  have branch609 : replayAt 46 ⟨198198464708484407067357516102390251520,198202040001036958990009361442265309185,524288,0,[524287, 69247, 1783, 127, 73, 61, 43]⟩ = true := by decide +kernel
  have branch610 : replayAt 46 ⟨188907911675274200486075132535090708480,188911301655311269998791822066303074305,499712,0,[499711, 69247, 1783, 127, 73, 43]⟩ = true := by decide +kernel
  have branch611 : replayAt 46 ⟨126922503156824853451581729672014069760,126924656754922688760512301542305038465,335744,0,[335743, 69247, 1783, 127, 73]⟩ = true := by decide +kernel
  have branch612 : replayAt 46 ⟨56517530952028756702801166701072220160,56518280228720201873941885958841227265,149504,0,[149503, 69247, 1783, 127, 61, 43]⟩ = true := by decide +kernel
  have branch616 : replayAt 43 ⟨20863697034153255946703940424358253682065443407307735040,20863703895057131297189384217376507495770352294878668895,7995392,0,[7995391, 524287, 131071, 100447, 69247, 1783, 127]⟩ = true := by decide +kernel
  have branch617 : replayAt 43 ⟨83454788136613023786815761697433014728261773629230940160,83454823408627622264984814755997466378064779887846123615,31981568,0,[31981567, 524287, 131071, 100447, 69247, 1783, 127]⟩ = true := by decide +kernel
  have branch618 : replayAt 43 ⟨75633907852694310800262342687501718141979077077903605760,75633939574684588165285094351381422191392328438001237215,28984448,0,[28984447, 524287, 131071, 100447, 69247, 61]⟩ = true := by decide +kernel
  have branch619 : replayAt 43 ⟨5782324332911799254536243926763960011854771386822164480,5782324348136167751250170011127317612034234593565033535,2215904,0,[2215903, 524287, 131071, 100447, 1783, 127, 61]⟩ = true := by decide +kernel
  have branch622 : replayAt 41 ⟨2536371663586628496690920047496945413343476045839763721765599303434240,2536371805426541134891139673377138330541158896153402061983788206823615,28984448,0,[28984447, 7995391, 4194271, 524287, 100447, 69247]⟩ = true := by decide +kernel
  have branch623 : replayAt 41 ⟨4500438074240726239631742414331780480286028384903206514018029477560320,4500438393678659475206856359066557127463911135910391584482593437430335,51428864,0,[51428863, 7995391, 4194271, 524287, 69247, 1783, 127]⟩ = true := by decide +kernel
  have branch624 : replayAt 41 ⟨1468138157827913998176779380657689000584711940025428480700624844881920,1468138203074271994117960414383910025532090083790234896200688520264735,16777184,0,[16777183, 7995391, 4194271, 100447, 69247, 1783, 127]⟩ = true := by decide +kernel
  have branch625 : replayAt 41 ⟨2936258814051770629944533542549455690381146363252566790315557351587840,2936258992050932262827261372998489621867867479930423043984533525321015,33554168,0,[33554167, 7995391, 524287, 100447, 69247, 1783, 127]⟩ = true := by decide +kernel
  have branch626 : replayAt 41 ⟨1399321675658308704225528940863503757969633113980492870047494213468160,1399321714682030361853571791705577458503496147247204501715391801875645,15990782,0,[15990781, 4194271, 524287, 100447, 69247, 1783, 127]⟩ = true := by decide +kernel
  have branch621 : replayAt 42 ⟨87508020286832045126093829611553941387583991450855428461690880,87508028199625169142993815730799981470792211290193049464900545,7995392,0,[7995391, 4194271, 524287, 100447, 69247, 1783, 127]⟩ = true := by
    apply replay_of_children (ch := [⟨2536371663586628496690920047496945413343476045839763721765599303434240,2536371805426541134891139673377138330541158896153402061983788206823615,28984448,0,[28984447, 7995391, 4194271, 524287, 100447, 69247]⟩,
      ⟨4500438074240726239631742414331780480286028384903206514018029477560320,4500438393678659475206856359066557127463911135910391584482593437430335,51428864,0,[51428863, 7995391, 4194271, 524287, 69247, 1783, 127]⟩,
      ⟨1468138157827913998176779380657689000584711940025428480700624844881920,1468138203074271994117960414383910025532090083790234896200688520264735,16777184,0,[16777183, 7995391, 4194271, 100447, 69247, 1783, 127]⟩,
      ⟨2936258814051770629944533542549455690381146363252566790315557351587840,2936258992050932262827261372998489621867867479930423043984533525321015,33554168,0,[33554167, 7995391, 524287, 100447, 69247, 1783, 127]⟩,
      ⟨1399321675658308704225528940863503757969633113980492870047494213468160,1399321714682030361853571791705577458503496147247204501715391801875645,15990782,0,[15990781, 4194271, 524287, 100447, 69247, 1783, 127]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch622 (replay_cons branch623 (replay_cons branch624 (replay_cons branch625 (replay_cons branch626 rfl)))))
  have branch627 : replayAt 42 ⟨350032081147328180504375318446215765550335965803421713846763520,350032145632927985864980123971452249302992142404976248740809665,31981568,0,[31981567, 4194271, 524287, 100447, 69247, 1783, 127]⟩ = true := by decide +kernel
  have branch628 : replayAt 42 ⟨694594911026729358188369772541709409763947932141164963414671360,694595049764137932812587153537308350832754551993129197790440385,63463424,0,[63463423, 4194271, 524287, 100447, 69247, 1783]⟩ = true := by decide +kernel
  have branch629 : replayAt 42 ⟨317229181957135872348837936588593206354794867573692912338206720,317229239373851902288598477970262909036113292789983887214995265,28984448,0,[28984447, 4194271, 524287, 100447, 69247, 61]⟩ = true := by decide +kernel
  have branch630 : replayAt 42 ⟨562878977571171774896308075242812419989667596648570390797352960,562879087924362857952394868376863261279393482558938216340213185,51428864,0,[51428863, 4194271, 524287, 69247, 1783, 127, 61]⟩ = true := by decide +kernel
  have branch631 : replayAt 42 ⟨183623036597569449775167919303730073595479988976829213714677760,183623065222735447724565367020063187095176469016991776412271585,16777184,0,[16777183, 4194271, 100447, 69247, 1783, 127, 61]⟩ = true := by decide +kernel
  have branch632 : replayAt 42 ⟨367243884233789991778331011481295187325542808064015721845227520,367243952428459379013141617839388920675407554168448177704446665,33554168,0,[33554167, 524287, 100447, 69247, 1783, 127, 61]⟩ = true := by decide +kernel
  have branch620 : replayAt 43 ⟨10944806744538860024135630824799327085849448213527920640,10944809103097668287016084107806607765748068016960402495,4194272,0,[4194271, 524287, 100447, 69247, 1783, 127, 61]⟩ = true := by
    apply replay_of_children (ch := [⟨87508020286832045126093829611553941387583991450855428461690880,87508028199625169142993815730799981470792211290193049464900545,7995392,0,[7995391, 4194271, 524287, 100447, 69247, 1783, 127]⟩,
      ⟨350032081147328180504375318446215765550335965803421713846763520,350032145632927985864980123971452249302992142404976248740809665,31981568,0,[31981567, 4194271, 524287, 100447, 69247, 1783, 127]⟩,
      ⟨694594911026729358188369772541709409763947932141164963414671360,694595049764137932812587153537308350832754551993129197790440385,63463424,0,[63463423, 4194271, 524287, 100447, 69247, 1783]⟩,
      ⟨317229181957135872348837936588593206354794867573692912338206720,317229239373851902288598477970262909036113292789983887214995265,28984448,0,[28984447, 4194271, 524287, 100447, 69247, 61]⟩,
      ⟨562878977571171774896308075242812419989667596648570390797352960,562879087924362857952394868376863261279393482558938216340213185,51428864,0,[51428863, 4194271, 524287, 69247, 1783, 127, 61]⟩,
      ⟨183623036597569449775167919303730073595479988976829213714677760,183623065222735447724565367020063187095176469016991776412271585,16777184,0,[16777183, 4194271, 100447, 69247, 1783, 127, 61]⟩,
      ⟨367243884233789991778331011481295187325542808064015721845227520,367243952428459379013141617839388920675407554168448177704446665,33554168,0,[33554167, 524287, 100447, 69247, 1783, 127, 61]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch621 (replay_cons branch627 (replay_cons branch628 (replay_cons branch629 (replay_cons branch630 (replay_cons branch631 (replay_cons branch632 rfl)))))))
  have branch633 : replayAt 43 ⟨86874403534777201441576569671844658743929995194877870080,86874440359010654016965747718226395804024334647639668385,33292034,0,[33292033, 524287, 100447, 69247, 1783, 61]⟩ = true := by decide +kernel
  have branch634 : replayAt 43 ⟨43779477486812836595997569853297562388772113247979438080,43779494749560876663564506685443832097443505442779395135,16777184,0,[16777183, 131071, 100447, 69247, 1783, 127, 61]⟩ = true := by decide +kernel
  have branch615 : replayAt 44 ⟨2609465181213535990068271877646305982504102789120,2609466365692075759295497145464994456902777149345,524288,0,[524287, 131071, 100447, 69247, 1783, 127, 61]⟩ = true := by
    apply replay_of_children (ch := [⟨20863697034153255946703940424358253682065443407307735040,20863703895057131297189384217376507495770352294878668895,7995392,0,[7995391, 524287, 131071, 100447, 69247, 1783, 127]⟩,
      ⟨83454788136613023786815761697433014728261773629230940160,83454823408627622264984814755997466378064779887846123615,31981568,0,[31981567, 524287, 131071, 100447, 69247, 1783, 127]⟩,
      ⟨75633907852694310800262342687501718141979077077903605760,75633939574684588165285094351381422191392328438001237215,28984448,0,[28984447, 524287, 131071, 100447, 69247, 61]⟩,
      ⟨5782324332911799254536243926763960011854771386822164480,5782324348136167751250170011127317612034234593565033535,2215904,0,[2215903, 524287, 131071, 100447, 1783, 127, 61]⟩,
      ⟨10944806744538860024135630824799327085849448213527920640,10944809103097668287016084107806607765748068016960402495,4194272,0,[4194271, 524287, 100447, 69247, 1783, 127, 61]⟩,
      ⟨86874403534777201441576569671844658743929995194877870080,86874440359010654016965747718226395804024334647639668385,33292034,0,[33292033, 524287, 100447, 69247, 1783, 61]⟩,
      ⟨43779477486812836595997569853297562388772113247979438080,43779494749560876663564506685443832097443505442779395135,16777184,0,[16777183, 131071, 100447, 69247, 1783, 127, 61]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch616 (replay_cons branch617 (replay_cons branch618 (replay_cons branch619 (replay_cons branch620 (replay_cons branch633 (replay_cons branch634 rfl)))))))
  have branch635 : replayAt 44 ⟨2487146500844151490533821633381635389574222970880,2487147396495341043652259495386034452605812602785,499712,0,[499711, 131071, 100447, 69247, 1783, 127]⟩ = true := by decide +kernel
  have branch636 : replayAt 44 ⟨9016264421068943834336083255708422439334282526720,9016280733726125049847305116153490385093884038745,1811528,0,[1811527, 131071, 100447, 69247, 61]⟩ = true := by decide +kernel
  have branch637 : replayAt 44 ⟨11028908410857771405289161542442245506009619496960,11028929475909507104410694926876534440171575098305,2215904,0,[2215903, 131071, 100447, 1783, 127, 61]⟩ = true := by decide +kernel
  have branch638 : replayAt 44 ⟨20875562180593223617812406205748228236864944865280,20875606496246651713691325758232814786077221096385,4194272,0,[4194271, 100447, 69247, 1783, 127, 61]⟩ = true := by decide +kernel
  have branch614 : replayAt 45 ⟨4977159845759460430275481944363223996170240,4977171598174426906056219485634765799843935,131072,0,[131071, 100447, 69247, 1783, 127, 61]⟩ = true := by
    apply replay_of_children (ch := [⟨2609465181213535990068271877646305982504102789120,2609466365692075759295497145464994456902777149345,524288,0,[524287, 131071, 100447, 69247, 1783, 127, 61]⟩,
      ⟨2487146500844151490533821633381635389574222970880,2487147396495341043652259495386034452605812602785,499712,0,[499711, 131071, 100447, 69247, 1783, 127]⟩,
      ⟨9016264421068943834336083255708422439334282526720,9016280733726125049847305116153490385093884038745,1811528,0,[1811527, 131071, 100447, 69247, 61]⟩,
      ⟨11028908410857771405289161542442245506009619496960,11028929475909507104410694926876534440171575098305,2215904,0,[2215903, 131071, 100447, 1783, 127, 61]⟩,
      ⟨20875562180593223617812406205748228236864944865280,20875606496246651713691325758232814786077221096385,4194272,0,[4194271, 100447, 69247, 1783, 127, 61]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch615 (replay_cons branch635 (replay_cons branch636 (replay_cons branch637 (replay_cons branch638 rfl)))))
  have branch639 : replayAt 45 ⟨19908639383037841721101927777452895984680960,19908800311984159419669470328791223511705695,524288,0,[524287, 100447, 69247, 1783, 127, 61]⟩ = true := by decide +kernel
  have branch640 : replayAt 45 ⟨18975421911957942890425274912884791485399040,18975573517371051137568642151093944904714335,499712,0,[499711, 100447, 69247, 1783, 127]⟩ = true := by decide +kernel
  have branch641 : replayAt 45 ⟨8666285161122185495294125299609012094894080,8666333770629370583736055875594320293106655,228224,0,[228223, 100447, 69247, 127, 61]⟩ = true := by decide +kernel
  have branch642 : replayAt 45 ⟨5258993344715963080067234774800417664532480,5259007912856168835977783073479378504152605,138494,0,[138493, 100447, 1783, 127, 61]⟩ = true := by decide +kernel
  have branch613 : replayAt 46 ⟨37972716108394320909694533877282897920,37973095483931814864128750720104109985,100448,0,[100447, 69247, 1783, 127, 61]⟩ = true := by
    apply replay_of_children (ch := [⟨4977159845759460430275481944363223996170240,4977171598174426906056219485634765799843935,131072,0,[131071, 100447, 69247, 1783, 127, 61]⟩,
      ⟨19908639383037841721101927777452895984680960,19908800311984159419669470328791223511705695,524288,0,[524287, 100447, 69247, 1783, 127, 61]⟩,
      ⟨18975421911957942890425274912884791485399040,18975573517371051137568642151093944904714335,499712,0,[499711, 100447, 69247, 1783, 127]⟩,
      ⟨8666285161122185495294125299609012094894080,8666333770629370583736055875594320293106655,228224,0,[228223, 100447, 69247, 127, 61]⟩,
      ⟨5258993344715963080067234774800417664532480,5259007912856168835977783073479378504152605,138494,0,[138493, 100447, 1783, 127, 61]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch614 (replay_cons branch639 (replay_cons branch640 (replay_cons branch641 (replay_cons branch642 rfl)))))
  have branch643 : replayAt 46 ⟨215473086754609634929429448047837839360,215477006612620661958054473719445089665,569984,0,[569983, 69247, 1783, 127, 43]⟩ = true := by decide +kernel
  have branch644 : replayAt 46 ⟨264248490178963219481161961776160440320,264253382927680529161946555443246822785,699008,0,[699007, 69247, 1783, 73, 61]⟩ = true := by decide +kernel
  have branch646 : replayAt 45 ⟨14699983730498871503371772254282080174735360,14700050700756908137412024310088491186323895,524288,0,[524287, 74167, 69247, 1783, 61, 43]⟩ = true := by decide +kernel
  have branch647 : replayAt 45 ⟨14010921993131736901651220429862607666544640,14010984509869470962000393067191500111978935,499712,0,[499711, 74167, 69247, 1783, 43]⟩ = true := by decide +kernel
  have branch648 : replayAt 45 ⟨9413588214135385730796913726313939525959680,9413621017542351057300915868488137787833655,335744,0,[335743, 74167, 69247, 1783]⟩ = true := by decide +kernel
  have branch649 : replayAt 45 ⟨6398943113154171848269499494478747302625280,6398956432409813414875029180813801837574455,228224,0,[228223, 74167, 69247, 61, 43]⟩ = true := by decide +kernel
  have branch645 : replayAt 46 ⟨28037993870733016020530266293110046720,28038175084938036108871713985066368585,74168,0,[74167, 69247, 1783, 61, 43]⟩ = true := by
    apply replay_of_children (ch := [⟨14699983730498871503371772254282080174735360,14700050700756908137412024310088491186323895,524288,0,[524287, 74167, 69247, 1783, 61, 43]⟩,
      ⟨14010921993131736901651220429862607666544640,14010984509869470962000393067191500111978935,499712,0,[499711, 74167, 69247, 1783, 43]⟩,
      ⟨9413588214135385730796913726313939525959680,9413621017542351057300915868488137787833655,335744,0,[335743, 74167, 69247, 1783]⟩,
      ⟨6398943113154171848269499494478747302625280,6398956432409813414875029180813801837574455,228224,0,[228223, 74167, 69247, 61, 43]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch646 (replay_cons branch647 (replay_cons branch648 (replay_cons branch649 rfl))))
  have branch650 : replayAt 46 ⟨86276333636530199658471301565078568960,86277676492372799423935566772470260865,228224,0,[228223, 69247, 127, 73, 61, 43]⟩ = true := by decide +kernel
  have branch651 : replayAt 46 ⟨57966911662043727895535405739037163520,57967689848573403843030755016761116935,153338,0,[153337, 69247, 127, 73, 61]⟩ = true := by decide +kernel
  have branch652 : replayAt 46 ⟨98408943054167258985443828347667742720,98410527911143968958609057524917036835,260318,0,[260317, 69247, 127, 61, 43]⟩ = true := by decide +kernel
  have branch654 : replayAt 45 ⟨27449298171336839472386611835084435494010880,27449595125863611561403366494223649464958205,524288,0,[524287, 138493, 1783, 127, 73, 61, 43]⟩ = true := by decide +kernel
  have branch655 : replayAt 45 ⟨26162612319555425122118489405314852580229120,26162892900149023715942675813428511669722365,499712,0,[499711, 138493, 1783, 127, 73, 43]⟩ = true := by decide +kernel
  have branch656 : replayAt 45 ⟨17578005152201301253923360069195916577341440,17578176487959507934509630177498451692133245,335744,0,[335743, 138493, 1783, 127, 73]⟩ = true := by decide +kernel
  have branch657 : replayAt 45 ⟨7827338931670270630797744781098296058839040,7827386183716146918127833612097798087611645,149504,0,[149503, 138493, 1783, 127, 61, 43]⟩ = true := by decide +kernel
  have branch658 : replayAt 45 ⟨29841729676992906779916401977937253724323840,29842057076801673336556838228827108802974845,569984,0,[569983, 138493, 1783, 127, 43]⟩ = true := by decide +kernel
  have branch659 : replayAt 45 ⟨36596830398845332118824044734227564021678080,36597243761803259525225464303001582227963005,699008,0,[699007, 138493, 1783, 73, 61]⟩ = true := by decide +kernel
  have branch660 : replayAt 45 ⟨11948754550657613471500324438953991329546240,11948854250458186110619108449019723837976445,228224,0,[228223, 138493, 127, 73, 61, 43]⟩ = true := by decide +kernel
  have branch661 : replayAt 45 ⟨8028069463723084051164280482422212924538880,8028119270198476418432858354536297367678955,153338,0,[153337, 138493, 127, 73, 61]⟩ = true := by decide +kernel
  have branch662 : replayAt 45 ⟨13629048159343840365930057563181896360263680,13629169241998061692984644203798335182389655,260318,0,[260317, 138493, 127, 61, 43]⟩ = true := by decide +kernel
  have branch653 : replayAt 46 ⟨52355381338761977143071387930077429760,52356047595808424701362739290166739715,138494,0,[138493, 1783, 127, 73, 61, 43]⟩ = true := by
    apply replay_of_children (ch := [⟨27449298171336839472386611835084435494010880,27449595125863611561403366494223649464958205,524288,0,[524287, 138493, 1783, 127, 73, 61, 43]⟩,
      ⟨26162612319555425122118489405314852580229120,26162892900149023715942675813428511669722365,499712,0,[499711, 138493, 1783, 127, 73, 43]⟩,
      ⟨17578005152201301253923360069195916577341440,17578176487959507934509630177498451692133245,335744,0,[335743, 138493, 1783, 127, 73]⟩,
      ⟨7827338931670270630797744781098296058839040,7827386183716146918127833612097798087611645,149504,0,[149503, 138493, 1783, 127, 61, 43]⟩,
      ⟨29841729676992906779916401977937253724323840,29842057076801673336556838228827108802974845,569984,0,[569983, 138493, 1783, 127, 43]⟩,
      ⟨36596830398845332118824044734227564021678080,36597243761803259525225464303001582227963005,699008,0,[699007, 138493, 1783, 73, 61]⟩,
      ⟨11948754550657613471500324438953991329546240,11948854250458186110619108449019723837976445,228224,0,[228223, 138493, 127, 73, 61, 43]⟩,
      ⟨8028069463723084051164280482422212924538880,8028119270198476418432858354536297367678955,153338,0,[153337, 138493, 127, 73, 61]⟩,
      ⟨13629048159343840365930057563181896360263680,13629169241998061692984644203798335182389655,260318,0,[260317, 138493, 127, 61, 43]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch654 (replay_cons branch655 (replay_cons branch656 (replay_cons branch657 (replay_cons branch658 (replay_cons branch659 (replay_cons branch660 (replay_cons branch661 (replay_cons branch662 rfl)))))))))
  have branch513 : replayAt 47 ⟨378033570687264265188899070935040,378041111072822631478578262368255,69248,0,[69247, 1783, 127, 73, 61, 43]⟩ = true := by
    apply replay_of_children (ch := [⟨49549616177121101766839379025597562880,49550226469425935130528731426869551105,131072,0,[131071, 69247, 1783, 127, 73, 61, 43]⟩,
      ⟨198198464708484407067357516102390251520,198202040001036958990009361442265309185,524288,0,[524287, 69247, 1783, 127, 73, 61, 43]⟩,
      ⟨188907911675274200486075132535090708480,188911301655311269998791822066303074305,499712,0,[499711, 69247, 1783, 127, 73, 43]⟩,
      ⟨126922503156824853451581729672014069760,126924656754922688760512301542305038465,335744,0,[335743, 69247, 1783, 127, 73]⟩,
      ⟨56517530952028756702801166701072220160,56518280228720201873941885958841227265,149504,0,[149503, 69247, 1783, 127, 61, 43]⟩,
      ⟨37972716108394320909694533877282897920,37973095483931814864128750720104109985,100448,0,[100447, 69247, 1783, 127, 61]⟩,
      ⟨215473086754609634929429448047837839360,215477006612620661958054473719445089665,569984,0,[569983, 69247, 1783, 127, 43]⟩,
      ⟨264248490178963219481161961776160440320,264253382927680529161946555443246822785,699008,0,[699007, 69247, 1783, 73, 61]⟩,
      ⟨28037993870733016020530266293110046720,28038175084938036108871713985066368585,74168,0,[74167, 69247, 1783, 61, 43]⟩,
      ⟨86276333636530199658471301565078568960,86277676492372799423935566772470260865,228224,0,[228223, 69247, 127, 73, 61, 43]⟩,
      ⟨57966911662043727895535405739037163520,57967689848573403843030755016761116935,153338,0,[153337, 69247, 127, 73, 61]⟩,
      ⟨98408943054167258985443828347667742720,98410527911143968958609057524917036835,260318,0,[260317, 69247, 127, 61, 43]⟩,
      ⟨52355381338761977143071387930077429760,52356047595808424701362739290166739715,138494,0,[138493, 1783, 127, 73, 61, 43]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch514 (replay_cons branch609 (replay_cons branch610 (replay_cons branch611 (replay_cons branch612 (replay_cons branch613 (replay_cons branch643 (replay_cons branch644 (replay_cons branch645 (replay_cons branch650 (replay_cons branch651 (replay_cons branch652 (replay_cons branch653 rfl)))))))))))))
  have branch663 : replayAt 47 ⟨1015965221222022712695166253137920,1015994698600452152238477484389495,186104,0,[186103, 1783, 127, 73, 61]⟩ = true := by decide +kernel
  have branch664 : replayAt 47 ⟨1441252988245195011032677707939840,1441297090285538499411743632403655,264008,0,[264007, 1783, 127, 73, 43]⟩ = true := by decide +kernel
  have branch665 : replayAt 47 ⟨750160366832540026234221593886720,750180703797273185255186141880645,137414,0,[137413, 1783, 73, 61, 43]⟩ = true := by decide +kernel
  have branch666 : replayAt 47 ⟨1245903616516436570853617455595520,1245941000944052441606648183639295,228224,0,[228223, 541, 127, 73, 61, 43]⟩ = true := by decide +kernel
  have branch667 : replayAt 47 ⟨837091492346980821042274227978240,837114818671904975566172614218105,153338,0,[153337, 541, 127, 73, 61]⟩ = true := by decide +kernel
  have branch668 : replayAt 47 ⟨1421108812589060463629907410288640,1421152221917829927052566284819805,260318,0,[260317, 541, 127, 61, 43]⟩ = true := by decide +kernel
  have branch481 : replayAt 48 ⟨5459126194074403090181652480,5459313920788230991646977665,1784,0,[1783, 541, 127, 73, 61, 43]⟩ = true := by
    apply replay_of_children (ch := [⟨715538588509720161836289553858560,715557734911634224306161009529215,131072,0,[131071, 1783, 541, 127, 73, 61, 43]⟩,
      ⟨170499429293331757312553370255360,170499833060137242100126759455615,31232,0,[31231, 1783, 541, 127, 73, 43]⟩,
      ⟨1832868864903316391109948730245120,1832926433707203037828531222180095,335744,0,[335743, 1783, 541, 127, 73]⟩,
      ⟨816161202518899559594517772369920,816183809099602897944198101850495,149504,0,[149503, 1783, 541, 127, 61, 43]⟩,
      ⟨548358307942385641602566628311040,548371705401415438417963965516255,100448,0,[100447, 1783, 541, 127, 61]⟩,
      ⟨404892471562110328392592801136640,404900935563100727957481392480055,74168,0,[74167, 1783, 541, 61, 43]⟩,
      ⟨378033570687264265188899070935040,378041111072822631478578262368255,69248,0,[69247, 1783, 127, 73, 61, 43]⟩,
      ⟨1015965221222022712695166253137920,1015994698600452152238477484389495,186104,0,[186103, 1783, 127, 73, 61]⟩,
      ⟨1441252988245195011032677707939840,1441297090285538499411743632403655,264008,0,[264007, 1783, 127, 73, 43]⟩,
      ⟨750160366832540026234221593886720,750180703797273185255186141880645,137414,0,[137413, 1783, 73, 61, 43]⟩,
      ⟨1245903616516436570853617455595520,1245941000944052441606648183639295,228224,0,[228223, 541, 127, 73, 61, 43]⟩,
      ⟨837091492346980821042274227978240,837114818671904975566172614218105,153338,0,[153337, 541, 127, 73, 61]⟩,
      ⟨1421108812589060463629907410288640,1421152221917829927052566284819805,260318,0,[260317, 541, 127, 61, 43]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch482 (replay_cons branch494 (replay_cons branch501 (replay_cons branch502 (replay_cons branch503 (replay_cons branch504 (replay_cons branch513 (replay_cons branch663 (replay_cons branch664 (replay_cons branch665 (replay_cons branch666 (replay_cons branch667 (replay_cons branch668 rfl)))))))))))))
  have branch671 : replayAt 46 ⟨3388482720632721084952020314530775040,3389194055940040727555991231943341585,31232,0,[31231, 8191, 4327, 223, 127, 73, 43]⟩ = true := by decide +kernel
  have branch672 : replayAt 46 ⟨2276636827925109478952138648825364480,2277079148147349575303620249747594905,20984,0,[20983, 8191, 4327, 223, 127, 73]⟩ = true := by decide +kernel
  have branch673 : replayAt 46 ⟨1013767371336838685252038864593223680,1013904135783285854361231663412847505,9344,0,[9343, 8191, 4327, 223, 127, 61, 43]⟩ = true := by decide +kernel
  have branch674 : replayAt 46 ⟨2724499810467753966614854448594288640,2725050492738316503142982799952907385,25112,0,[25111, 8191, 4327, 223, 127, 61]⟩ = true := by decide +kernel
  have branch675 : replayAt 46 ⟨1681005099688888975737916327911751680,1681303304686979315168421509285587755,15494,0,[15493, 8191, 4327, 223, 73, 43]⟩ = true := by decide +kernel
  have branch676 : replayAt 46 ⟨2011694627496539266047014621927178240,2012072844007053732817253159727882435,18542,0,[18541, 8191, 4327, 223, 61, 43]⟩ = true := by decide +kernel
  have branch677 : replayAt 46 ⟨8046778509986157064188058487708712960,8048616936598411854908430780299760345,74168,0,[74167, 8191, 4327, 223, 61, 43]⟩ = true := by decide +kernel
  have branch678 : replayAt 46 ⟨1777347718026550871339779610420183040,1777669233465268712436191360201846835,16382,0,[16381, 4327, 223, 127, 73, 61, 43]⟩ = true := by decide +kernel
  have branch670 : replayAt 47 ⟨108493939569439071623719912734720,108520190065641213139380462743535,8192,0,[8191, 4327, 223, 127, 73, 61, 43]⟩ = true := by
    apply replay_of_children (ch := [⟨3388482720632721084952020314530775040,3389194055940040727555991231943341585,31232,0,[31231, 8191, 4327, 223, 127, 73, 43]⟩,
      ⟨2276636827925109478952138648825364480,2277079148147349575303620249747594905,20984,0,[20983, 8191, 4327, 223, 127, 73]⟩,
      ⟨1013767371336838685252038864593223680,1013904135783285854361231663412847505,9344,0,[9343, 8191, 4327, 223, 127, 61, 43]⟩,
      ⟨2724499810467753966614854448594288640,2725050492738316503142982799952907385,25112,0,[25111, 8191, 4327, 223, 127, 61]⟩,
      ⟨1681005099688888975737916327911751680,1681303304686979315168421509285587755,15494,0,[15493, 8191, 4327, 223, 73, 43]⟩,
      ⟨2011694627496539266047014621927178240,2012072844007053732817253159727882435,18542,0,[18541, 8191, 4327, 223, 61, 43]⟩,
      ⟨8046778509986157064188058487708712960,8048616936598411854908430780299760345,74168,0,[74167, 8191, 4327, 223, 61, 43]⟩,
      ⟨1777347718026550871339779610420183040,1777669233465268712436191360201846835,16382,0,[16381, 4327, 223, 127, 73, 61, 43]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch671 (replay_cons branch672 (replay_cons branch673 (replay_cons branch674 (replay_cons branch675 (replay_cons branch676 (replay_cons branch677 (replay_cons branch678 rfl))))))))
  have branch681 : replayAt 45 ⟨78269729130439331049236647076416569999360,78273845626011407938996726687315091545455,131072,0,[131071, 8191, 5503, 4327, 223, 127, 73, 61]⟩ = true := by decide +kernel
  have branch683 : replayAt 44 ⟨2444520180201881187329758961490642314220011520,2444570472745962281342806771171537624056105105,131072,0,[131071, 31231, 8191, 5503, 4327, 223, 127, 73]⟩ = true := by decide +kernel
  have branch684 : replayAt 44 ⟨9778080720807524749319035845962569256880046080,9778337843188518639503598306545398648850647185,524288,0,[524287, 31231, 8191, 5503, 4327, 223, 127, 73]⟩ = true := by decide +kernel
  have branch685 : replayAt 44 ⟨2788280830542770729298006315450263889657200640,2788340818235457110631593874392187359593349265,149504,0,[149503, 31231, 8191, 5503, 4327, 223, 127]⟩ = true := by decide +kernel
  have branch687 : replayAt 43 ⟨181305172725213123901873562655837959161069814415360,181306458252149784520351949797479430963369147322535,131072,0,[131071, 74167, 31231, 8191, 5503, 4327, 223]⟩ = true := by decide +kernel
  have branch688 : replayAt 43 ⟨725220690900852495607494250623351836644279257661440,725229982815762861936063375601552581589305949769895,524288,0,[524287, 74167, 31231, 8191, 5503, 4327, 223]⟩ = true := by decide +kernel
  have branch689 : replayAt 43 ⟨362566081492241381318419519461418145382891320770560,362570035163607755875929610008065331989834903020935,262112,0,[262111, 74167, 31231, 5503, 4327, 223]⟩ = true := by decide +kernel
  have branch690 : replayAt 43 ⟨1450264325968965525273678077845672581531565283082240,1450284290461594747358374016443896185695168972563495,1048448,0,[1048447, 74167, 31231, 5503, 4327, 223]⟩ = true := by decide +kernel
  have branch686 : replayAt 44 ⟨1383248693277077666487682820555404351509626880,1383269054574618218525470544952578609786826585,74168,0,[74167, 31231, 8191, 5503, 4327, 223]⟩ = true := by
    apply replay_of_children (ch := [⟨181305172725213123901873562655837959161069814415360,181306458252149784520351949797479430963369147322535,131072,0,[131071, 74167, 31231, 8191, 5503, 4327, 223]⟩,
      ⟨725220690900852495607494250623351836644279257661440,725229982815762861936063375601552581589305949769895,524288,0,[524287, 74167, 31231, 8191, 5503, 4327, 223]⟩,
      ⟨362566081492241381318419519461418145382891320770560,362570035163607755875929610008065331989834903020935,262112,0,[262111, 74167, 31231, 5503, 4327, 223]⟩,
      ⟨1450264325968965525273678077845672581531565283082240,1450284290461594747358374016443896185695168972563495,1048448,0,[1048447, 74167, 31231, 5503, 4327, 223]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch687 (replay_cons branch688 (replay_cons branch689 (replay_cons branch690 rfl))))
  have branch691 : replayAt 44 ⟨4888443553719142774760267493547326952093777920,4888562772710339583317777583130844337641200305,262112,0,[262111, 31231, 5503, 4327, 223, 127, 73]⟩ = true := by decide +kernel
  have branch682 : replayAt 45 ⟨18650208894362496851575919811177385820160,18650734889838044123740619749384208742255,31232,0,[31231, 8191, 5503, 4327, 223, 127, 73]⟩ = true := by
    apply replay_of_children (ch := [⟨2444520180201881187329758961490642314220011520,2444570472745962281342806771171537624056105105,131072,0,[131071, 31231, 8191, 5503, 4327, 223, 127, 73]⟩,
      ⟨9778080720807524749319035845962569256880046080,9778337843188518639503598306545398648850647185,524288,0,[524287, 31231, 8191, 5503, 4327, 223, 127, 73]⟩,
      ⟨2788280830542770729298006315450263889657200640,2788340818235457110631593874392187359593349265,149504,0,[149503, 31231, 8191, 5503, 4327, 223, 127]⟩,
      ⟨1383248693277077666487682820555404351509626880,1383269054574618218525470544952578609786826585,74168,0,[74167, 31231, 8191, 5503, 4327, 223]⟩,
      ⟨4888443553719142774760267493547326952093777920,4888562772710339583317777583130844337641200305,262112,0,[262111, 31231, 5503, 4327, 223, 127, 73]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch683 (replay_cons branch684 (replay_cons branch685 (replay_cons branch686 (replay_cons branch691 rfl)))))
  have branch692 : replayAt 45 ⟨89276409789407361978035550571537650155520,89281189146535721258736315660471562216815,149504,0,[149503, 8191, 5503, 4327, 223, 127, 61]⟩ = true := by decide +kernel
  have branch694 : replayAt 44 ⟨5805109270146424305259783640363664163712532480,5805134704318091770837828318070450396988244035,524288,0,[524287, 18541, 8191, 5503, 4327, 223, 61]⟩ = true := by decide +kernel
  have branch697 : replayAt 42 ⟨5598245394277931927312631678445882220533076684655474769920,5598255818225682566636337465854776920824432987505617202285,1929842,0,[1929841, 524287, 499711, 18541, 8191, 5503]⟩ = true := by decide +kernel
  have branch698 : replayAt 42 ⟨7119746800256866049457224896345664400183388258761053306880,7119760845653381327037060870265278654316845991589759989245,2454338,0,[2454337, 524287, 499711, 18541, 8191, 4327]⟩ = true := by decide +kernel
  have branch700 : replayAt 41 ⟨5869469187139909173327074058003228322353463183873663211573084160,5869474517851262209942168107063043298307614292451301838884101395,1929842,0,[1929841, 1048447, 524287, 499711, 18541, 5503]⟩ = true := by decide +kernel
  have branch701 : replayAt 41 ⟨7464684293235710695821328528123819149043473053121508817491722240,7464691899342750692188025358247020609282534229344309091443952515,2454338,0,[2454337, 1048447, 524287, 499711, 18541, 4327]⟩ = true := by decide +kernel
  have branch702 : replayAt 41 ⟨29858737172942842783285314112495276596173892212486035269966888960,29858776721658212727389434677801681686565657731186704272150229845,9817352,0,[9817351, 1048447, 524287, 499711, 18541, 4327]⟩ = true := by decide +kernel
  have branch703 : replayAt 41 ⟨7218055161739362686572336934323144386726328784533554285552599040,7218062416057568725070418046659308367154936959426799790877163965,2373248,0,[2373247, 1048447, 524287, 499711, 5503, 4327, 223]⟩ = true := by decide +kernel
  have branch704 : replayAt 41 ⟨28872220646957450746289347737292577546905315138134217142210396160,28872258788517484858919005431450832718055268651516667069883075645,9492992,0,[9492991, 1048447, 524287, 499711, 5503, 4327, 223]⟩ = true := by decide +kernel
  have branch706 : replayAt 40 ⟨113045426551363375003202828229162284952837010795995586530832717373767680,113045476799963719751508206476160456867475241411603737491497450843596105,35446784,0,[35446783, 1048573, 1048447, 499711, 18541, 5503, 223]⟩ = true := by decide +kernel
  have branch708 : replayAt 39 ⟨277451686111220083078610823030305704126576083403022215854910909893698220195840,277451696392792556043757396958080227226748581580431282263669379011119133557385,35446784,0,[35446783, 2454337, 1048573, 1048447, 499711, 18541]⟩ = true := by decide +kernel
  have branch709 : replayAt 39 ⟨1188867971386210205768551714768869438458712078200932494607326826979213935902720,1188868041154528496482586131002767781794671643644545196804708698837098151428745,151887872,0,[151887871, 2454337, 1048573, 1048447, 499711, 4327]⟩ = true := by decide +kernel
  have branch710 : replayAt 39 ⟨500655981043173311963021770955978065471153011661542474964876739419234715566080,500656005892948452100004299062384992191424257340058113890054855905368513062665,63963008,0,[63963007, 2454337, 1048573, 1048447, 18541, 4327]⟩ = true := by decide +kernel
  have branch711 : replayAt 39 ⟨614744571635184565160356167996493141673023642256401786921776127599745790115840,614744603931347375674006882495811342393251840210810936612162467378183239297385,78538784,0,[78538783, 1048573, 1048447, 499711, 18541, 4327]⟩ = true := by decide +kernel
  have branch707 : replayAt 40 ⟨7827273868095342107160153740048905540389110713203832986792565156085760,7827274378969526121559674313973153141337214764466250216942659620511095,2454338,0,[2454337, 1048573, 1048447, 499711, 18541, 4327]⟩ = true := by
    apply replay_of_children (ch := [⟨277451686111220083078610823030305704126576083403022215854910909893698220195840,277451696392792556043757396958080227226748581580431282263669379011119133557385,35446784,0,[35446783, 2454337, 1048573, 1048447, 499711, 18541]⟩,
      ⟨1188867971386210205768551714768869438458712078200932494607326826979213935902720,1188868041154528496482586131002767781794671643644545196804708698837098151428745,151887872,0,[151887871, 2454337, 1048573, 1048447, 499711, 4327]⟩,
      ⟨500655981043173311963021770955978065471153011661542474964876739419234715566080,500656005892948452100004299062384992191424257340058113890054855905368513062665,63963008,0,[63963007, 2454337, 1048573, 1048447, 18541, 4327]⟩,
      ⟨614744571635184565160356167996493141673023642256401786921776127599745790115840,614744603931347375674006882495811342393251840210810936612162467378183239297385,78538784,0,[78538783, 1048573, 1048447, 499711, 18541, 4327]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch708 (replay_cons branch709 (replay_cons branch710 (replay_cons branch711 rfl))))
  have branch712 : replayAt 40 ⟨31309095472381368428640614960195622161556442852815331947170260624343040,31309107083359317094196921688406542771127211424163636058761382959261185,9817352,0,[9817351, 1048573, 1048447, 499711, 18541, 4327]⟩ = true := by decide +kernel
  have branch713 : replayAt 40 ⟨7568664973165690489709901628570956802167173478913487151419030985768960,7568665361792733010753263462439690952472753712357037737119440450271945,2373248,0,[2373247, 1048573, 1048447, 499711, 5503, 4327, 223]⟩ = true := by decide +kernel
  have branch714 : replayAt 40 ⟨30274659892662761958839606514283827208668693915653948605676123943075840,30274671014652144650971278282272694015669367215726786139468506278304585,9492992,0,[9492991, 1048573, 1048447, 499711, 5503, 4327, 223]⟩ = true := by decide +kernel
  have branch705 : replayAt 41 ⟨3189158896653738037368998785028347986458715430883534780781035520,3189160404202652741477504643401926117455432878396996914825738935,1048574,0,[1048573, 1048447, 499711, 18541, 5503, 4327, 223]⟩ = true := by
    apply replay_of_children (ch := [⟨113045426551363375003202828229162284952837010795995586530832717373767680,113045476799963719751508206476160456867475241411603737491497450843596105,35446784,0,[35446783, 1048573, 1048447, 499711, 18541, 5503, 223]⟩,
      ⟨7827273868095342107160153740048905540389110713203832986792565156085760,7827274378969526121559674313973153141337214764466250216942659620511095,2454338,0,[2454337, 1048573, 1048447, 499711, 18541, 4327]⟩,
      ⟨31309095472381368428640614960195622161556442852815331947170260624343040,31309107083359317094196921688406542771127211424163636058761382959261185,9817352,0,[9817351, 1048573, 1048447, 499711, 18541, 4327]⟩,
      ⟨7568664973165690489709901628570956802167173478913487151419030985768960,7568665361792733010753263462439690952472753712357037737119440450271945,2373248,0,[2373247, 1048573, 1048447, 499711, 5503, 4327, 223]⟩,
      ⟨30274659892662761958839606514283827208668693915653948605676123943075840,30274671014652144650971278282272694015669367215726786139468506278304585,9492992,0,[9492991, 1048573, 1048447, 499711, 5503, 4327, 223]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch706 (replay_cons branch707 (replay_cons branch712 (replay_cons branch713 (replay_cons branch714 rfl)))))
  have branch715 : replayAt 41 ⟨6377545271425615519868725848946505180099222024127146754173829120,6377551326850598971206572307523648865848610458862200392075409335,2096894,0,[2096893, 524287, 499711, 18541, 5503, 4327, 223]⟩ = true := by decide +kernel
  have branch699 : replayAt 42 ⟨3041424731734467989258744528310207945704085196546485780480,3041429069986212444414937866416478506937936489302124806595,1048448,0,[1048447, 524287, 499711, 18541, 5503, 4327, 223]⟩ = true := by
    apply replay_of_children (ch := [⟨5869469187139909173327074058003228322353463183873663211573084160,5869474517851262209942168107063043298307614292451301838884101395,1929842,0,[1929841, 1048447, 524287, 499711, 18541, 5503]⟩,
      ⟨7464684293235710695821328528123819149043473053121508817491722240,7464691899342750692188025358247020609282534229344309091443952515,2454338,0,[2454337, 1048447, 524287, 499711, 18541, 4327]⟩,
      ⟨29858737172942842783285314112495276596173892212486035269966888960,29858776721658212727389434677801681686565657731186704272150229845,9817352,0,[9817351, 1048447, 524287, 499711, 18541, 4327]⟩,
      ⟨7218055161739362686572336934323144386726328784533554285552599040,7218062416057568725070418046659308367154936959426799790877163965,2373248,0,[2373247, 1048447, 524287, 499711, 5503, 4327, 223]⟩,
      ⟨28872220646957450746289347737292577546905315138134217142210396160,28872258788517484858919005431450832718055268651516667069883075645,9492992,0,[9492991, 1048447, 524287, 499711, 5503, 4327, 223]⟩,
      ⟨3189158896653738037368998785028347986458715430883534780781035520,3189160404202652741477504643401926117455432878396996914825738935,1048574,0,[1048573, 1048447, 499711, 18541, 5503, 4327, 223]⟩,
      ⟨6377545271425615519868725848946505180099222024127146754173829120,6377551326850598971206572307523648865848610458862200392075409335,2096894,0,[2096893, 524287, 499711, 18541, 5503, 4327, 223]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch700 (replay_cons branch701 (replay_cons branch702 (replay_cons branch703 (replay_cons branch704 (replay_cons branch705 (replay_cons branch715 rfl)))))))
  have branch716 : replayAt 42 ⟨6884514216956265533981978061213473998449449838745988628480,6884527702456651337712271623324124507156715560659527654595,2373248,0,[2373247, 524287, 499711, 8191, 5503, 4327, 223]⟩ = true := by decide +kernel
  have branch717 : replayAt 42 ⟨3041790242962682018916530705412522115029753913292347146240,3041794582084409361157506906311836571095565992746411516105,1048574,0,[1048573, 499711, 18541, 8191, 5503, 4327, 223]⟩ = true := by decide +kernel
  have branch696 : replayAt 43 ⟨2900882763603409982429977002493407346577117030645760,2900889668229497956897142026651302838329392414973885,524288,0,[524287, 499711, 18541, 8191, 5503, 4327, 223]⟩ = true := by
    apply replay_of_children (ch := [⟨5598245394277931927312631678445882220533076684655474769920,5598255818225682566636337465854776920824432987505617202285,1929842,0,[1929841, 524287, 499711, 18541, 8191, 5503]⟩,
      ⟨7119746800256866049457224896345664400183388258761053306880,7119760845653381327037060870265278654316845991589759989245,2454338,0,[2454337, 524287, 499711, 18541, 8191, 4327]⟩,
      ⟨3041424731734467989258744528310207945704085196546485780480,3041429069986212444414937866416478506937936489302124806595,1048448,0,[1048447, 524287, 499711, 18541, 5503, 4327, 223]⟩,
      ⟨6884514216956265533981978061213473998449449838745988628480,6884527702456651337712271623324124507156715560659527654595,2373248,0,[2373247, 524287, 499711, 8191, 5503, 4327, 223]⟩,
      ⟨3041790242962682018916530705412522115029753913292347146240,3041794582084409361157506906311836571095565992746411516105,1048574,0,[1048573, 499711, 18541, 8191, 5503, 4327, 223]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch697 (replay_cons branch698 (replay_cons branch699 (replay_cons branch716 (replay_cons branch717 rfl)))))
  have branch718 : replayAt 43 ⟨10677805698924888472199691159145130578104165429411840,10677845947402248323220559475735192596468027983729555,1929842,0,[1929841, 499711, 18541, 8191, 5503]⟩ = true := by decide +kernel
  have branch719 : replayAt 43 ⟨13579839325441104983248185913745240021101738469621760,13579892016497417115124084461879235331634860279941635,2454338,0,[2454337, 499711, 18541, 8191, 4327]⟩ = true := by decide +kernel
  have branch720 : replayAt 43 ⟨5801057303875862101094712311382690326126261132328960,5801076643109999760465046561170653681929814184410685,1048448,0,[1048447, 499711, 18541, 5503, 4327, 223]⟩ = true := by decide +kernel
  have branch721 : replayAt 43 ⟨13131168779289752071346241114069889065646075894824960,13131219546654125198054255824241540429491319755514685,2373248,0,[2373247, 499711, 8191, 5503, 4327, 223]⟩ = true := by decide +kernel
  have branch695 : replayAt 44 ⟨5532994773108310665950731282221617406038507520,5533018496032703379822772692535391566697996355,499712,0,[499711, 18541, 8191, 5503, 4327, 223]⟩ = true := by
    apply replay_of_children (ch := [⟨2900882763603409982429977002493407346577117030645760,2900889668229497956897142026651302838329392414973885,524288,0,[524287, 499711, 18541, 8191, 5503, 4327, 223]⟩,
      ⟨10677805698924888472199691159145130578104165429411840,10677845947402248323220559475735192596468027983729555,1929842,0,[1929841, 499711, 18541, 8191, 5503]⟩,
      ⟨13579839325441104983248185913745240021101738469621760,13579892016497417115124084461879235331634860279941635,2454338,0,[2454337, 499711, 18541, 8191, 4327]⟩,
      ⟨5801057303875862101094712311382690326126261132328960,5801076643109999760465046561170653681929814184410685,1048448,0,[1048447, 499711, 18541, 5503, 4327, 223]⟩,
      ⟨13131168779289752071346241114069889065646075894824960,13131219546654125198054255824241540429491319755514685,2373248,0,[2373247, 499711, 8191, 5503, 4327, 223]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch696 (replay_cons branch718 (replay_cons branch719 (replay_cons branch720 (replay_cons branch721 rfl)))))
  have branch722 : replayAt 44 ⟨21367919319377738521787932167218579057745592320,21368042623440845455114174944588357263434321005,1929842,0,[1929841, 18541, 8191, 5503, 61]⟩ = true := by decide +kernel
  have branch723 : replayAt 44 ⟨27175331641907948945088742943425893356776980480,27175491467062796526640567171583646010663884285,2454338,0,[2454337, 18541, 8191, 4327, 61]⟩ = true := by decide +kernel
  have branch726 : replayAt 42 ⟨12165698926937871957034978113240831782816340786185943121920,12165704293113768276474550891071868378575046079284003408035,7995392,0,[7995391, 524287, 262111, 18541, 5503, 4327, 223]⟩ = true := by decide +kernel
  have branch727 : replayAt 42 ⟨12851801576381877919455651927732685333067945942828753879040,12851807331003536954589441418801531419984782160696670849155,8446304,0,[8446303, 524287, 262111, 18541, 5503, 223]⟩ = true := by decide +kernel
  have branch728 : replayAt 42 ⟨2936425974931515139383822110537283636551385189806159953920,2936426115836857470064931629507178015881605477542189046285,1929842,0,[1929841, 524287, 262111, 18541, 5503, 61]⟩ = true := by decide +kernel
  have branch729 : replayAt 42 ⟨3734493214709528036059434498332949353349265703606031482880,3734493807450813436188138867797792030516924421718920697245,2454338,0,[2454337, 524287, 262111, 18541, 4327, 61]⟩ = true := by decide +kernel
  have branch730 : replayAt 42 ⟨14937972858838112144237737993331797413397062814424125931520,14937979794572241195310611909413222955359169701832579562635,9817352,0,[9817351, 524287, 262111, 18541, 4327, 61]⟩ = true := by decide +kernel
  have branch731 : replayAt 42 ⟨3611107578835090355330839030443107423238950027482607124480,3611108101720024851922613725655648162028360136799128802595,2373248,0,[2373247, 524287, 262111, 5503, 4327, 223, 61]⟩ = true := by decide +kernel
  have branch732 : replayAt 42 ⟨14444430315340361421323356121772429692955800109930428497920,14444436971649086858248511340844647481404912562153411984035,9492992,0,[9492991, 524287, 262111, 5503, 4327, 223, 61]⟩ = true := by decide +kernel
  have branch733 : replayAt 42 ⟨25527975286995213541952154721346279348574502360427884707840,25527988218394238654996126536191388506111436864761239837955,16777184,0,[16777183, 262111, 18541, 5503, 4327, 223, 61]⟩ = true := by decide +kernel
  have branch725 : replayAt 43 ⟨1521588801016619567500252409543000741279019313397760,1521589662483519352146074018277763824004985632257885,524288,0,[524287, 262111, 18541, 5503, 4327, 223, 61]⟩ = true := by
    apply replay_of_children (ch := [⟨12165698926937871957034978113240831782816340786185943121920,12165704293113768276474550891071868378575046079284003408035,7995392,0,[7995391, 524287, 262111, 18541, 5503, 4327, 223]⟩,
      ⟨12851801576381877919455651927732685333067945942828753879040,12851807331003536954589441418801531419984782160696670849155,8446304,0,[8446303, 524287, 262111, 18541, 5503, 223]⟩,
      ⟨2936425974931515139383822110537283636551385189806159953920,2936426115836857470064931629507178015881605477542189046285,1929842,0,[1929841, 524287, 262111, 18541, 5503, 61]⟩,
      ⟨3734493214709528036059434498332949353349265703606031482880,3734493807450813436188138867797792030516924421718920697245,2454338,0,[2454337, 524287, 262111, 18541, 4327, 61]⟩,
      ⟨14937972858838112144237737993331797413397062814424125931520,14937979794572241195310611909413222955359169701832579562635,9817352,0,[9817351, 524287, 262111, 18541, 4327, 61]⟩,
      ⟨3611107578835090355330839030443107423238950027482607124480,3611108101720024851922613725655648162028360136799128802595,2373248,0,[2373247, 524287, 262111, 5503, 4327, 223, 61]⟩,
      ⟨14444430315340361421323356121772429692955800109930428497920,14444436971649086858248511340844647481404912562153411984035,9492992,0,[9492991, 524287, 262111, 5503, 4327, 223, 61]⟩,
      ⟨25527975286995213541952154721346279348574502360427884707840,25527988218394238654996126536191388506111436864761239837955,16777184,0,[16777183, 262111, 18541, 5503, 4327, 223, 61]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch726 (replay_cons branch727 (replay_cons branch728 (replay_cons branch729 (replay_cons branch730 (replay_cons branch731 (replay_cons branch732 (replay_cons branch733 rfl))))))))
  have branch734 : replayAt 43 ⟨1450264325968965525273678077845672581531565283082240,1450265011013627915588726773213144018938778522605405,499712,0,[499711, 262111, 18541, 5503, 4327, 223]⟩ = true := by decide +kernel
  have branch735 : replayAt 43 ⟨5600788068640737799422878476213996193983812694179840,5600799020072703443085431508900998910676033312941555,1929842,0,[1929841, 262111, 18541, 5503, 61]⟩ = true := by decide +kernel
  have branch736 : replayAt 43 ⟨7122980527323776313895100590387247759531527907573760,7122995243923296660394285701910961039501121373825635,2454338,0,[2454337, 262111, 18541, 4327, 61]⟩ = true := by decide +kernel
  have branch737 : replayAt 43 ⟨6887641103429966650640180645834174009778881125416960,6887655237913632899390245658686269470782911147518685,2373248,0,[2373247, 262111, 5503, 4327, 223, 61]⟩ = true := by decide +kernel
  have branch739 : replayAt 42 ⟨12164167447809648729440289109190626752570243453247008276480,12164172810388952462414222635061685514393813370784207028905,7995392,0,[7995391, 524221, 18541, 5503, 4327, 223]⟩ = true := by decide +kernel
  have branch740 : replayAt 42 ⟨12850183727214929211984406976432578603118028179247999221760,12850189478026357979259130152007502765691009864945286625865,8446304,0,[8446303, 524221, 18541, 5503, 223]⟩ = true := by decide +kernel
  have branch741 : replayAt 42 ⟨2936056322918984850689060200557853512802582258168344084480,2936056463101532671637687991027590549953500859343534903655,1929842,0,[1929841, 524221, 18541, 5503, 61]⟩ = true := by decide +kernel
  have branch742 : replayAt 42 ⟨3734023097994724666822717421693983794997136622764131614720,3734023689764714498608552844941465907088317347708248205335,2454338,0,[2454337, 524221, 18541, 4327, 61]⟩ = true := by decide +kernel
  have branch743 : replayAt 42 ⟨14936092391978898667290869686775935179988546491056526458880,14936099323253208360395974505880384504825294734113904580705,9817352,0,[9817351, 524221, 18541, 4327, 61]⟩ = true := by decide +kernel
  have branch744 : replayAt 42 ⟨3610652994522263977531896778520482367754304621328329605120,3610653516474322552151253969442174868243288464663392569385,2373248,0,[2373247, 524221, 5503, 4327, 223, 61]⟩ = true := by decide +kernel
  have branch745 : replayAt 42 ⟨14442611978089055910127587114081929471017218485313318420480,14442618630091640574566779003883220349445179201934482036905,9492992,0,[9492991, 524221, 5503, 4327, 223, 61]⟩ = true := by decide +kernel
  have branch738 : replayAt 43 ⟨1521397255795544324711069714804555768193760037437440,1521398116788653921042038173625490675114426970586455,524222,0,[524221, 18541, 5503, 4327, 223, 61]⟩ = true := by
    apply replay_of_children (ch := [⟨12164167447809648729440289109190626752570243453247008276480,12164172810388952462414222635061685514393813370784207028905,7995392,0,[7995391, 524221, 18541, 5503, 4327, 223]⟩,
      ⟨12850183727214929211984406976432578603118028179247999221760,12850189478026357979259130152007502765691009864945286625865,8446304,0,[8446303, 524221, 18541, 5503, 223]⟩,
      ⟨2936056322918984850689060200557853512802582258168344084480,2936056463101532671637687991027590549953500859343534903655,1929842,0,[1929841, 524221, 18541, 5503, 61]⟩,
      ⟨3734023097994724666822717421693983794997136622764131614720,3734023689764714498608552844941465907088317347708248205335,2454338,0,[2454337, 524221, 18541, 4327, 61]⟩,
      ⟨14936092391978898667290869686775935179988546491056526458880,14936099323253208360395974505880384504825294734113904580705,9817352,0,[9817351, 524221, 18541, 4327, 61]⟩,
      ⟨3610652994522263977531896778520482367754304621328329605120,3610653516474322552151253969442174868243288464663392569385,2373248,0,[2373247, 524221, 5503, 4327, 223, 61]⟩,
      ⟨14442611978089055910127587114081929471017218485313318420480,14442618630091640574566779003883220349445179201934482036905,9492992,0,[9492991, 524221, 5503, 4327, 223, 61]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch739 (replay_cons branch740 (replay_cons branch741 (replay_cons branch742 (replay_cons branch743 (replay_cons branch744 (replay_cons branch745 rfl)))))))
  have branch724 : replayAt 44 ⟨2902200319321860442162041491590501291807211520,2902207497961077333876434125350740766040328355,262112,0,[262111, 18541, 5503, 4327, 223, 61]⟩ = true := by
    apply replay_of_children (ch := [⟨1521588801016619567500252409543000741279019313397760,1521589662483519352146074018277763824004985632257885,524288,0,[524287, 262111, 18541, 5503, 4327, 223, 61]⟩,
      ⟨1450264325968965525273678077845672581531565283082240,1450265011013627915588726773213144018938778522605405,499712,0,[499711, 262111, 18541, 5503, 4327, 223]⟩,
      ⟨5600788068640737799422878476213996193983812694179840,5600799020072703443085431508900998910676033312941555,1929842,0,[1929841, 262111, 18541, 5503, 61]⟩,
      ⟨7122980527323776313895100590387247759531527907573760,7122995243923296660394285701910961039501121373825635,2454338,0,[2454337, 262111, 18541, 4327, 61]⟩,
      ⟨6887641103429966650640180645834174009778881125416960,6887655237913632899390245658686269470782911147518685,2373248,0,[2373247, 262111, 5503, 4327, 223, 61]⟩,
      ⟨1521397255795544324711069714804555768193760037437440,1521398116788653921042038173625490675114426970586455,524222,0,[524221, 18541, 5503, 4327, 223, 61]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch725 (replay_cons branch734 (replay_cons branch735 (replay_cons branch736 (replay_cons branch737 (replay_cons branch738 rfl))))))
  have branch746 : replayAt 44 ⟨11608801277287441768648165966362005167228846080,11608863209154891047955811581435377011772432835,1048448,0,[1048447, 18541, 5503, 4327, 223, 61]⟩ = true := by decide +kernel
  have branch747 : replayAt 44 ⟨26277473383248255137651769647456713198094254080,26277627562039109001111153895434642082106096835,2373248,0,[2373247, 8191, 5503, 4327, 223, 61]⟩ = true := by decide +kernel
  have branch693 : replayAt 45 ⟨11072367229740952120322768479087189032960,11072436860570816691693344137982537039805,18542,0,[18541, 8191, 5503, 4327, 223, 61]⟩ = true := by
    apply replay_of_children (ch := [⟨5805109270146424305259783640363664163712532480,5805134704318091770837828318070450396988244035,524288,0,[524287, 18541, 8191, 5503, 4327, 223, 61]⟩,
      ⟨5532994773108310665950731282221617406038507520,5533018496032703379822772692535391566697996355,499712,0,[499711, 18541, 8191, 5503, 4327, 223]⟩,
      ⟨21367919319377738521787932167218579057745592320,21368042623440845455114174944588357263434321005,1929842,0,[1929841, 18541, 8191, 5503, 61]⟩,
      ⟨27175331641907948945088742943425893356776980480,27175491467062796526640567171583646010663884285,2454338,0,[2454337, 18541, 8191, 4327, 61]⟩,
      ⟨2902200319321860442162041491590501291807211520,2902207497961077333876434125350740766040328355,262112,0,[262111, 18541, 5503, 4327, 223, 61]⟩,
      ⟨11608801277287441768648165966362005167228846080,11608863209154891047955811581435377011772432835,1048448,0,[1048447, 18541, 5503, 4327, 223, 61]⟩,
      ⟨26277473383248255137651769647456713198094254080,26277627562039109001111153895434642082106096835,2373248,0,[2373247, 8191, 5503, 4327, 223, 61]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch694 (replay_cons branch695 (replay_cons branch722 (replay_cons branch723 (replay_cons branch724 (replay_cons branch746 (replay_cons branch747 rfl)))))))
  have branch748 : replayAt 45 ⟨44289468918963808481291073916348756131840,44291539002101060437561094583989581178535,74168,0,[74167, 8191, 5503, 4327, 223, 61]⟩ = true := by decide +kernel
  have branch749 : replayAt 45 ⟨156520349440290175933666351612042999234560,156529178467238947946520367043349375224655,262112,0,[262111, 5503, 4327, 223, 127, 73, 61]⟩ = true := by decide +kernel
  have branch680 : replayAt 46 ⟨597150643390192650216954399691898880,597186605931223595906010686477673105,8192,0,[8191, 5503, 4327, 223, 127, 73, 61]⟩ = true := by
    apply replay_of_children (ch := [⟨78269729130439331049236647076416569999360,78273845626011407938996726687315091545455,131072,0,[131071, 8191, 5503, 4327, 223, 127, 73, 61]⟩,
      ⟨18650208894362496851575919811177385820160,18650734889838044123740619749384208742255,31232,0,[31231, 8191, 5503, 4327, 223, 127, 73]⟩,
      ⟨89276409789407361978035550571537650155520,89281189146535721258736315660471562216815,149504,0,[149503, 8191, 5503, 4327, 223, 127, 61]⟩,
      ⟨11072367229740952120322768479087189032960,11072436860570816691693344137982537039805,18542,0,[18541, 8191, 5503, 4327, 223, 61]⟩,
      ⟨44289468918963808481291073916348756131840,44291539002101060437561094583989581178535,74168,0,[74167, 8191, 5503, 4327, 223, 61]⟩,
      ⟨156520349440290175933666351612042999234560,156529178467238947946520367043349375224655,262112,0,[262111, 5503, 4327, 223, 127, 73, 61]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch681 (replay_cons branch682 (replay_cons branch692 (replay_cons branch693 (replay_cons branch748 (replay_cons branch749 rfl))))))
  have branch750 : replayAt 46 ⟨2276636827925109478952138648825364480,2276978987893791249388428732680284305,31232,0,[31231, 5503, 4327, 223, 127, 73]⟩ = true := by decide +kernel
  have branch752 : replayAt 45 ⟨89276409789407361978035550571537650155520,89282448990822193184476427474006214175215,131072,0,[131071, 9343, 5503, 4327, 223, 127, 61]⟩ = true := by decide +kernel
  have branch753 : replayAt 45 ⟨21272894520132222971328783534624205701120,21273814683891691643036089649431896261615,31232,0,[31231, 9343, 5503, 4327, 223, 127]⟩ = true := by decide +kernel
  have branch757 : replayAt 42 ⟨1399561348569482981828157919611470555133269171163868692480,1399562293405408926332736520356682738255398773752629660165,1929842,0,[1929841, 524287, 131071, 15493, 9343, 5503]⟩ = true := by decide +kernel
  have branch758 : replayAt 42 ⟨1779936700064216512364306224086416100045847064690263326720,1779938098791429515710729305244659866673752221128946800405,2454338,0,[2454337, 524287, 131071, 15493, 9343, 4327]⟩ = true := by decide +kernel
  have branch759 : replayAt 42 ⟨7119746800256866049457224896345664400183388258761053306880,7119754570830386922208418833914400013832423192842909103315,9817352,0,[9817351, 524287, 131071, 15493, 9343, 4327]⟩ = true := by decide +kernel
  have branch760 : replayAt 42 ⟨1438188053008244187449204278388171520656616772985432309760,1438189043936338101448372581849436615909028813474872353195,1983104,0,[1983103, 524287, 131071, 9343, 5503, 4327, 223]⟩ = true := by decide +kernel
  have branch761 : replayAt 42 ⟨3041772837666100398456636125550507154585674450590163271680,3041775742107146600605196561775267529949467168635248063115,4194272,0,[4194271, 524287, 15493, 9343, 5503, 4327, 223]⟩ = true := by decide +kernel
  have branch762 : replayAt 42 ⟨760447560740670504729132676353130528757438478323086786560,760447742939957154040926963081397839977841831731275343745,1048574,0,[1048573, 131071, 15493, 9343, 5503, 4327, 223]⟩ = true := by decide +kernel
  have branch756 : replayAt 43 ⟨725220690900852495607494250623351836644279257661440,725221556286455167204311920182379138102775707300565,524288,0,[524287, 131071, 15493, 9343, 5503, 4327, 223]⟩ = true := by
    apply replay_of_children (ch := [⟨1399561348569482981828157919611470555133269171163868692480,1399562293405408926332736520356682738255398773752629660165,1929842,0,[1929841, 524287, 131071, 15493, 9343, 5503]⟩,
      ⟨1779936700064216512364306224086416100045847064690263326720,1779938098791429515710729305244659866673752221128946800405,2454338,0,[2454337, 524287, 131071, 15493, 9343, 4327]⟩,
      ⟨7119746800256866049457224896345664400183388258761053306880,7119754570830386922208418833914400013832423192842909103315,9817352,0,[9817351, 524287, 131071, 15493, 9343, 4327]⟩,
      ⟨1438188053008244187449204278388171520656616772985432309760,1438189043936338101448372581849436615909028813474872353195,1983104,0,[1983103, 524287, 131071, 9343, 5503, 4327, 223]⟩,
      ⟨3041772837666100398456636125550507154585674450590163271680,3041775742107146600605196561775267529949467168635248063115,4194272,0,[4194271, 524287, 15493, 9343, 5503, 4327, 223]⟩,
      ⟨760447560740670504729132676353130528757438478323086786560,760447742939957154040926963081397839977841831731275343745,1048574,0,[1048573, 131071, 15493, 9343, 5503, 4327, 223]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch757 (replay_cons branch758 (replay_cons branch759 (replay_cons branch760 (replay_cons branch761 (replay_cons branch762 rfl))))))
  have branch763 : replayAt 43 ⟨2669451424731222118049922789786282644526041357352960,2669458318450407746773687923516476163352131129996795,1929842,0,[1929841, 131071, 15493, 9343, 5503]⟩ = true := by decide +kernel
  have branch764 : replayAt 43 ⟨3394959831360276245812046478436310005275434617405440,3394968974610145808899952326196643950114636107950315,2454338,0,[2454337, 131071, 15493, 9343, 4327]⟩ = true := by decide +kernel
  have branch765 : replayAt 43 ⟨2743126016632545828722389752174704591096147104235520,2743133138789132863199683726373983363899979998502485,1983104,0,[1983103, 131071, 9343, 5503, 4327, 223]⟩ = true := by decide +kernel
  have branch766 : replayAt 43 ⟨5801721263248635098374626399136556920214985753231360,5801737868967085967428520184126761735365300243254645,4194272,0,[4194271, 15493, 9343, 5503, 4327, 223]⟩ = true := by decide +kernel
  have branch755 : replayAt 44 ⟨1383248693277077666487682820555404351509626880,1383252982214808239007093290854778276216605995,131072,0,[131071, 15493, 9343, 5503, 4327, 223]⟩ = true := by
    apply replay_of_children (ch := [⟨725220690900852495607494250623351836644279257661440,725221556286455167204311920182379138102775707300565,524288,0,[524287, 131071, 15493, 9343, 5503, 4327, 223]⟩,
      ⟨2669451424731222118049922789786282644526041357352960,2669458318450407746773687923516476163352131129996795,1929842,0,[1929841, 131071, 15493, 9343, 5503]⟩,
      ⟨3394959831360276245812046478436310005275434617405440,3394968974610145808899952326196643950114636107950315,2454338,0,[2454337, 131071, 15493, 9343, 4327]⟩,
      ⟨2743126016632545828722389752174704591096147104235520,2743133138789132863199683726373983363899979998502485,1983104,0,[1983103, 131071, 9343, 5503, 4327, 223]⟩,
      ⟨5801721263248635098374626399136556920214985753231360,5801737868967085967428520184126761735365300243254645,4194272,0,[4194271, 15493, 9343, 5503, 4327, 223]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch756 (replay_cons branch763 (replay_cons branch764 (replay_cons branch765 (replay_cons branch766 rfl)))))
  have branch767 : replayAt 44 ⟨5532994773108310665950731282221617406038507520,5533043589248996095278985589355228373192969515,524288,0,[524287, 15493, 9343, 5503, 4327, 223]⟩ = true := by decide +kernel
  have branch754 : replayAt 45 ⟨10553350015846844989682638706629977047040,10553463254379750204141978705089442181845,15494,0,[15493, 9343, 5503, 4327, 223]⟩ = true := by
    apply replay_of_children (ch := [⟨1383248693277077666487682820555404351509626880,1383252982214808239007093290854778276216605995,131072,0,[131071, 15493, 9343, 5503, 4327, 223]⟩,
      ⟨5532994773108310665950731282221617406038507520,5533043589248996095278985589355228373192969515,524288,0,[524287, 15493, 9343, 5503, 4327, 223]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch755 (replay_cons branch767 rfl))
  have branch751 : replayAt 46 ⟨681124952616938491653713612148572160,681176225029351978580131588787803665,9344,0,[9343, 5503, 4327, 223, 127, 61]⟩ = true := by
    apply replay_of_children (ch := [⟨89276409789407361978035550571537650155520,89282448990822193184476427474006214175215,131072,0,[131071, 9343, 5503, 4327, 223, 127, 61]⟩,
      ⟨21272894520132222971328783534624205701120,21273814683891691643036089649431896261615,31232,0,[31231, 9343, 5503, 4327, 223, 127]⟩,
      ⟨10553350015846844989682638706629977047040,10553463254379750204141978705089442181845,15494,0,[15493, 9343, 5503, 4327, 223]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch752 (replay_cons branch753 (replay_cons branch754 rfl)))
  have branch768 : replayAt 46 ⟨1129425301353472280573912532815708160,1129558306152172771501870780808031915,15494,0,[15493, 5503, 4327, 223, 73]⟩ = true := by decide +kernel
  have branch769 : replayAt 46 ⟨1351607327849237319375337949107322880,1351780840015970783993815668170252355,18542,0,[18541, 5503, 4327, 223, 61]⟩ = true := by decide +kernel
  have branch770 : replayAt 46 ⟨5406429311396949277501351796429291520,5407342083030284511971809862530775385,74168,0,[74167, 5503, 4327, 223, 61]⟩ = true := by decide +kernel
  have branch679 : replayAt 47 ⟨72894365648216876247186816368640,72907655467125332182396616588655,5504,0,[5503, 4327, 223, 127, 73, 61]⟩ = true := by
    apply replay_of_children (ch := [⟨597150643390192650216954399691898880,597186605931223595906010686477673105,8192,0,[8191, 5503, 4327, 223, 127, 73, 61]⟩,
      ⟨2276636827925109478952138648825364480,2276978987893791249388428732680284305,31232,0,[31231, 5503, 4327, 223, 127, 73]⟩,
      ⟨681124952616938491653713612148572160,681176225029351978580131588787803665,9344,0,[9343, 5503, 4327, 223, 127, 61]⟩,
      ⟨1129425301353472280573912532815708160,1129558306152172771501870780808031915,15494,0,[15493, 5503, 4327, 223, 73]⟩,
      ⟨1351607327849237319375337949107322880,1351780840015970783993815668170252355,18542,0,[18541, 5503, 4327, 223, 61]⟩,
      ⟨5406429311396949277501351796429291520,5407342083030284511971809862530775385,74168,0,[74167, 5503, 4327, 223, 61]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch680 (replay_cons branch750 (replay_cons branch751 (replay_cons branch768 (replay_cons branch769 (replay_cons branch770 rfl))))))
  have branch771 : replayAt 47 ⟨413633144608486460565432167301120,413770486624348764199242001213935,31232,0,[31231, 4327, 223, 127, 73, 43]⟩ = true := by decide +kernel
  have branch772 : replayAt 47 ⟨277909769033826840692399737405440,277997698467506968050741087748455,20984,0,[20983, 4327, 223, 127, 73]⟩ = true := by decide +kernel
  have branch773 : replayAt 47 ⟨123750899821391441070805525463040,123782704893576590692373539667055,9344,0,[9343, 4327, 223, 127, 61, 43]⟩ = true := by decide +kernel
  have branch776 : replayAt 45 ⟨89276409789407361978035550571537650155520,89283105396051900351277930840682687557845,131072,0,[131071, 8191, 6277, 4327, 223, 127, 61]⟩ = true := by decide +kernel
  have branch777 : replayAt 45 ⟨21272894520132222971328783534624205701120,21273971089135635646868956962908355129045,31232,0,[31231, 8191, 6277, 4327, 223, 127]⟩ = true := by decide +kernel
  have branch778 : replayAt 45 ⟨10553350015846844989682638706629977047040,10553540843520169161312181813785634338135,15494,0,[15493, 8191, 6277, 4327, 223]⟩ = true := by decide +kernel
  have branch781 : replayAt 43 ⟨35844175407753158385261743394982515579654652758589440,35844208876896985625927962555319510065691408105784195,7995392,0,[7995391, 524287, 12553, 8191, 4327, 223, 127]⟩ = true := by decide +kernel
  have branch782 : replayAt 43 ⟨37865660886071268635993057536642906472940840450785280,37865696495588726102729963789748724462178214593646435,8446304,0,[8446303, 524287, 12553, 8191, 223, 127]⟩ = true := by decide +kernel
  have branch783 : replayAt 43 ⟨4927191529232634340954014658968902788999474116034560,4927192263094546637065718079598833224575083559830765,1099058,0,[1099057, 524287, 12553, 8191, 223, 61]⟩ = true := by decide +kernel
  have branch784 : replayAt 43 ⟨8651682763928168960887758023228860802731360062013440,8651687441327104032476516181099880997024907563654445,1929842,0,[1929841, 524287, 12553, 8191, 127, 61]⟩ = true := by decide +kernel
  have branch786 : replayAt 42 ⟨150323016071631933610843617355930513977831045501750324756480,150323027158330414363663494824832560264175620482722253732605,31981568,0,[31981567, 1048447, 524287, 12553, 4327, 223, 127]⟩ = true := by decide +kernel
  have branch787 : replayAt 42 ⟨298297235017144618259017803190674613674758480917535800688640,298297261644171814987253507676051635500485925188795989269245,63463424,0,[63463423, 1048447, 524287, 12553, 4327, 223]⟩ = true := by decide +kernel
  have branch788 : replayAt 42 ⟨549541517770064281888821748694631223230431526998202006896640,549541570782895504570632335116646084086727074865384884501245,116916224,0,[116916223, 1048447, 524287, 12553, 4327, 127, 61]⟩ = true := by decide +kernel
  have branch789 : replayAt 42 ⟨166610576470786725597879183478255976942129849868359030538240,166610589268013191481482536052015924517352632944514913147645,35446784,0,[35446783, 1048447, 524287, 12553, 223, 127, 61]⟩ = true := by decide +kernel
  have branch790 : replayAt 42 ⟨82654465671054352152072876178666051061134730208131237806080,82654469651166804255237837753839840288896069456771007911005,17584928,0,[17584927, 1048447, 524287, 12553, 223, 61]⟩ = true := by decide +kernel
  have branch791 : replayAt 42 ⟨315120150370894717579777840431164319670576158918500344135680,315120178764673152606976428245155887462166059927922373428155,67042538,0,[67042537, 1048447, 524287, 12553, 223]⟩ = true := by decide +kernel
  have branch792 : replayAt 42 ⟨421044596714332088046287805869366805738013120020045763706880,421044636232350454631069885279926397092559548941261507554205,89578208,0,[89578207, 1048447, 524287, 4327, 127, 61]⟩ = true := by decide +kernel
  have branch793 : replayAt 42 ⟨78857825234482753643126808654473718243603420923428067082240,78857828815870070914443029107853558517336024497398129023645,16777184,0,[16777183, 1048447, 12553, 4327, 223, 127, 61]⟩ = true := by decide +kernel
  have branch785 : replayAt 43 ⟨4700301625975059559645218688337310852858466648719360,4700302119603158105531961420928266593821860588717315,1048448,0,[1048447, 524287, 12553, 4327, 223, 127, 61]⟩ = true := by
    apply replay_of_children (ch := [⟨150323016071631933610843617355930513977831045501750324756480,150323027158330414363663494824832560264175620482722253732605,31981568,0,[31981567, 1048447, 524287, 12553, 4327, 223, 127]⟩,
      ⟨298297235017144618259017803190674613674758480917535800688640,298297261644171814987253507676051635500485925188795989269245,63463424,0,[63463423, 1048447, 524287, 12553, 4327, 223]⟩,
      ⟨549541517770064281888821748694631223230431526998202006896640,549541570782895504570632335116646084086727074865384884501245,116916224,0,[116916223, 1048447, 524287, 12553, 4327, 127, 61]⟩,
      ⟨166610576470786725597879183478255976942129849868359030538240,166610589268013191481482536052015924517352632944514913147645,35446784,0,[35446783, 1048447, 524287, 12553, 223, 127, 61]⟩,
      ⟨82654465671054352152072876178666051061134730208131237806080,82654469651166804255237837753839840288896069456771007911005,17584928,0,[17584927, 1048447, 524287, 12553, 223, 61]⟩,
      ⟨315120150370894717579777840431164319670576158918500344135680,315120178764673152606976428245155887462166059927922373428155,67042538,0,[67042537, 1048447, 524287, 12553, 223]⟩,
      ⟨421044596714332088046287805869366805738013120020045763706880,421044636232350454631069885279926397092559548941261507554205,89578208,0,[89578207, 1048447, 524287, 4327, 127, 61]⟩,
      ⟨78857825234482753643126808654473718243603420923428067082240,78857828815870070914443029107853558517336024497398129023645,16777184,0,[16777183, 1048447, 12553, 4327, 223, 127, 61]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch786 (replay_cons branch787 (replay_cons branch788 (replay_cons branch789 (replay_cons branch790 (replay_cons branch791 (replay_cons branch792 (replay_cons branch793 rfl))))))))
  have branch794 : replayAt 43 ⟨7203380089227801569066833133280217694534529586298880,7203383233146092449385578448699250398370991211116035,1606784,0,[1606783, 524287, 8191, 4327, 223, 127, 61]⟩ = true := by decide +kernel
  have branch795 : replayAt 43 ⟨27462886590180993482067301320630829960412894047764480,27462911185113373324382002891793189337400330557082635,6125864,0,[6125863, 524287, 8191, 4327, 223, 127]⟩ = true := by decide +kernel
  have branch796 : replayAt 43 ⟨14294207364561418738616996998852931987591957147811840,14294218016334640755634327003782129027031259982204345,3188462,0,[3188461, 524287, 8191, 4327, 223, 61]⟩ = true := by decide +kernel
  have branch797 : replayAt 43 ⟨4700866497103501654536443906521455895023133057351680,4700866991329692682788891935431180867591370687400585,1048574,0,[1048573, 12553, 8191, 4327, 223, 127, 61]⟩ = true := by decide +kernel
  have branch798 : replayAt 43 ⟨75213863953656026472583102504343294320370128917626880,75213939107909194183819524599577812247386872676824035,16777184,0,[16777183, 12553, 8191, 4327, 223, 127, 61]⟩ = true := by decide +kernel
  have branch780 : replayAt 44 ⟨4483104193984880089089033207500334640209592320,4483108940750613150242178594557728329445227645,524288,0,[524287, 12553, 8191, 4327, 223, 127, 61]⟩ = true := by
    apply replay_of_children (ch := [⟨35844175407753158385261743394982515579654652758589440,35844208876896985625927962555319510065691408105784195,7995392,0,[7995391, 524287, 12553, 8191, 4327, 223, 127]⟩,
      ⟨37865660886071268635993057536642906472940840450785280,37865696495588726102729963789748724462178214593646435,8446304,0,[8446303, 524287, 12553, 8191, 223, 127]⟩,
      ⟨4927191529232634340954014658968902788999474116034560,4927192263094546637065718079598833224575083559830765,1099058,0,[1099057, 524287, 12553, 8191, 223, 61]⟩,
      ⟨8651682763928168960887758023228860802731360062013440,8651687441327104032476516181099880997024907563654445,1929842,0,[1929841, 524287, 12553, 8191, 127, 61]⟩,
      ⟨4700301625975059559645218688337310852858466648719360,4700302119603158105531961420928266593821860588717315,1048448,0,[1048447, 524287, 12553, 4327, 223, 127, 61]⟩,
      ⟨7203380089227801569066833133280217694534529586298880,7203383233146092449385578448699250398370991211116035,1606784,0,[1606783, 524287, 8191, 4327, 223, 127, 61]⟩,
      ⟨27462886590180993482067301320630829960412894047764480,27462911185113373324382002891793189337400330557082635,6125864,0,[6125863, 524287, 8191, 4327, 223, 127]⟩,
      ⟨14294207364561418738616996998852931987591957147811840,14294218016334640755634327003782129027031259982204345,3188462,0,[3188461, 524287, 8191, 4327, 223, 61]⟩,
      ⟨4700866497103501654536443906521455895023133057351680,4700866991329692682788891935431180867591370687400585,1048574,0,[1048573, 12553, 8191, 4327, 223, 127, 61]⟩,
      ⟨75213863953656026472583102504343294320370128917626880,75213939107909194183819524599577812247386872676824035,16777184,0,[16777183, 12553, 8191, 4327, 223, 127, 61]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch781 (replay_cons branch782 (replay_cons branch783 (replay_cons branch784 (replay_cons branch785 (replay_cons branch794 (replay_cons branch795 (replay_cons branch796 (replay_cons branch797 (replay_cons branch798 rfl))))))))))
  have branch799 : replayAt 44 ⟨4272958684891838834912984775898756453949767680,4272962808330989797421391924013063419912002685,499712,0,[499711, 12553, 8191, 4327, 223, 127]⟩ = true := by decide +kernel
  have branch800 : replayAt 44 ⟨9397872026887196237476376836717420175551365120,9397891351672932262416802399446931212437240595,1099058,0,[1099057, 12553, 8191, 223, 61]⟩ = true := by decide +kernel
  have branch801 : replayAt 44 ⟨16501775291305864259505764051873895268881530880,16501815687451918572225739301374783271423681235,1929842,0,[1929841, 12553, 8191, 127, 61]⟩ = true := by decide +kernel
  have branch802 : replayAt 44 ⟨8965113880109900588312566162752744394032414720,8965131921262892472123019302268159603083541245,1048448,0,[1048447, 12553, 4327, 223, 127, 61]⟩ = true := by decide +kernel
  have branch803 : replayAt 44 ⟨13739357164817431581624666468201098813122805760,13739389367171210519020266473704765516541495805,1606784,0,[1606783, 8191, 4327, 223, 127, 61]⟩ = true := by decide +kernel
  have branch804 : replayAt 44 ⟨27264036873934590794786447522836555457290567680,27264109192741076463147716811178093347787108935,3188462,0,[3188461, 8191, 4327, 223, 61]⟩ = true := by decide +kernel
  have branch779 : replayAt 45 ⟨8550842655153045824220720686913174896640,8550868018376601270377061789740596904835,12554,0,[12553, 8191, 4327, 223, 127, 61]⟩ = true := by
    apply replay_of_children (ch := [⟨4483104193984880089089033207500334640209592320,4483108940750613150242178594557728329445227645,524288,0,[524287, 12553, 8191, 4327, 223, 127, 61]⟩,
      ⟨4272958684891838834912984775898756453949767680,4272962808330989797421391924013063419912002685,499712,0,[499711, 12553, 8191, 4327, 223, 127]⟩,
      ⟨9397872026887196237476376836717420175551365120,9397891351672932262416802399446931212437240595,1099058,0,[1099057, 12553, 8191, 223, 61]⟩,
      ⟨16501775291305864259505764051873895268881530880,16501815687451918572225739301374783271423681235,1929842,0,[1929841, 12553, 8191, 127, 61]⟩,
      ⟨8965113880109900588312566162752744394032414720,8965131921262892472123019302268159603083541245,1048448,0,[1048447, 12553, 4327, 223, 127, 61]⟩,
      ⟨13739357164817431581624666468201098813122805760,13739389367171210519020266473704765516541495805,1606784,0,[1606783, 8191, 4327, 223, 127, 61]⟩,
      ⟨27264036873934590794786447522836555457290567680,27264109192741076463147716811178093347787108935,3188462,0,[3188461, 8191, 4327, 223, 61]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch780 (replay_cons branch799 (replay_cons branch800 (replay_cons branch801 (replay_cons branch802 (replay_cons branch803 (replay_cons branch804 rfl)))))))
  have branch805 : replayAt 45 ⟨11158188973770686370271136394217909125120,11158429778461491707961973167986992583295,16382,0,[16381, 6277, 4327, 223, 127, 61]⟩ = true := by decide +kernel
  have branch775 : replayAt 46 ⟨681124952616938491653713612148572160,681181233042029894875891164641169195,8192,0,[8191, 6277, 4327, 223, 127, 61]⟩ = true := by
    apply replay_of_children (ch := [⟨89276409789407361978035550571537650155520,89283105396051900351277930840682687557845,131072,0,[131071, 8191, 6277, 4327, 223, 127, 61]⟩,
      ⟨21272894520132222971328783534624205701120,21273971089135635646868956962908355129045,31232,0,[31231, 8191, 6277, 4327, 223, 127]⟩,
      ⟨10553350015846844989682638706629977047040,10553540843520169161312181813785634338135,15494,0,[15493, 8191, 6277, 4327, 223]⟩,
      ⟨8550842655153045824220720686913174896640,8550868018376601270377061789740596904835,12554,0,[12553, 8191, 4327, 223, 127, 61]⟩,
      ⟨11158188973770686370271136394217909125120,11158429778461491707961973167986992583295,16382,0,[16381, 6277, 4327, 223, 127, 61]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch776 (replay_cons branch777 (replay_cons branch778 (replay_cons branch779 (replay_cons branch805 rfl)))))
  have branch806 : replayAt 46 ⟨2596788881852077999429783146316431360,2597237344541037192878642041619869995,31232,0,[31231, 6277, 4327, 223, 127]⟩ = true := by decide +kernel
  have branch807 : replayAt 46 ⟨1288250734356304320029618982742917120,1288431307962418405727283825391970985,15494,0,[15493, 6277, 4327, 223]⟩ = true := by decide +kernel
  have branch808 : replayAt 46 ⟨1043804035052862039089443443226705920,1043934564568013828638391135360834685,12554,0,[12553, 4327, 223, 127, 61]⟩ = true := by decide +kernel
  have branch774 : replayAt 47 ⟨83145135817497374469447462420480,83162157617144413975813840146645,6278,0,[6277, 4327, 223, 127, 61]⟩ = true := by
    apply replay_of_children (ch := [⟨681124952616938491653713612148572160,681181233042029894875891164641169195,8192,0,[8191, 6277, 4327, 223, 127, 61]⟩,
      ⟨2596788881852077999429783146316431360,2597237344541037192878642041619869995,31232,0,[31231, 6277, 4327, 223, 127]⟩,
      ⟨1288250734356304320029618982742917120,1288431307962418405727283825391970985,15494,0,[15493, 6277, 4327, 223]⟩,
      ⟨1043804035052862039089443443226705920,1043934564568013828638391135360834685,12554,0,[12553, 4327, 223, 127, 61]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch775 (replay_cons branch806 (replay_cons branch807 (replay_cons branch808 rfl))))
  have branch809 : replayAt 47 ⟨332580543269989497877789849681920,332688376600942070948966280057735,25112,0,[25111, 4327, 223, 127, 61]⟩ = true := by decide +kernel
  have branch810 : replayAt 47 ⟨205200817833116330046132364247040,205262276240627434399758455534805,15494,0,[15493, 4327, 223, 73, 43]⟩ = true := by decide +kernel
  have branch811 : replayAt 47 ⟨245568191833073640874879714590720,245644346722873120842052638228285,18542,0,[18541, 4327, 223, 61, 43]⟩ = true := by decide +kernel
  have branch669 : replayAt 48 ⟨13243889107597542922817372160,13248710788138348570306490385,4328,0,[4327, 223, 127, 73, 61, 43]⟩ = true := by
    apply replay_of_children (ch := [⟨108493939569439071623719912734720,108520190065641213139380462743535,8192,0,[8191, 4327, 223, 127, 73, 61, 43]⟩,
      ⟨72894365648216876247186816368640,72907655467125332182396616588655,5504,0,[5503, 4327, 223, 127, 73, 61]⟩,
      ⟨413633144608486460565432167301120,413770486624348764199242001213935,31232,0,[31231, 4327, 223, 127, 73, 43]⟩,
      ⟨277909769033826840692399737405440,277997698467506968050741087748455,20984,0,[20983, 4327, 223, 127, 73]⟩,
      ⟨123750899821391441070805525463040,123782704893576590692373539667055,9344,0,[9343, 4327, 223, 127, 61, 43]⟩,
      ⟨83145135817497374469447462420480,83162157617144413975813840146645,6278,0,[6277, 4327, 223, 127, 61]⟩,
      ⟨332580543269989497877789849681920,332688376600942070948966280057735,25112,0,[25111, 4327, 223, 127, 61]⟩,
      ⟨205200817833116330046132364247040,205262276240627434399758455534805,15494,0,[15493, 4327, 223, 73, 43]⟩,
      ⟨245568191833073640874879714590720,245644346722873120842052638228285,18542,0,[18541, 4327, 223, 61, 43]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch670 (replay_cons branch679 (replay_cons branch771 (replay_cons branch772 (replay_cons branch773 (replay_cons branch774 (replay_cons branch809 (replay_cons branch810 (replay_cons branch811 rfl)))))))))
  have branch340 : replayAt 49 ⟨3060048315064127292702720,3061869837794857538781255,542,0,[541, 223, 127, 73, 61, 43]⟩ = true := by
    apply replay_of_children (ch := [⟨25067915797005330781820682240,25079775841377678100157259705,8192,0,[8191, 541, 223, 127, 73, 61, 43]⟩,
      ⟨16842505926112956619035770880,16849469717385101035913246265,5504,0,[5503, 541, 223, 127, 73, 61]⟩,
      ⟨5973214311005176475355709440,5973708053537767058162228505,1952,0,[1951, 541, 223, 127, 73, 43]⟩,
      ⟨64212053843305647110073876480,64247214806449495736247073665,20984,0,[20983, 541, 223, 127, 73]⟩,
      ⟨28593091455959205423014215680,28607049894517353984833265465,9344,0,[9343, 541, 223, 127, 61, 43]⟩,
      ⟨19210983321972591143587676160,19219356971838320770929937635,6278,0,[6277, 541, 223, 127, 61]⟩,
      ⟨76843933287890364574350704640,76886613496866667656336094305,25112,0,[25111, 541, 223, 127, 61]⟩,
      ⟨47412388593603588273135943680,47437549396955727848337983715,15494,0,[15493, 541, 223, 73, 43]⟩,
      ⟨56739415857919048261293834240,56770128662554453626543248955,18542,0,[18541, 541, 223, 61, 43]⟩,
      ⟨5459126194074403090181652480,5459313920788230991646977665,1784,0,[1783, 541, 127, 73, 61, 43]⟩,
      ⟨13243889107597542922817372160,13248710788138348570306490385,4328,0,[4327, 223, 127, 73, 61, 43]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch341 (replay_cons branch342 (replay_cons branch343 (replay_cons branch475 (replay_cons branch476 (replay_cons branch477 (replay_cons branch478 (replay_cons branch479 (replay_cons branch480 (replay_cons branch481 (replay_cons branch669 rfl)))))))))))
  have branch100 : replayAt 50 ⟨5645845599749312348160,5659648498696594341555,272,0,[271, 223, 127, 73, 61, 43]⟩ = true := by
    apply replay_of_children (ch := [⟨31074734181020215164272640,31145045688327358661577165,5504,0,[5503, 271, 223, 127, 73, 61]⟩,
      ⟨2755172652677664425902080,2756248818865241444337285,488,0,[487, 271, 223, 127, 73, 43]⟩,
      ⟨11020690610710657703608320,11041974220957055560373805,1952,0,[1951, 271, 223, 127, 73, 43]⟩,
      ⟨35444618675226182921748480,35525613626318522681940735,6278,0,[6277, 271, 223, 127, 61]⟩,
      ⟨10072188549952773229117440,10091153273176027710992565,1784,0,[1783, 271, 127, 73, 61, 43]⟩,
      ⟨3060048315064127292702720,3061869837794857538781255,542,0,[541, 223, 127, 73, 61, 43]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch101 (replay_cons branch102 (replay_cons branch337 (replay_cons branch338 (replay_cons branch339 (replay_cons branch340 rfl))))))
  have branch812 : replayAt 50 ⟨22583382398997249392640,22701246930196302764835,1088,0,[1087, 223, 127, 73, 61, 43]⟩ = true := by decide +kernel
  have branch813 : replayAt 50 ⟨10129311223079648624640,10170659848211223041835,488,0,[487, 223, 127, 73, 43, 17]⟩ = true := by decide +kernel
  have branch814 : replayAt 50 ⟨40517244892318594498560,40745292328254817565955,1952,0,[1951, 223, 127, 73, 43, 17]⟩ = true := by decide +kernel
  have branch815 : replayAt 50 ⟨37030104963061666283520,37236727945298995243515,1784,0,[1783, 127, 73, 61, 43, 17]⟩ = true := by decide +kernel
  have branch99 : replayAt 51 ⟨20756785293196001280,20884311803308466205,224,0,[223, 127, 73, 61, 43, 17]⟩ = true := by
    apply replay_of_children (ch := [⟨5645845599749312348160,5659648498696594341555,272,0,[271, 223, 127, 73, 61, 43]⟩,
      ⟨22583382398997249392640,22701246930196302764835,1088,0,[1087, 223, 127, 73, 61, 43]⟩,
      ⟨10129311223079648624640,10170659848211223041835,488,0,[487, 223, 127, 73, 43, 17]⟩,
      ⟨40517244892318594498560,40745292328254817565955,1952,0,[1951, 223, 127, 73, 43, 17]⟩,
      ⟨37030104963061666283520,37236727945298995243515,1784,0,[1783, 127, 73, 61, 43, 17]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch100 (replay_cons branch812 (replay_cons branch813 (replay_cons branch814 (replay_cons branch815 rfl)))))
  have branch817 : replayAt 50 ⟨15173210049326276935680,15253133397832525557285,602,0,[601, 271, 127, 73, 61]⟩ = true := by decide +kernel
  have branch819 : replayAt 49 ⟨7404526504071223144611840,7428275964744439946397795,602,0,[601, 487, 271, 127, 73]⟩ = true := by decide +kernel
  have branch820 : replayAt 49 ⟨12570475227841843943178240,12619417237943549393131695,1022,0,[1021, 487, 271, 127, 43]⟩ = true := by decide +kernel
  have branch821 : replayAt 49 ⟨21869182930628961380597760,21963471529701946397252715,1778,0,[1777, 487, 271, 73, 43]⟩ = true := by decide +kernel
  have branch823 : replayAt 48 ⟨23892857244020705901422837760,23958390041411841306850790385,3584,0,[3583, 541, 487, 127, 73, 43]⟩ = true := by decide +kernel
  have branch825 : replayAt 47 ⟨32876571567772491320357824757760,32917149559126943812110887315145,8192,0,[8191, 601, 541, 487, 127, 73]⟩ = true := by decide +kernel
  have branch826 : replayAt 47 ⟨37499839444490497912283143864320,37546688845186550608784277888585,9344,0,[9343, 601, 541, 487, 127]⟩ = true := by decide +kernel
  have branch827 : replayAt 47 ⟨17369360564614177543274983587840,17388903203802012681602223100065,4328,0,[4327, 601, 487, 127, 73]⟩ = true := by decide +kernel
  have branch829 : replayAt 46 ⟨39517639024462534567070105358827520,39533496620511459518345175665489145,8192,0,[8191, 1201, 541, 487, 127, 73]⟩ = true := by decide +kernel
  have branch830 : replayAt 46 ⟨45074807012277578490564338924912640,45093573303069047281149917744190585,9344,0,[9343, 1201, 541, 487, 127]⟩ = true := by decide +kernel
  have branch831 : replayAt 46 ⟨89445320164988319817213610054123520,89487310565364787074794030278822395,18542,0,[18541, 1201, 541, 487]⟩ = true := by decide +kernel
  have branch832 : replayAt 46 ⟨75176133612942399742824770741207040,75210655333589314329675604003823385,15584,0,[15583, 1201, 541, 127, 73]⟩ = true := by decide +kernel
  have branch836 : replayAt 43 ⟨209469597394525651038512724448201074710497198080,209481215412245517054415907720247889773837576495,131072,0,[131071, 9343, 8191, 4327, 1201, 487, 127]⟩ = true := by decide +kernel
  have branch837 : replayAt 43 ⟨61419186150103834691712349136301145197096468480,61421463096398192322621005024733515818894735695,38432,0,[38431, 9343, 8191, 4327, 487, 127]⟩ = true := by decide +kernel
  have branch840 : replayAt 41 ⟨486546944718457236509785625736525599066068378685989359452160,486546999130783001717469086120158634501130333258858169768845,35446784,0,[35446783, 524287, 16381, 9343, 1201, 487, 127]⟩ = true := by decide +kernel
  have branch841 : replayAt 41 ⟨241372898356422144674776462767729496411682359738752533790720,241372918433356351069787306345393961875808541718516261933805,17584928,0,[17584927, 524287, 16381, 9343, 1201, 487]⟩ = true := by decide +kernel
  have branch842 : replayAt 41 ⟨231394884841688158379165624739929655024585254316481267630080,231394903521251778078311885075490748455010561830246533126565,16857992,0,[16857991, 524287, 16381, 9343, 1201, 127]⟩ = true := by decide +kernel
  have branch843 : replayAt 41 ⟨925579539366752633516662498959718620098341017265925070520320,925579655263384213342387621995900025016241448342726237287405,67431968,0,[67431967, 524287, 16381, 9343, 1201, 127]⟩ = true := by decide +kernel
  have branch844 : replayAt 41 ⟨499635407690291764209970980343231515344280108869628953886720,499635463935590911834155340617650284024776691307682647144805,36400328,0,[36400327, 524287, 16381, 4327, 1201, 127]⟩ = true := by decide +kernel
  have branch845 : replayAt 41 ⟨460487953630289345462606790801365024168087942642430765957120,460488004393184528941290548560832681368349343424869308216205,33548288,0,[33548287, 524287, 9343, 4327, 1201, 487, 127]⟩ = true := by decide +kernel
  have branch846 : replayAt 41 ⟨913780782985105419902360350496458719833549511181073551196160,913780897229380535893060021606225440451571091193983505372845,66572384,0,[66572383, 524287, 9343, 4327, 1201, 487]⟩ = true := by decide +kernel
  have branch848 : replayAt 40 ⟨36250993397851413686787097512318844172817122153183721075630428651520,36250996083602905266057695847361988539385033594165436725295889846995,157417472,0,[157417471, 16777183, 16381, 9343, 4327, 487, 127]⟩ = true := by decide +kernel
  have branch849 : replayAt 40 ⟨8162887616179385253056191243536825496241657345796521705571027517440,8162888042517987353103293154680661400055577307934849885256980263635,35446784,0,[35446783, 16777183, 16381, 9343, 1201, 487, 127]⟩ = true := by decide +kernel
  have branch850 : replayAt 40 ⟨4049557528338991902883344874723347023526134698891243189873126932480,4049557623800492806110067409633735705485463177374681814939380371315,17584928,0,[17584927, 16777183, 16381, 9343, 1201, 487]⟩ = true := by decide +kernel
  have branch851 : replayAt 40 ⟨3882154559647813103748403452736751969403991335354400459583096094720,3882154641643385469895226826986477101636679462758861021379943166395,16857992,0,[16857991, 16777183, 16381, 9343, 1201, 127]⟩ = true := by decide +kernel
  have branch852 : replayAt 40 ⟨15528618238591252414993613810947007877615965341417601838332384378880,15528619257430710146556278791160039969402060751030964801872217280115,67431968,0,[67431967, 16777183, 16381, 9343, 1201, 127]⟩ = true := by decide +kernel
  have branch853 : replayAt 40 ⟨38295421980591569097345647201123935238227462782428213157776578314240,38295424830797307871774598031187210092836645938782592725955677149235,166295264,0,[166295263, 16777183, 16381, 9343, 487, 127]⟩ = true := by decide +kernel
  have branch854 : replayAt 40 ⟨8382475167735039941835297771878778287529810734045796971085016596480,8382475611737308940978489799969651845085655084203501077072820984315,36400328,0,[36400327, 16777183, 16381, 4327, 1201, 127]⟩ = true := by decide +kernel
  have branch855 : replayAt 40 ⟨7725691127838832322065719248924008461632458341893507167723538350080,7725691519009260794816827789375476527697487342568879135026674850515,33548288,0,[33548287, 16777183, 9343, 4327, 1201, 487, 127]⟩ = true := by decide +kernel
  have branch856 : replayAt 40 ⟨15330668331805182889099161634583579291051909522194928285951396413440,15330669334721510227315936412471598153711610834471149768621703795635,66572384,0,[66572383, 16777183, 9343, 4327, 1201, 487]⟩ = true := by decide +kernel
  have branch847 : replayAt 41 ⟨230285704231430000900961600452577742912915804880818573148160,230285722755658457161071377187618447633331840238784148204845,16777184,0,[16777183, 16381, 9343, 4327, 1201, 487, 127]⟩ = true := by
    apply replay_of_children (ch := [⟨36250993397851413686787097512318844172817122153183721075630428651520,36250996083602905266057695847361988539385033594165436725295889846995,157417472,0,[157417471, 16777183, 16381, 9343, 4327, 487, 127]⟩,
      ⟨8162887616179385253056191243536825496241657345796521705571027517440,8162888042517987353103293154680661400055577307934849885256980263635,35446784,0,[35446783, 16777183, 16381, 9343, 1201, 487, 127]⟩,
      ⟨4049557528338991902883344874723347023526134698891243189873126932480,4049557623800492806110067409633735705485463177374681814939380371315,17584928,0,[17584927, 16777183, 16381, 9343, 1201, 487]⟩,
      ⟨3882154559647813103748403452736751969403991335354400459583096094720,3882154641643385469895226826986477101636679462758861021379943166395,16857992,0,[16857991, 16777183, 16381, 9343, 1201, 127]⟩,
      ⟨15528618238591252414993613810947007877615965341417601838332384378880,15528619257430710146556278791160039969402060751030964801872217280115,67431968,0,[67431967, 16777183, 16381, 9343, 1201, 127]⟩,
      ⟨38295421980591569097345647201123935238227462782428213157776578314240,38295424830797307871774598031187210092836645938782592725955677149235,166295264,0,[166295263, 16777183, 16381, 9343, 487, 127]⟩,
      ⟨8382475167735039941835297771878778287529810734045796971085016596480,8382475611737308940978489799969651845085655084203501077072820984315,36400328,0,[36400327, 16777183, 16381, 4327, 1201, 127]⟩,
      ⟨7725691127838832322065719248924008461632458341893507167723538350080,7725691519009260794816827789375476527697487342568879135026674850515,33548288,0,[33548287, 16777183, 9343, 4327, 1201, 487, 127]⟩,
      ⟨15330668331805182889099161634583579291051909522194928285951396413440,15330669334721510227315936412471598153711610834471149768621703795635,66572384,0,[66572383, 16777183, 9343, 4327, 1201, 487]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch848 (replay_cons branch849 (replay_cons branch850 (replay_cons branch851 (replay_cons branch852 (replay_cons branch853 (replay_cons branch854 (replay_cons branch855 (replay_cons branch856 rfl)))))))))
  have branch839 : replayAt 42 ⟨13726123778068476861251661807641720023629460395786240,13726125700343046693897979010398733067007246701593715,524288,0,[524287, 16381, 9343, 4327, 1201, 487, 127]⟩ = true := by
    apply replay_of_children (ch := [⟨486546944718457236509785625736525599066068378685989359452160,486546999130783001717469086120158634501130333258858169768845,35446784,0,[35446783, 524287, 16381, 9343, 1201, 487, 127]⟩,
      ⟨241372898356422144674776462767729496411682359738752533790720,241372918433356351069787306345393961875808541718516261933805,17584928,0,[17584927, 524287, 16381, 9343, 1201, 487]⟩,
      ⟨231394884841688158379165624739929655024585254316481267630080,231394903521251778078311885075490748455010561830246533126565,16857992,0,[16857991, 524287, 16381, 9343, 1201, 127]⟩,
      ⟨925579539366752633516662498959718620098341017265925070520320,925579655263384213342387621995900025016241448342726237287405,67431968,0,[67431967, 524287, 16381, 9343, 1201, 127]⟩,
      ⟨499635407690291764209970980343231515344280108869628953886720,499635463935590911834155340617650284024776691307682647144805,36400328,0,[36400327, 524287, 16381, 4327, 1201, 127]⟩,
      ⟨460487953630289345462606790801365024168087942642430765957120,460488004393184528941290548560832681368349343424869308216205,33548288,0,[33548287, 524287, 9343, 4327, 1201, 487, 127]⟩,
      ⟨913780782985105419902360350496458719833549511181073551196160,913780897229380535893060021606225440451571091193983505372845,66572384,0,[66572383, 524287, 9343, 4327, 1201, 487]⟩,
      ⟨230285704231430000900961600452577742912915804880818573148160,230285722755658457161071377187618447633331840238784148204845,16777184,0,[16777183, 16381, 9343, 4327, 1201, 487, 127]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch840 (replay_cons branch841 (replay_cons branch842 (replay_cons branch843 (replay_cons branch844 (replay_cons branch845 (replay_cons branch846 (replay_cons branch847 rfl))))))))
  have branch857 : replayAt 42 ⟨28773891729882019123408372732130229045353217093795840,28773924460919168070647243050527288237979929958426365,1099058,0,[1099057, 16381, 9343, 1201, 487]⟩ = true := by decide +kernel
  have branch838 : replayAt 43 ⟨26180503421914056513312648406299057051905556480,26180557023811474810357645736779155437779778445,16382,0,[16381, 9343, 4327, 1201, 487, 127]⟩ = true := by
    apply replay_of_children (ch := [⟨13726123778068476861251661807641720023629460395786240,13726125700343046693897979010398733067007246701593715,524288,0,[524287, 16381, 9343, 4327, 1201, 487, 127]⟩,
      ⟨28773891729882019123408372732130229045353217093795840,28773924460919168070647243050527288237979929958426365,1099058,0,[1099057, 16381, 9343, 1201, 487]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch839 (replay_cons branch857 rfl))
  have branch835 : replayAt 44 ⟨1598126200824933250721074863038643453296640,1598227032770372676293122870202011808667345,9344,0,[9343, 8191, 4327, 1201, 487, 127]⟩ = true := by
    apply replay_of_children (ch := [⟨209469597394525651038512724448201074710497198080,209481215412245517054415907720247889773837576495,131072,0,[131071, 9343, 8191, 4327, 1201, 487, 127]⟩,
      ⟨61419186150103834691712349136301145197096468480,61421463096398192322621005024733515818894735695,38432,0,[38431, 9343, 8191, 4327, 487, 127]⟩,
      ⟨26180503421914056513312648406299057051905556480,26180557023811474810357645736779155437779778445,16382,0,[16381, 9343, 4327, 1201, 487, 127]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch836 (replay_cons branch837 (replay_cons branch838 rfl)))
  have branch858 : replayAt 44 ⟨3171281679761976919399632931342308102635520,3171650156758587155212543202013860745424515,18542,0,[18541, 8191, 4327, 1201, 487]⟩ = true := by decide +kernel
  have branch859 : replayAt 44 ⟨12685126719047907677598531725369232410542080,12687113811353979480106180446780756696289305,74168,0,[74167, 8191, 4327, 1201, 487]⟩ = true := by decide +kernel
  have branch860 : replayAt 44 ⟨2665368013019666072264258418834997814231040,2665650417602559928789011418854538158456945,15584,0,[15583, 8191, 4327, 1201, 127, 73]⟩ = true := by decide +kernel
  have branch861 : replayAt 44 ⟨6573114956132687788068530515443187628113920,6574062195911184022543187950843788485378865,38432,0,[38431, 8191, 4327, 487, 127, 73]⟩ = true := by decide +kernel
  have branch862 : replayAt 44 ⟨2801851821694569404250069392797416208465920,2802157446624368490887043319787986239728115,16382,0,[16381, 4327, 1201, 487, 127, 73]⟩ = true := by decide +kernel
  have branch834 : replayAt 45 ⟨171032341697873849606279415993005506560,171061439876953085335879575104571530415,8192,0,[8191, 4327, 1201, 487, 127, 73]⟩ = true := by
    apply replay_of_children (ch := [⟨1598126200824933250721074863038643453296640,1598227032770372676293122870202011808667345,9344,0,[9343, 8191, 4327, 1201, 487, 127]⟩,
      ⟨3171281679761976919399632931342308102635520,3171650156758587155212543202013860745424515,18542,0,[18541, 8191, 4327, 1201, 487]⟩,
      ⟨12685126719047907677598531725369232410542080,12687113811353979480106180446780756696289305,74168,0,[74167, 8191, 4327, 1201, 487]⟩,
      ⟨2665368013019666072264258418834997814231040,2665650417602559928789011418854538158456945,15584,0,[15583, 8191, 4327, 1201, 127, 73]⟩,
      ⟨6573114956132687788068530515443187628113920,6574062195911184022543187950843788485378865,38432,0,[38431, 8191, 4327, 487, 127, 73]⟩,
      ⟨2801851821694569404250069392797416208465920,2802157446624368490887043319787986239728115,16382,0,[16381, 4327, 1201, 487, 127, 73]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch835 (replay_cons branch858 (replay_cons branch859 (replay_cons branch860 (replay_cons branch861 (replay_cons branch862 rfl))))))
  have branch863 : replayAt 45 ⟨195083764749137359707162458867021905920,195119891682379767585535694079112661295,9344,0,[9343, 4327, 1201, 487, 127]⟩ = true := by decide +kernel
  have branch864 : replayAt 45 ⟨387119345674069448168900504314246594560,387211592816333433672633769016464503165,18542,0,[18541, 4327, 1201, 487]⟩ = true := by decide +kernel
  have branch865 : replayAt 45 ⟨325362306276814706086945607767944069120,325436505628440963104506338524543786895,15584,0,[15583, 4327, 1201, 127, 73]⟩ = true := by decide +kernel
  have branch866 : replayAt 45 ⟨802382196793540989754459291435935989760,802595799769403494389352698186276216015,38432,0,[38431, 4327, 487, 127, 73]⟩ = true := by decide +kernel
  have branch833 : replayAt 46 ⟨20877971398666241407016530272583680,20884072747766217230604269943178065,4328,0,[4327, 1201, 487, 127, 73]⟩ = true := by
    apply replay_of_children (ch := [⟨171032341697873849606279415993005506560,171061439876953085335879575104571530415,8192,0,[8191, 4327, 1201, 487, 127, 73]⟩,
      ⟨195083764749137359707162458867021905920,195119891682379767585535694079112661295,9344,0,[9343, 4327, 1201, 487, 127]⟩,
      ⟨387119345674069448168900504314246594560,387211592816333433672633769016464503165,18542,0,[18541, 4327, 1201, 487]⟩,
      ⟨325362306276814706086945607767944069120,325436505628440963104506338524543786895,15584,0,[15583, 4327, 1201, 127, 73]⟩,
      ⟨802382196793540989754459291435935989760,802595799769403494389352698186276216015,38432,0,[38431, 4327, 487, 127, 73]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch834 (replay_cons branch863 (replay_cons branch864 (replay_cons branch865 (replay_cons branch866 rfl)))))
  have branch828 : replayAt 47 ⟨4823930544978336739144299970560,4826455453609017155212449721095,1202,0,[1201, 541, 487, 127, 73]⟩ = true := by
    apply replay_of_children (ch := [⟨39517639024462534567070105358827520,39533496620511459518345175665489145,8192,0,[8191, 1201, 541, 487, 127, 73]⟩,
      ⟨45074807012277578490564338924912640,45093573303069047281149917744190585,9344,0,[9343, 1201, 541, 487, 127]⟩,
      ⟨89445320164988319817213610054123520,89487310565364787074794030278822395,18542,0,[18541, 1201, 541, 487]⟩,
      ⟨75176133612942399742824770741207040,75210655333589314329675604003823385,15584,0,[15583, 1201, 541, 127, 73]⟩,
      ⟨20877971398666241407016530272583680,20884072747766217230604269943178065,4328,0,[4327, 1201, 487, 127, 73]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch829 (replay_cons branch830 (replay_cons branch831 (replay_cons branch832 (replay_cons branch833 rfl)))))
  have branch824 : replayAt 48 ⟨4013253365206602944379617280,4018697296926742011001207095,602,0,[601, 541, 487, 127, 73]⟩ = true := by
    apply replay_of_children (ch := [⟨32876571567772491320357824757760,32917149559126943812110887315145,8192,0,[8191, 601, 541, 487, 127, 73]⟩,
      ⟨37499839444490497912283143864320,37546688845186550608784277888585,9344,0,[9343, 601, 541, 487, 127]⟩,
      ⟨17369360564614177543274983587840,17388903203802012681602223100065,4328,0,[4327, 601, 487, 127, 73]⟩,
      ⟨4823930544978336739144299970560,4826455453609017155212449721095,1202,0,[1201, 541, 487, 127, 73]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch825 (replay_cons branch826 (replay_cons branch827 (replay_cons branch828 rfl))))
  have branch867 : replayAt 48 ⟨6813197573490279417202606080,6827104725727460221684246995,1022,0,[1021, 541, 487, 127, 43]⟩ = true := by decide +kernel
  have branch868 : replayAt 48 ⟨11853097148400897068283985920,11882238097568753000913718815,1778,0,[1777, 541, 487, 73, 43]⟩ = true := by decide +kernel
  have branch869 : replayAt 48 ⟨28852758412980361367566417920,28933283201001684994346461065,4328,0,[4327, 487, 127, 73, 43, 7]⟩ = true := by decide +kernel
  have branch822 : replayAt 49 ⟨6666533829246848744816640,6686684354287424311150095,542,0,[541, 487, 127, 73, 43, 7]⟩ = true := by
    apply replay_of_children (ch := [⟨23892857244020705901422837760,23958390041411841306850790385,3584,0,[3583, 541, 487, 127, 73, 43]⟩,
      ⟨4013253365206602944379617280,4018697296926742011001207095,602,0,[601, 541, 487, 127, 73]⟩,
      ⟨6813197573490279417202606080,6827104725727460221684246995,1022,0,[1021, 541, 487, 127, 43]⟩,
      ⟨11853097148400897068283985920,11882238097568753000913718815,1778,0,[1777, 541, 487, 73, 43]⟩,
      ⟨28852758412980361367566417920,28933283201001684994346461065,4328,0,[4327, 487, 127, 73, 43, 7]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch823 (replay_cons branch824 (replay_cons branch867 (replay_cons branch868 (replay_cons branch869 rfl)))))
  have branch818 : replayAt 50 ⟨12299877913739573329920,12359860174283593920795,488,0,[487, 271, 127, 73, 43, 7]⟩ = true := by
    apply replay_of_children (ch := [⟨7404526504071223144611840,7428275964744439946397795,602,0,[601, 487, 271, 127, 73]⟩,
      ⟨12570475227841843943178240,12619417237943549393131695,1022,0,[1021, 487, 271, 127, 43]⟩,
      ⟨21869182930628961380597760,21963471529701946397252715,1778,0,[1777, 487, 271, 73, 43]⟩,
      ⟨6666533829246848744816640,6686684354287424311150095,542,0,[541, 487, 127, 73, 43, 7]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch819 (replay_cons branch820 (replay_cons branch821 (replay_cons branch822 rfl))))
  have branch870 : replayAt 50 ⟨49199511654958293319680,49515579466175137042035,1952,0,[1951, 271, 127, 73, 43, 7]⟩ = true := by decide +kernel
  have branch871 : replayAt 50 ⟨21524786349044253327360,21648789997256479701105,854,0,[853, 271, 127, 73, 43]⟩ = true := by decide +kernel
  have branch872 : replayAt 50 ⟨25759170548856237588480,25912561063539115796985,1022,0,[1021, 271, 127, 61, 43]⟩ = true := by decide +kernel
  have branch873 : replayAt 50 ⟨44813899448010166763520,45099530861810978228445,1778,0,[1777, 271, 73, 61, 43]⟩ = true := by decide +kernel
  have branch874 : replayAt 50 ⟨13660929977964853985280,13730358017017298380185,542,0,[541, 127, 73, 61, 43, 7]⟩ = true := by decide +kernel
  have branch816 : replayAt 51 ⟨25204667856023715840,25379589680253786285,272,0,[271, 127, 73, 61, 43, 7]⟩ = true := by
    apply replay_of_children (ch := [⟨15173210049326276935680,15253133397832525557285,602,0,[601, 271, 127, 73, 61]⟩,
      ⟨12299877913739573329920,12359860174283593920795,488,0,[487, 271, 127, 73, 43, 7]⟩,
      ⟨49199511654958293319680,49515579466175137042035,1952,0,[1951, 271, 127, 73, 43, 7]⟩,
      ⟨21524786349044253327360,21648789997256479701105,854,0,[853, 271, 127, 73, 43]⟩,
      ⟨25759170548856237588480,25912561063539115796985,1022,0,[1021, 271, 127, 61, 43]⟩,
      ⟨44813899448010166763520,45099530861810978228445,1778,0,[1777, 271, 73, 61, 43]⟩,
      ⟨13660929977964853985280,13730358017017298380185,542,0,[541, 127, 73, 61, 43, 7]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch817 (replay_cons branch818 (replay_cons branch870 (replay_cons branch871 (replay_cons branch872 (replay_cons branch873 (replay_cons branch874 rfl)))))))
  have branch875 : replayAt 51 ⟨100818671424094863360,101799313588324227645,1088,0,[1087, 127, 73, 61, 43, 7]⟩ = true := by decide +kernel
  have branch876 : replayAt 51 ⟨55783860475464253440,56284625084252861835,602,0,[601, 127, 73, 61, 17]⟩ = true := by decide +kernel
  have branch877 : replayAt 51 ⟨45220139388748431360,45608340126507726645,488,0,[487, 127, 73, 43, 17, 7]⟩ = true := by decide +kernel
  have branch878 : replayAt 51 ⟨79135243930309754880,79884833938215792255,854,0,[853, 127, 73, 43, 17]⟩ = true := by decide +kernel
  have branch879 : replayAt 51 ⟨94702832900206755840,95618306507524412535,1022,0,[1021, 127, 61, 43, 17]⟩ = true := by decide +kernel
  have branch98 : replayAt 52 ⟨92664220058910720,93651622436360835,128,0,[127, 73, 61, 43, 17, 7]⟩ = true := by
    apply replay_of_children (ch := [⟨20756785293196001280,20884311803308466205,224,0,[223, 127, 73, 61, 43, 17]⟩,
      ⟨25204667856023715840,25379589680253786285,272,0,[271, 127, 73, 61, 43, 7]⟩,
      ⟨100818671424094863360,101799313588324227645,1088,0,[1087, 127, 73, 61, 43, 7]⟩,
      ⟨55783860475464253440,56284625084252861835,602,0,[601, 127, 73, 61, 17]⟩,
      ⟨45220139388748431360,45608340126507726645,488,0,[487, 127, 73, 43, 17, 7]⟩,
      ⟨79135243930309754880,79884833938215792255,854,0,[853, 127, 73, 43, 17]⟩,
      ⟨94702832900206755840,95618306507524412535,1022,0,[1021, 127, 61, 43, 17]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch99 (replay_cons branch816 (replay_cons branch875 (replay_cons branch876 (replay_cons branch877 (replay_cons branch878 (replay_cons branch879 rfl)))))))
  have branch880 : replayAt 52 ⟨162162385103093760,164443400026050915,224,0,[223, 73, 61, 43, 17]⟩ = true := by decide +kernel
  have branch881 : replayAt 52 ⟨196911467625185280,199839288820895955,272,0,[271, 73, 61, 43, 7]⟩ = true := by decide +kernel
  have branch882 : replayAt 52 ⟨435811409964564480,443186024285455605,602,0,[601, 73, 61, 17]⟩ = true := by decide +kernel
  have branch883 : replayAt 52 ⟨353282338974597120,359120788397698635,488,0,[487, 73, 43, 17, 7]⟩ = true := by decide +kernel
  have branch97 : replayAt 53 ⟨723939219210240,737414349892605,74,0,[73, 61, 43, 17, 7]⟩ = true := by
    apply replay_of_children (ch := [⟨92664220058910720,93651622436360835,128,0,[127, 73, 61, 43, 17, 7]⟩,
      ⟨162162385103093760,164443400026050915,224,0,[223, 73, 61, 43, 17]⟩,
      ⟨196911467625185280,199839288820895955,272,0,[271, 73, 61, 43, 7]⟩,
      ⟨435811409964564480,443186024285455605,602,0,[601, 73, 61, 17]⟩,
      ⟨353282338974597120,359120788397698635,488,0,[487, 73, 43, 17, 7]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch98 (replay_cons branch880 (replay_cons branch881 (replay_cons branch882 (replay_cons branch883 rfl)))))
  have branch18 : replayAt 54 ⟨9782962421760,10101566436885,62,0,[61, 43, 37, 17, 7]⟩ = true := by
    apply replay_of_children (ch := [⟨1252219189985280,1282898937484395,128,0,[127, 61, 43, 37, 17, 7]⟩,
      ⟨2191383582474240,2252649315425355,224,0,[223, 61, 43, 37, 17]⟩,
      ⟨665241444679680,676804951271295,68,0,[67, 61, 43, 37, 7]⟩,
      ⟨2660965778718720,2737524504395835,272,0,[271, 61, 43, 37, 7]⟩,
      ⟨723939219210240,737414349892605,74,0,[73, 61, 43, 17, 7]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch19 (replay_cons branch20 (replay_cons branch21 (replay_cons branch96 (replay_cons branch97 rfl)))))
  have branch884 : replayAt 54 ⟨11676439019520,12088759834305,74,0,[73, 43, 31, 17, 7]⟩ = true := by decide +kernel
  have branch13 : replayAt 55 ⟨157789716480,165599449785,44,0,[43, 37, 31, 17, 7]⟩ = true := by
    apply replay_of_children (ch := [⟨20197083709440,21031130122695,128,0,[127, 43, 37, 31, 17, 7]⟩,
      ⟨35344896491520,36928677302055,224,0,[223, 43, 37, 31, 17]⟩,
      ⟨10729700720640,11095163135595,68,0,[67, 43, 37, 31, 7]⟩,
      ⟨42918802882560,44877450891735,272,0,[271, 43, 37, 31, 7]⟩,
      ⟨9782962421760,10101566436885,62,0,[61, 43, 37, 17, 7]⟩,
      ⟨11676439019520,12088759834305,74,0,[73, 43, 31, 17, 7]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch14 (replay_cons branch15 (replay_cons branch16 (replay_cons branch17 (replay_cons branch18 (replay_cons branch884 rfl))))))
  have branch885 : replayAt 55 ⟨243856834560,258027049665,68,0,[67, 37, 31, 7, 11]⟩ = true := by decide +kernel
  have branch886 : replayAt 55 ⟨222340055040,234920149695,62,0,[61, 37, 17, 7, 11]⟩ = true := by decide +kernel
  have branch887 : replayAt 55 ⟨265373614080,281133949635,74,0,[73, 31, 17, 7, 11]⟩ = true := by decide +kernel
  have branch11 : replayAt 56 ⟨3586129920,3851149995,38,0,[37, 31, 17, 7, 11]⟩ = true := by
    apply replay_of_children (ch := [⟨459024629760,489096049365,128,0,[127, 37, 31, 17, 7, 11]⟩,
      ⟨157789716480,165599449785,44,0,[43, 37, 31, 17, 7]⟩,
      ⟨243856834560,258027049665,68,0,[67, 37, 31, 7, 11]⟩,
      ⟨222340055040,234920149695,62,0,[61, 37, 17, 7, 11]⟩,
      ⟨265373614080,281133949635,74,0,[73, 31, 17, 7, 11]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch12 (replay_cons branch13 (replay_cons branch885 (replay_cons branch886 (replay_cons branch887 rfl)))))
  have branch888 : replayAt 56 ⟨5851054080,6349193235,62,0,[61, 19, 17, 7, 11]⟩ = true := by decide +kernel
  have branch7 : replayAt 57 ⟨94371840,104085135,32,0,[31, 19, 17, 7, 11]⟩ = true := by
    apply replay_of_children (ch := [⟨12079595520,13218812145,128,0,[127, 31, 19, 17, 7, 11]⟩,
      ⟨4152360960,4475660805,44,0,[43, 31, 19, 17, 7]⟩,
      ⟨6417285120,6973704045,68,0,[67, 31, 19, 7, 11]⟩,
      ⟨3586129920,3851149995,38,0,[37, 31, 17, 7, 11]⟩,
      ⟨5851054080,6349193235,62,0,[61, 19, 17, 7, 11]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch8 (replay_cons branch9 (replay_cons branch10 (replay_cons branch11 (replay_cons branch888 rfl)))))
  have branch889 : replayAt 57 ⟨129761280,144376155,44,0,[43, 19, 17, 7]⟩ = true := by decide +kernel
  have branch890 : replayAt 57 ⟨200540160,224958195,68,0,[67, 19, 7, 11]⟩ = true := by decide +kernel
  have branch891 : replayAt 57 ⟨112066560,124230645,38,0,[37, 17, 7, 11]⟩ = true := by decide +kernel
  have branch6 : replayAt 58 ⟨2949120,3357585,20,0,[19, 17, 7, 11]⟩ = true := by
    apply replay_of_children (ch := [⟨94371840,104085135,32,0,[31, 19, 17, 7, 11]⟩,
      ⟨129761280,144376155,44,0,[43, 19, 17, 7]⟩,
      ⟨200540160,224958195,68,0,[67, 19, 7, 11]⟩,
      ⟨112066560,124230645,38,0,[37, 17, 7, 11]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch7 (replay_cons branch889 (replay_cons branch890 (replay_cons branch891 rfl))))
  have branch892 : replayAt 58 ⟨10027008,11839905,68,0,[67, 5, 7, 11]⟩ = true := by decide +kernel
  have branch3 : replayAt 59 ⟨147456,176715,18,0,[17, 5, 7, 11]⟩ = true := by
    apply replay_of_children (ch := [⟨4718592,5478165,32,0,[31, 17, 5, 7, 11]⟩,
      ⟨6488064,7598745,44,0,[43, 17, 5, 7]⟩,
      ⟨2949120,3357585,20,0,[19, 17, 7, 11]⟩,
      ⟨10027008,11839905,68,0,[67, 5, 7, 11]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch4 (replay_cons branch5 (replay_cons branch6 (replay_cons branch892 rfl))))
  have branch893 : replayAt 59 ⟨360448,446985,44,2,[43, 5, 7]⟩ = true := by decide +kernel
  have branch894 : replayAt 59 ⟨344064,426195,42,1,[41, 5, 11]⟩ = true := by decide +kernel
  have branch897 : replayAt 57 ⟨251658240,287764785,48,1,[47, 31, 19, 7, 11]⟩ = true := by decide +kernel
  have branch898 : replayAt 57 ⟨377487360,434708505,72,0,[71, 31, 19, 7, 11]⟩ = true := by decide +kernel
  have branch899 : replayAt 57 ⟨230686720,263274165,44,2,[43, 31, 19, 7]⟩ = true := by decide +kernel
  have branch900 : replayAt 57 ⟨220200960,251028855,42,1,[41, 31, 19, 11]⟩ = true := by decide +kernel
  have branch901 : replayAt 57 ⟨440401920,508180365,84,1,[83, 31, 19, 11]⟩ = true := by decide +kernel
  have branch903 : replayAt 56 ⟨25501368320,28770355845,128,2,[127, 37, 31, 7, 11]⟩ = true := by decide +kernel
  have branch904 : replayAt 56 ⟨9563013120,10647297045,48,1,[47, 37, 31, 7, 11]⟩ = true := by decide +kernel
  have branch905 : replayAt 56 ⟨14344519680,16084214685,72,0,[71, 37, 31, 7, 11]⟩ = true := by decide +kernel
  have branch907 : replayAt 55 ⟨1122060206080,1237125301335,128,2,[127, 43, 37, 31, 7]⟩ = true := by decide +kernel
  have branch908 : replayAt 55 ⟨420772577280,457833772935,48,1,[47, 43, 37, 31, 7]⟩ = true := by decide +kernel
  have branch909 : replayAt 55 ⟨631158865920,691621231455,72,0,[71, 43, 37, 31, 7]⟩ = true := by decide +kernel
  have branch910 : replayAt 55 ⟨736352010240,808514960715,84,1,[83, 43, 37, 31]⟩ = true := by decide +kernel
  have branch911 : replayAt 55 ⟨543497912320,594209790405,62,2,[61, 43, 37, 7]⟩ = true := by decide +kernel
  have branch912 : replayAt 55 ⟨648691056640,711103519665,74,2,[73, 43, 31, 7]⟩ = true := by decide +kernel
  have branch906 : replayAt 56 ⟨8766095360,9741144105,44,2,[43, 37, 31, 7]⟩ = true := by
    apply replay_of_children (ch := [⟨1122060206080,1237125301335,128,2,[127, 43, 37, 31, 7]⟩,
      ⟨420772577280,457833772935,48,1,[47, 43, 37, 31, 7]⟩,
      ⟨631158865920,691621231455,72,0,[71, 43, 37, 31, 7]⟩,
      ⟨736352010240,808514960715,84,1,[83, 43, 37, 31]⟩,
      ⟨543497912320,594209790405,62,2,[61, 43, 37, 7]⟩,
      ⟨648691056640,711103519665,74,2,[73, 43, 31, 7]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch907 (replay_cons branch908 (replay_cons branch909 (replay_cons branch910 (replay_cons branch911 (replay_cons branch912 rfl))))))
  have branch913 : replayAt 56 ⟨26298286080,29676508785,132,1,[131, 37, 31, 7]⟩ = true := by decide +kernel
  have branch914 : replayAt 56 ⟨8367636480,9288067635,42,1,[41, 37, 31, 11]⟩ = true := by decide +kernel
  have branch915 : replayAt 56 ⟨16735272960,18802673505,84,1,[83, 37, 31, 11]⟩ = true := by decide +kernel
  have branch916 : replayAt 56 ⟨12352225280,13818832335,62,2,[61, 37, 7, 11]⟩ = true := by decide +kernel
  have branch917 : replayAt 56 ⟨14742978560,16537291155,74,2,[73, 31, 7, 11]⟩ = true := by decide +kernel
  have branch902 : replayAt 57 ⟨199229440,226538235,38,2,[37, 31, 7, 11]⟩ = true := by
    apply replay_of_children (ch := [⟨25501368320,28770355845,128,2,[127, 37, 31, 7, 11]⟩,
      ⟨9563013120,10647297045,48,1,[47, 37, 31, 7, 11]⟩,
      ⟨14344519680,16084214685,72,0,[71, 37, 31, 7, 11]⟩,
      ⟨8766095360,9741144105,44,2,[43, 37, 31, 7]⟩,
      ⟨26298286080,29676508785,132,1,[131, 37, 31, 7]⟩,
      ⟨8367636480,9288067635,42,1,[41, 37, 31, 11]⟩,
      ⟨16735272960,18802673505,84,1,[83, 37, 31, 11]⟩,
      ⟨12352225280,13818832335,62,2,[61, 37, 7, 11]⟩,
      ⟨14742978560,16537291155,74,2,[73, 31, 7, 11]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch903 (replay_cons branch904 (replay_cons branch905 (replay_cons branch906 (replay_cons branch913 (replay_cons branch914 (replay_cons branch915 (replay_cons branch916 (replay_cons branch917 rfl)))))))))
  have branch918 : replayAt 57 ⟨325058560,373481955,62,2,[61, 19, 7, 11]⟩ = true := by decide +kernel
  have branch896 : replayAt 58 ⟨5242880,6122655,32,2,[31, 19, 7, 11]⟩ = true := by
    apply replay_of_children (ch := [⟨251658240,287764785,48,1,[47, 31, 19, 7, 11]⟩,
      ⟨377487360,434708505,72,0,[71, 31, 19, 7, 11]⟩,
      ⟨230686720,263274165,44,2,[43, 31, 19, 7]⟩,
      ⟨220200960,251028855,42,1,[41, 31, 19, 11]⟩,
      ⟨440401920,508180365,84,1,[83, 31, 19, 11]⟩,
      ⟨199229440,226538235,38,2,[37, 31, 7, 11]⟩,
      ⟨325058560,373481955,62,2,[61, 19, 7, 11]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch897 (replay_cons branch898 (replay_cons branch899 (replay_cons branch900 (replay_cons branch901 (replay_cons branch902 (replay_cons branch918 rfl)))))))
  have branch919 : replayAt 58 ⟨7864320,9282735,48,1,[47, 19, 7, 11]⟩ = true := by decide +kernel
  have branch920 : replayAt 58 ⟨11796480,14022855,72,0,[71, 19, 7, 11]⟩ = true := by decide +kernel
  have branch921 : replayAt 58 ⟨7208960,8492715,44,2,[43, 19, 7]⟩ = true := by decide +kernel
  have branch922 : replayAt 58 ⟨6881280,8097705,42,1,[41, 19, 11]⟩ = true := by decide +kernel
  have branch923 : replayAt 58 ⟨6225920,7307685,38,2,[37, 7, 11]⟩ = true := by decide +kernel
  have branch895 : replayAt 59 ⟨163840,197505,20,2,[19, 7, 11]⟩ = true := by
    apply replay_of_children (ch := [⟨5242880,6122655,32,2,[31, 19, 7, 11]⟩,
      ⟨7864320,9282735,48,1,[47, 19, 7, 11]⟩,
      ⟨11796480,14022855,72,0,[71, 19, 7, 11]⟩,
      ⟨7208960,8492715,44,2,[43, 19, 7]⟩,
      ⟨6881280,8097705,42,1,[41, 19, 11]⟩,
      ⟨6225920,7307685,38,2,[37, 7, 11]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch896 (replay_cons branch919 (replay_cons branch920 (replay_cons branch921 (replay_cons branch922 (replay_cons branch923 rfl))))))
  have branch924 : replayAt 59 ⟨245760,301455,30,1,[29, 7, 11]⟩ = true := by decide +kernel
  have branch925 : replayAt 59 ⟨491520,613305,60,1,[59, 7, 11]⟩ = true := by decide +kernel
  have branch0 : replayAt 60 ⟨8192,10395,17,2,[5, 7, 11]⟩ = true := by
    apply replay_of_children (ch := [⟨262144,322245,32,2,[31, 5, 7, 11]⟩,
      ⟨393216,488565,48,1,[47, 5, 7, 11]⟩,
      ⟨147456,176715,18,0,[17, 5, 7, 11]⟩,
      ⟨360448,446985,44,2,[43, 5, 7]⟩,
      ⟨344064,426195,42,1,[41, 5, 11]⟩,
      ⟨163840,197505,20,2,[19, 7, 11]⟩,
      ⟨245760,301455,30,1,[29, 7, 11]⟩,
      ⟨491520,613305,60,1,[59, 7, 11]⟩]) (by decide +kernel) (by decide +kernel)
    exact (replay_cons branch1 (replay_cons branch2 (replay_cons branch3 (replay_cons branch893 (replay_cons branch894 (replay_cons branch895 (replay_cons branch924 (replay_cons branch925 rfl))))))))
  exact branch0

end OMA.SupportGap2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1.H2 := by
  classical
  intro P hP budget labels no23 no137 no547 has5 has7 has11 no13 sub
  have hp : ∀ p ∈ P, p.Prime ∧ 3 < p := fun p h => ⟨(hP p h).1, (hP p h).2.1⟩
  let X : Finset ℕ := {5, 7, 11}
  have hx : X ⊆ P := by simpa [X, Finset.insert_subset_iff] using And.intro has5 (And.intro has7 has11)
  have hpref : ∀ p ∈ X, p < 17 := by decide
  have hres : ∀ r ∈ P \ X, 17 ≤ r := by
    intro r hr
    obtain ⟨hrP, hrX⟩ := Finset.mem_sdiff.mp hr
    have rp := (hP r hrP).1
    have gt := (hP r hrP).2.1
    have neq13 : r ≠ 13 := fun e => no13 (e ▸ hrP)
    by_contra! lt
    interval_cases r <;> first | contradiction | exact hrX (by decide) | exact absurd rp (by decide)
  have hb : 2 = 4 - OMA.SupportGap2.ternary X := by
    have h2 := Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2)
    have h6 : (6 : ℕ).factorization 3 = 1 := by
      rw [show (6 : ℕ) = 2 * 3 by decide, Nat.factorization_mul (by decide) (by decide)]
      simp [h2, Nat.Prime.factorization_self Nat.prime_three]
    have h12 : (12 : ℕ).factorization 3 = 1 := by
      rw [show (12 : ℕ) = 2 * 6 by decide, Nat.factorization_mul (by decide) (by decide)]
      simp [h2, h6]
    have h8 := Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 8)
    have h14 := Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 14)
    norm_num [OMA.SupportGap2.ternary, OMA.SupportGap2.cost, X, h6, h8, h12, h14]
  have hls : ([5, 7, 11] : List ℕ).toFinset = OMA.SupportGap2.free X := by
    unfold OMA.SupportGap2.free
    refine Finset.ext fun r => ?_
    simp only [X, Finset.mem_filter, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
      Finset.mem_singleton, Finset.notMem_empty, or_false]
    constructor
    · intro h
      refine ⟨by tauto, fun p hp => ?_⟩
      rcases h with rfl | rfl | rfl <;> rcases hp with rfl | rfl | rfl <;> decide
    · rintro ⟨hr, hd⟩
      rcases hr with rfl | rfl | rfl <;> first | decide | exact False.elim (hd 13 (by decide) (by decide))
  have split : OMA.SupportGap2.abundance P = OMA.SupportGap2.abundance X * OMA.SupportGap2.abundance (P \ X) := by
    unfold OMA.SupportGap2.abundance
    rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hx]
  have value : OMA.SupportGap2.abundance X = (576 : ℚ) / 385 := by norm_num [OMA.SupportGap2.abundance, X]
  change (128 : ℚ) * OMA.SupportGap2.abundance P < 243 at sub
  rw [split, value] at sub
  have gap := OMA.SupportGap2.linear_replay_sound (fun p h => (hP p h).2.2) hp budget labels no23 no137 no547
    60 8192 10395 17 2 [5, 7, 11] X hx hpref hres (by decide) (by decide) hb hls (by decide) OMA.SupportGap2.checked (by push_cast; linarith)
  unfold OMA.SupportGap2.strictGap OMA.SupportGap2.D at gap
  change (2 ^ 80 + 1 : ℚ) * 128 * OMA.SupportGap2.abundance P < 2 ^ 80 * 243
  rw [split, value]
  push_cast at gap
  linarith
