import OMAReductions.R_oeis_a257918_R1
import Mathlib

-- Reduction oeis-a257918.R1.H2.R1 of step oeis-a257918.R1.H2
-- Credit: @Aranduil

/-!
# A257918: gaps near the least unused positive integer

Let x be the current term and b the least unvisited positive integer.
If x ≤ b+B, then every possible downward step has magnitude at most B.
If x+h is unvisited and the positive step h is still missing after the
next step, that step must therefore belong to [-B,-1] or [1,h-1].
By injectivity, B+h visits of this kind already certify h. This finite
criterion needs no estimate on the negative differences.

For growing B we instead split the question into two independent
estimates about the trajectory: long gaps above low terms and the
length of the initial interval of negative differences already used.
-/

namespace OMA.R_oeis_a257918_R1_H2_R1
open OMA.S_oeis_a257918
open OMA.R_oeis_a257918_R1 (exists_pos_notMem d_add_two d_one injOn_d terms_succ)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a940323db2da627117089ffd0895be86517d379/proofs/oeis-a257918.R1.H1.lean (via LTS Wiki)
-- next_cases by @lastguru-net, using the parent lemma by @hafidh561.

private theorem next_cases (A D : List ℤ) :
    let a := A.getLastD 0
    let h := nextH A D
    (1 - a ≤ h ∧ h < 0 ∧ h ∉ D ∧ a + h ∉ A ∧
      ∀ t, 1 - a ≤ t → t < 0 → t ∉ D → a + t ∉ A → t ≤ h) ∨
    (0 < h ∧ h ∉ D ∧ a + h ∉ A ∧
      (∀ t, 1 - a ≤ t → t < 0 → t ∉ D → a + t ∉ A → False) ∧
      ∀ t, 0 < t → t ∉ D → a + t ∉ A → h ≤ t) := by
  classical
  let a := A.getLastD 0
  let B : Set ℕ := {m | 1 ≤ m ∧ (m : ℤ) ≤ a - 1 ∧ -(m : ℤ) ∉ D ∧ a - m ∉ A}
  let F : Set ℕ := {m | 1 ≤ m ∧ (m : ℤ) ∉ D ∧ a + m ∉ A}
  have toB (t : ℤ) (hlo : 1 - a ≤ t) (hneg : t < 0) (hd : t ∉ D)
      (ha : a + t ∉ A) : (-t).toNat ∈ B := by
    have hc : ((-t).toNat : ℤ) = -t := Int.toNat_of_nonneg (by omega)
    change 1 ≤ (-t).toNat ∧ ((-t).toNat : ℤ) ≤ a - 1 ∧
      -((-t).toNat : ℤ) ∉ D ∧ a - ((-t).toNat : ℤ) ∉ A
    refine ⟨by omega, by omega, ?_, ?_⟩
    · simpa only [hc, neg_neg] using hd
    · simpa only [hc, sub_neg_eq_add] using ha
  change (1 - a ≤ nextH A D ∧ _ ∧ _ ∧ _ ∧ _) ∨ _
  have hn : nextH A D =
      if B.Nonempty then -(↑(sInf B) : ℤ) else (↑(sInf F) : ℤ) := rfl
  by_cases hb : B.Nonempty
  · rw [hn, if_pos hb]
    have hm := Nat.sInf_mem hb
    change 1 ≤ sInf B ∧ (↑(sInf B : ℕ) : ℤ) ≤ a - 1 ∧
      -(↑(sInf B : ℕ) : ℤ) ∉ D ∧ a - (↑(sInf B : ℕ) : ℤ) ∉ A at hm
    refine Or.inl ⟨by omega, by omega, hm.2.2.1, ?_, ?_⟩
    · simpa only [sub_eq_add_neg] using hm.2.2.2
    · intro t ht1 ht2 ht3 ht4
      have h := Nat.sInf_le (toB t ht1 ht2 ht3 ht4)
      have ht : ((-t).toNat : ℤ) = -t := Int.toNat_of_nonneg (by omega)
      omega
  · rw [hn, if_neg hb]
    have hf : F.Nonempty := exists_pos_notMem A D
    have hm := Nat.sInf_mem hf
    change 1 ≤ sInf F ∧ (↑(sInf F : ℕ) : ℤ) ∉ D ∧ a + (↑(sInf F : ℕ) : ℤ) ∉ A at hm
    refine Or.inr ⟨by omega, hm.2.1, hm.2.2, ?_, ?_⟩
    · intro t ht1 ht2 ht3 ht4
      exact hb ⟨_, toB t ht1 ht2 ht3 ht4⟩
    · intro t ht htd hta
      have hc : (t.toNat : ℤ) = t := Int.toNat_of_nonneg (by omega)
      have htF : t.toNat ∈ F := by
        change 1 ≤ t.toNat ∧ (t.toNat : ℤ) ∉ D ∧ a + (t.toNat : ℤ) ∉ A
        exact ⟨by omega, hc ▸ htd, hc ▸ hta⟩
      have h := Nat.sInf_le htF
      omega


private theorem past_d {k : ℕ} {t : ℤ} (h : t ∈ (terms k).2) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ k+1 ∧ d i = t := by
  induction k with
  | zero =>
    simp [terms] at h
    exact ⟨1, le_rfl, le_rfl, d_one.trans h.symm⟩
  | succ k ih =>
    rw [terms_succ, List.mem_append, List.mem_singleton] at h
    rcases h with h|h
    · obtain ⟨i,hi,hk,he⟩ := ih h
      exact ⟨i,hi,by omega,he⟩
    · exact ⟨k+2,by omega,le_rfl,(d_add_two k).trans h.symm⟩

private theorem trap {k B : ℕ} {h : ℤ} (hh : 0 < h)
    (miss : ∀ i : ℕ, 1 ≤ i → i ≤ k+2 → d i ≠ h)
    (low : ∀ y : ℤ, 1 ≤ y → y + B < (terms k).1.getLastD 0 → y ∈ (terms k).1)
    (gap : (terms k).1.getLastD 0 + h ∉ (terms k).1) :
    (-(B:ℤ) ≤ d (k+2) ∧ d (k+2) < 0 ∧ d (k+2) ∉ (terms k).2) ∨
    (0 < d (k+2) ∧ d (k+2) < h) := by
  have hn : h ∉ (terms k).2 := by
    intro ht
    obtain ⟨i,hi,hk,he⟩ := past_d ht
    exact miss i hi (by omega) he
  have hne := miss (k+2) (by omega) le_rfl
  rw [d_add_two] at hne ⊢
  rcases next_cases (terms k).1 (terms k).2 with ⟨hl,hu,hd,hx,_⟩|⟨hp,_,_,_,opt⟩
  · left
    refine ⟨?_, hu, hd⟩
    by_contra! hbad
    exact hx (low _ (by omega) (by omega))
  · exact Or.inr ⟨hp,lt_of_le_of_ne (opt h hh hn gap) hne⟩

/-- A finite certificate, with no asymptotic hypothesis: the same
positive difference cannot survive B+h such opportunities. -/
theorem finite_certificate (B N : ℕ) (h : ℤ) (hh : 0 < h) (T : Finset ℕ)
    (size : B + h.toNat ≤ T.card) (time : ∀ k ∈ T, k+2 ≤ N)
    (low : ∀ k ∈ T, ∀ y : ℤ, 1 ≤ y → y + B < (terms k).1.getLastD 0 → y ∈ (terms k).1)
    (gap : ∀ k ∈ T, (terms k).1.getLastD 0 + h ∉ (terms k).1) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ N ∧ d i = h := by
  by_contra! miss
  let f (k : ℕ) := d (k+2)
  let S := Finset.Icc (-(B:ℤ)) (-1) ∪ Finset.Icc (1:ℤ) (h-1)
  have he : T.card ≤ S.card := by
    apply Finset.card_le_card_of_injOn f
    · intro k hk
      have ht := time k hk
      rcases trap hh (fun i hi hi' => miss i hi (by omega)) (low k hk) (gap k hk) with ha|ha
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_Icc.mpr ⟨ha.1,by dsimp [f]; omega⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_Icc.mpr (by dsimp [f]; omega)))
    · intro i _ j _ hij
      have := injOn_d (show i+2 ∈ {n : ℕ | 1 ≤ n} from by change 1 ≤ i+2; omega)
        (show j+2 ∈ {n : ℕ | 1 ≤ n} from by change 1 ≤ j+2; omega) hij
      omega
  have hu := Finset.card_union_le (Finset.Icc (-(B:ℤ)) (-1)) (Finset.Icc (1:ℤ) (h-1))
  change S.card ≤ _ at hu
  rw [Int.card_Icc, Int.card_Icc] at hu
  omega

/-- Arbitrarily long unvisited intervals immediately above a current term
that is within a quarter of the history length of the lowest hole. -/
def H1 : Prop :=
  ∀ L : ℕ, ∃ k ≥ L,
    let A := (terms k).1
    let x := A.getLastD 0
    (∀ y : ℤ, 1 ≤ y → y + ((k+1)/4 : ℕ) < x → y ∈ A) ∧
    ∀ j : ℤ, 1 ≤ j → j ≤ L → x+j ∉ A

/-- Eventually the negative differences used include the initial
interval of magnitudes through a quarter of the history length. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ k ≥ K, ∀ t : ℤ, -(((k+1)/4 : ℕ) : ℤ) ≤ t → t < 0 → t ∈ (terms k).2

theorem main : H1 → H2 → OMA.R_oeis_a257918_R1.H2 := by
  intro gaps neg h hh
  change 0 < h at hh
  change ∃ i : ℕ, 1 ≤ i ∧ d i = h
  by_contra! miss
  obtain ⟨K,hK⟩ := neg
  have hi : Function.Injective (fun i : ℕ => d (i+2)) := by
    intro i j hij
    have := injOn_d (show i+2 ∈ {n : ℕ | 1 ≤ n} from by change 1 ≤ i+2; omega)
      (show j+2 ∈ {n : ℕ | 1 ≤ n} from by change 1 ≤ j+2; omega) hij
    omega
  have hf : ((fun i : ℕ => d (i+2)) ⁻¹' Set.Icc (1:ℤ) h).Finite :=
    Set.Finite.preimage hi.injOn (Set.finite_Icc ..)
  obtain ⟨M,hM⟩ := hf.bddAbove
  obtain ⟨k,hk,low,gap⟩ := gaps (K + M + h.toNat + 1)
  rcases trap hh (fun i hi _ => miss i hi) low (gap h hh (by omega)) with ha|ha
  · exact ha.2.2 (hK k (by omega) _ ha.1 ha.2.1)
  · have hb : k ≤ M := hM (show k ∈ (fun i : ℕ => d (i+2)) ⁻¹' Set.Icc (1:ℤ) h
        from ⟨ha.1,ha.2.le⟩)
    omega

end OMA.R_oeis_a257918_R1_H2_R1

