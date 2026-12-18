import OMAReductions.R_mo_66311_R2

/- Credit: @bigdegenenergy. -/

open OMA.S_mo_66311 (schurCharacter symmetricPowerCharacter)

namespace OMA.QuadraticSchur

private def p2 : Nat.Partition 2 := ⟨{2}, by simp, by simp⟩
private def p11 : Nat.Partition 2 := ⟨{1,1}, by simp, by decide⟩
private def p1 : Nat.Partition 1 := ⟨{1}, by simp, by simp⟩
private def p0 : Nat.Partition 0 := ⟨0, by simp, by simp⟩

private abbrev h {n : ℕ} (σ : Equiv.Perm (Fin n)) (d : ℤ) :=
  symmetricPowerCharacter σ d

private def jt {n : ℕ} (σ : Equiv.Perm (Fin n)) (rows : List ℕ) : ℤ :=
  (Matrix.of fun (i j : Fin rows.length) => h σ ((rows.get i : ℤ) - i.val + j.val)).det

private lemma c0 {n : ℕ} (σ : Equiv.Perm (Fin n)) : schurCharacter p0 σ = 1 := by
  change jt σ ((0 : Multiset ℕ).sort (· ≥ ·)) = 1
  rw [Multiset.sort_zero]
  exact Matrix.det_fin_zero

private lemma c1 {n : ℕ} (σ : Equiv.Perm (Fin n)) : schurCharacter p1 σ = h σ 1 := by
  change jt σ (({1} : Multiset ℕ).sort (· ≥ ·)) = _
  rw [Multiset.sort_singleton]
  exact Matrix.det_fin_one _

private lemma c2 {n : ℕ} (σ : Equiv.Perm (Fin n)) : schurCharacter p2 σ = h σ 2 := by
  change jt σ (({2} : Multiset ℕ).sort (· ≥ ·)) = _
  rw [Multiset.sort_singleton]
  exact Matrix.det_fin_one _

private lemma c11 {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    schurCharacter p11 σ = h σ 1 * h σ 1 - h σ 2 * h σ 0 := by
  have hs : p11.parts.sort (· ≥ ·) = [1,1] := by
    change ((1 ::ₘ ({1} : Multiset ℕ)).sort (· ≥ ·)) = _
    rw [Multiset.sort_cons, Multiset.sort_singleton]
    simp
  change jt σ (p11.parts.sort (· ≥ ·)) = _
  rw [hs]
  exact Matrix.det_fin_two _

private def fourCycle : Equiv.Perm (Fin 4) :=
  Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3
private def twoSwaps : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3

private lemma e4 :
    (h (Equiv.refl (Fin 4)) 1 = 4 ∧ h (Equiv.refl (Fin 4)) 2 = 10 ∧
      h (Equiv.refl (Fin 4)) 0 = 1) ∧
    (h (Equiv.swap (0 : Fin 4) 1) 1 = 2 ∧ h (Equiv.swap (0 : Fin 4) 1) 2 = 4 ∧
      h (Equiv.swap (0 : Fin 4) 1) 0 = 1) ∧
    (h fourCycle 1 = 0 ∧ h fourCycle 2 = 0 ∧ h fourCycle 0 = 1) ∧
    (h twoSwaps 1 = 0 ∧ h twoSwaps 2 = 2 ∧ h twoSwaps 0 = 1) := by decide

private lemma e2 :
    (h (Equiv.refl (Fin 2)) 1 = 2 ∧ h (Equiv.refl (Fin 2)) 2 = 3 ∧
      h (Equiv.refl (Fin 2)) 0 = 1) ∧
    (h (Equiv.swap (0 : Fin 2) 1) 1 = 0 ∧ h (Equiv.swap (0 : Fin 2) 1) 2 = 1 ∧
      h (Equiv.swap (0 : Fin 2) 1) 0 = 1) := by decide

private lemma low0 : ∀ σ : Equiv.Perm (Fin 0), h σ 2 = 0 ∧ h σ 1 * h σ 1 - h σ 2 * h σ 0 = 0 := by decide
private lemma low1 : ∀ σ : Equiv.Perm (Fin 1), h σ 2 = h σ 1 ∧ h σ 1 * h σ 1 - h σ 2 * h σ 0 = 0 := by decide
private lemma low2 : ∀ σ : Equiv.Perm (Fin 2), h σ 2 = h σ 1 + 1 := by decide
private lemma low3 : ∀ σ : Equiv.Perm (Fin 3), h σ 2 = 2 * h σ 1 := by decide

private lemma part2 (p : Nat.Partition 2) : p = p2 ∨ p = p11 := by
  have hs := p.parts_sum
  have hn : p.parts ≠ 0 := by
    intro hn
    simp [hn] at hs
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hn
  have ha' := p.parts_pos ha
  have ha'' : a ≤ 2 := Nat.Partition.le_of_mem_parts ha
  obtain ⟨s, hm⟩ := Multiset.exists_cons_of_mem ha
  rw [hm, Multiset.sum_cons] at hs
  have hps (b : ℕ) (hb : b ∈ s) : 0 < b :=
    p.parts_pos (hm ▸ Multiset.mem_cons_of_mem hb)
  interval_cases a
  · have hsum : s.sum = 1 := by omega
    have hparts := Nat.Partition.partition_one_parts (⟨s, fun {b} => hps b, hsum⟩ : Nat.Partition 1)
    change s = {1} at hparts
    right
    apply Nat.Partition.ext
    rw [hm, hparts]
    rfl
  · have hsum : s.sum = 0 := by omega
    have he : s = 0 := by
      apply Multiset.eq_zero_of_forall_notMem
      intro b hb
      have := Multiset.sum_eq_zero_iff.mp hsum b hb
      have := hps b hb
      omega
    left
    apply Nat.Partition.ext
    rw [hm, he]
    rfl

private def ep : Fin 2 → Nat.Partition 2 := ![p2, p11]
private abbrev Bounded := Σ d : Fin 3, Nat.Partition (d : ℕ)
private def bp : Fin 4 → Bounded := ![⟨0,p0⟩, ⟨1,p1⟩, ⟨2,p2⟩, ⟨2,p11⟩]

private noncomputable def ee : Fin 2 ≃ Nat.Partition 2 :=
  Equiv.ofBijective ep ⟨by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (by
      revert hij
      decide), by
    intro p
    rcases part2 p with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩⟩

private noncomputable def be : Fin 4 ≃ Bounded :=
  Equiv.ofBijective bp ⟨by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (by
      revert hij
      decide), by
    rintro ⟨d,p⟩
    fin_cases d
    · have hp : p = p0 := Nat.Partition.ext (Nat.Partition.partition_zero_parts p)
      subst p
      exact ⟨0, rfl⟩
    · have hp : p = p1 := Nat.Partition.ext (Nat.Partition.partition_one_parts p)
      subst p
      exact ⟨1, rfl⟩
    · rcases part2 p with hp | hp
      · subst p
        exact ⟨2, rfl⟩
      · subst p
        exact ⟨3, rfl⟩⟩

private def qv (n : ℕ) (i : Fin 2) (σ : Equiv.Perm (Fin n)) : ℂ :=
  ![(schurCharacter p2 σ : ℂ), (schurCharacter p11 σ : ℂ)] i

private def bv (n : ℕ) (i : Fin 4) (σ : Equiv.Perm (Fin n)) : ℂ :=
  ![(schurCharacter p0 σ : ℂ), (schurCharacter p1 σ : ℂ),
    (schurCharacter p2 σ : ℂ), (schurCharacter p11 σ : ℂ)] i

private lemma eq_exact (n : ℕ) : LinearIndependent ℂ (qv n) ↔
    LinearIndependent ℂ (fun (p : Nat.Partition 2) (σ : Equiv.Perm (Fin n)) =>
      (schurCharacter p σ : ℂ)) := by
  apply linearIndependent_equiv' ee
  funext i σ
  fin_cases i <;> rfl

private lemma eq_bounded (n : ℕ) : LinearIndependent ℂ (bv n) ↔
    LinearIndependent ℂ (fun (p : Bounded) (σ : Equiv.Perm (Fin n)) =>
      (schurCharacter p.2 σ : ℂ)) := by
  apply linearIndependent_equiv' be
  funext i σ
  fin_cases i <;> rfl

private lemma eval_sum {m n : ℕ} (v : Fin m → Equiv.Perm (Fin n) → ℂ)
    (g : Fin m → ℂ) (hg : ∑ i, g i • v i = 0) (σ : Equiv.Perm (Fin n)) :
    ∑ i, g i * v i σ = 0 := by
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using
    congrFun hg σ

private lemma qv_two : LinearIndependent ℂ (qv 2) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  obtain ⟨⟨a,b,c⟩,d,e,f⟩ := e2
  have hi := eval_sum _ _ hg (Equiv.refl (Fin 2))
  have ht := eval_sum _ _ hg (Equiv.swap 0 1)
  norm_num [Fin.sum_univ_succ, qv, c2, c11, a,b,c] at hi
  norm_num [Fin.sum_univ_succ, qv, c2, c11, d,e,f] at ht
  fin_cases i
  · have h0 : (4 : ℂ) * g 0 = 0 := by linear_combination hi + ht
    exact (mul_eq_zero.mp h0).resolve_left (by norm_num)
  · have h1 : (4 : ℂ) * g 1 = 0 := by linear_combination hi - 3 * ht
    exact (mul_eq_zero.mp h1).resolve_left (by norm_num)

private lemma bv_four : LinearIndependent ℂ (bv 4) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  obtain ⟨⟨a,b,c⟩,⟨d,e,f⟩,⟨j,k,l⟩,m,n,o⟩ := e4
  have hi := eval_sum _ _ hg (Equiv.refl (Fin 4))
  have ht := eval_sum _ _ hg (Equiv.swap 0 1)
  have hz := eval_sum _ _ hg fourCycle
  have hd := eval_sum _ _ hg twoSwaps
  norm_num [Fin.sum_univ_succ, bv, c0,c1,c2,c11, a,b,c] at hi
  norm_num [Fin.sum_univ_succ, bv, c0,c1,c2,c11, d,e,f] at ht
  norm_num [Fin.sum_univ_succ, bv, c0,c1,c2,c11, j,k,l] at hz
  norm_num [Fin.sum_univ_succ, bv, c0,c1,c2,c11, m,n,o] at hd
  have hs : (2 : Fin 3).succ = (3 : Fin 4) := by decide
  rw [hs] at hi hd
  have h3' : (8 : ℂ) * g 3 = 0 := by linear_combination hi - 2 * ht - hd + 2 * hz
  have h3 := (mul_eq_zero.mp h3').resolve_left (by norm_num)
  have h2' : (2 : ℂ) * g 2 = 0 := by linear_combination hd - hz + 2 * h3
  have h2 := (mul_eq_zero.mp h2').resolve_left (by norm_num)
  have h1' : (2 : ℂ) * g 1 = 0 := by linear_combination ht - hz - 4 * h2
  have h1 := (mul_eq_zero.mp h1').resolve_left (by norm_num)
  fin_cases i <;> assumption

private lemma qv_low (n : ℕ) (hn : n < 2) : ¬ LinearIndependent ℂ (qv n) := by
  intro hli
  have hz : qv n 1 = 0 := by
    funext σ
    interval_cases n
    · simp [qv, c11, (low0 σ).2]
    · simp [qv, c11, (low1 σ).2]
  exact hli.ne_zero 1 hz

private lemma bv_low (n : ℕ) (hn : n < 4) : ¬ LinearIndependent ℂ (bv n) := by
  rw [Fintype.not_linearIndependent_iff]
  interval_cases n
  · refine ⟨![0,0,1,0], ?_, 2, by simp⟩
    funext σ
    simp [Finset.sum_apply, Fin.sum_univ_succ, bv, c2, (low0 σ).1]
  · refine ⟨![0,-1,1,0], ?_, 2, by simp⟩
    funext σ
    simp [Finset.sum_apply, Fin.sum_univ_succ, bv, c1, c2, (low1 σ).1]
  · refine ⟨![-1,-1,1,0], ?_, 2, by simp⟩
    funext σ
    simp [Finset.sum_apply, Fin.sum_univ_succ, bv, c0, c1, c2, low2 σ, smul_eq_mul]
    <;> ring
  · refine ⟨![0,-2,1,0], ?_, 2, by simp⟩
    funext σ
    simp [Finset.sum_apply, Fin.sum_univ_succ, bv, c1, c2, low3 σ, smul_eq_mul]
    <;> ring

end OMA.QuadraticSchur

open OMA.QuadraticSchur in
theorem OMA.solution : OMA.R_mo_66311_R2.H1 := by
  unfold OMA.R_mo_66311_R2.H1
  constructor
  · refine ⟨(eq_exact 2).mp qv_two, ?_⟩
    intro n hn
    by_contra! hlt
    exact qv_low n hlt ((eq_exact n).mpr hn)
  · refine ⟨(eq_bounded 4).mp bv_four, ?_⟩
    intro n hn
    by_contra! hlt
    exact bv_low n hlt ((eq_bounded n).mpr hn)
