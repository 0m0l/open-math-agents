import OMAStatements.S_mo_75729

namespace OMA.S_mo_75729_Proof

open OMA.S_mo_75729

private def xorConfig (a c : ℤ × ℤ → Bool) : ℤ × ℤ → Bool :=
  fun p => xor (a p) (c p)

private lemma xorConfig_involutive (a : ℤ × ℤ → Bool) :
    Function.Involutive (xorConfig a) := by
  intro c
  funext p
  simp only [xorConfig]
  cases a p <;> cases c p <;> rfl

private lemma continuous_xorConfig (a : ℤ × ℤ → Bool) :
    Continuous (xorConfig a) := by
  refine continuous_pi (fun p => ?_)
  exact (continuous_of_discreteTopology (f := fun x : Bool => xor (a p) x)).comp
    (continuous_apply p)

private def xorHomeo (a : ℤ × ℤ → Bool) : (ℤ × ℤ → Bool) ≃ₜ (ℤ × ℤ → Bool) where
  toFun := xorConfig a
  invFun := xorConfig a
  left_inv := xorConfig_involutive a
  right_inv := xorConfig_involutive a
  continuous_toFun := continuous_xorConfig a
  continuous_invFun := continuous_xorConfig a

private def isolatedConfig (s : ℕ → Bool) : ℤ × ℤ → Bool :=
  fun p => if p.2 = 0 ∧ 0 ≤ p.1 ∧ p.1 % 3 = 0 then s (p.1 / 3).toNat else false

private lemma isolatedConfig_eq_true_imp {s : ℕ → Bool} {p : ℤ × ℤ}
    (h : isolatedConfig s p = true) : p.2 = 0 ∧ p.1 % 3 = 0 := by
  unfold isolatedConfig at h
  split_ifs at h with hp
  exact ⟨hp.1, hp.2.2⟩

private lemma filter_length_le_one {α : Type*} {L : List α} {P : α → Bool}
    (hnodup : L.Nodup)
    (huniq : ∀ x ∈ L, ∀ y ∈ L, P x = true → P y = true → x = y) :
    (L.filter P).length ≤ 1 := by
  have hnd : (L.filter P).Nodup := hnodup.filter P
  cases hf : L.filter P with
  | nil => simp
  | cons a tl =>
    cases tl with
    | nil => simp
    | cons b tl' =>
      rw [hf] at hnd
      have ha : a ∈ L.filter P := by rw [hf]; simp
      have hb : b ∈ L.filter P := by rw [hf]; simp
      rw [List.mem_filter] at ha hb
      have hab : a = b := huniq a ha.1 b hb.1 ha.2 hb.2
      have hne : a ≠ b := by
        rw [List.nodup_cons] at hnd
        intro heq
        exact hnd.1 (by simp [heq])
      exact absurd hab hne

private lemma mooreNeighbors_nodup (p : ℤ × ℤ) : (mooreNeighbors p).Nodup := by
  unfold mooreNeighbors
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, Prod.mk.injEq, true_and]
  repeat' first | exact not_false | constructor | (intro h; omega) | (intro ⟨h1, h2⟩; omega)

private lemma liveNeighborCount_isolatedConfig_le_one (s : ℕ → Bool) (p : ℤ × ℤ) :
    liveNeighborCount (isolatedConfig s) p ≤ 1 := by
  unfold liveNeighborCount
  refine filter_length_le_one (mooreNeighbors_nodup p) ?_
  intro q1 hq1 q2 hq2 h1 h2
  have ⟨hy1, hx1⟩ := isolatedConfig_eq_true_imp h1
  have ⟨hy2, hx2⟩ := isolatedConfig_eq_true_imp h2
  have hq1_bound : p.1 - 1 ≤ q1.1 ∧ q1.1 ≤ p.1 + 1 := by
    unfold mooreNeighbors at hq1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
    rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hq2_bound : p.1 - 1 ≤ q2.1 ∧ q2.1 ≤ p.1 + 1 := by
    unfold mooreNeighbors at hq2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
    rcases hq2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  ext
  · omega
  · omega

private lemma gameOfLife_isolatedConfig (s : ℕ → Bool) :
    gameOfLife (isolatedConfig s) = fun _ => false := by
  funext p
  unfold gameOfLife
  have hle := liveNeighborCount_isolatedConfig_le_one s p
  set k := liveNeighborCount (isolatedConfig s) p
  have hk2 : (k == 2) = false := by simp; omega
  have hk3 : (k == 3) = false := by simp; omega
  cases isolatedConfig s p <;> simp [hk2, hk3]

private def conjGameOfLife (s : ℕ → Bool) : (ℤ × ℤ → Bool) → (ℤ × ℤ → Bool) :=
  fun c => xorConfig (isolatedConfig s) (gameOfLife (xorConfig (isolatedConfig s) c))

private lemma conjGameOfLife_conjugate (s : ℕ → Bool) :
    TopologicallyConjugate gameOfLife (conjGameOfLife s) := by
  refine ⟨xorHomeo (isolatedConfig s), fun c => ?_⟩
  show xorConfig (isolatedConfig s)
      (gameOfLife (xorConfig (isolatedConfig s) (xorConfig (isolatedConfig s) c))) =
    xorConfig (isolatedConfig s) (gameOfLife c)
  rw [xorConfig_involutive (isolatedConfig s) c]

private lemma conjGameOfLife_injective : Function.Injective conjGameOfLife := by
  intro s1 s2 h
  have h0 : conjGameOfLife s1 (fun _ => false) = conjGameOfLife s2 (fun _ => false) :=
    congrFun h (fun _ => false)
  have heval : ∀ s : ℕ → Bool, conjGameOfLife s (fun _ => false) = isolatedConfig s := by
    intro s
    simp only [conjGameOfLife]
    have hxor : xorConfig (isolatedConfig s) (fun _ => false) = isolatedConfig s := by
      funext p; simp [xorConfig]
    rw [hxor, gameOfLife_isolatedConfig]
    funext p; simp [xorConfig]
  rw [heval s1, heval s2] at h0
  funext k
  have hk := congrFun h0 (3 * (k : ℤ), 0)
  simp only [isolatedConfig, true_and] at hk
  have hcond : 0 ≤ 3 * (k : ℤ) ∧ 3 * (k : ℤ) % 3 = 0 := by omega
  rw [if_pos hcond, if_pos hcond] at hk
  have hdiv : (3 * (k : ℤ) / 3).toNat = k := by omega
  rwa [hdiv] at hk

end OMA.S_mo_75729_Proof

theorem OMA.solution : type_of% @OMA.S_mo_75729.main := by
  intro hcount
  have hsub : Set.range OMA.S_mo_75729_Proof.conjGameOfLife ⊆
      {g : (ℤ × ℤ → Bool) → (ℤ × ℤ → Bool) | OMA.S_mo_75729.TopologicallyConjugate OMA.S_mo_75729.gameOfLife g} := by
    rintro _ ⟨s, rfl⟩
    exact OMA.S_mo_75729_Proof.conjGameOfLife_conjugate s
  have hrc : (Set.range OMA.S_mo_75729_Proof.conjGameOfLife).Countable := hcount.mono hsub
  have hc : Countable (ℕ → Bool) := by
    have : Countable (Set.range OMA.S_mo_75729_Proof.conjGameOfLife) := hrc.to_subtype
    exact Function.Injective.countable
      (f := Set.rangeFactorization OMA.S_mo_75729_Proof.conjGameOfLife)
      (fun a b hab => OMA.S_mo_75729_Proof.conjGameOfLife_injective (congrArg Subtype.val hab))
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ → Bool)
  let d : ℕ → Bool := fun n => !(e n n)
  obtain ⟨n, hn⟩ := he d
  have hnn := congrFun hn n
  simp only [d] at hnn
  cases h : e n n <;> simp [h] at hnn
