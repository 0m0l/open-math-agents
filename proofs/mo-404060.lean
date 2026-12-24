import OMAStatements.S_mo_404060
import Mathlib

namespace OMA_Helpers

open OMA.S_mo_404060

lemma exists_step (a : ℤ → Prop) (i j : ℤ) (h : ¬ (a i ↔ a j)) :
    ∃ l, ¬ (a l ↔ a (l+1)) := by
  by_contra hc
  push Not at hc
  have h0 : ∀ i : ℤ, a i ↔ a 0 := by
    intro i
    induction i using Int.induction_on with
    | zero => rfl
    | succ n ih => rw [← hc]; exact ih
    | pred n ih =>
      rw [hc (-(n:ℤ) - 1)]
      simpa using ih
  exact h ((h0 i).trans (h0 j).symm)

lemma limits (a : ℤ → Prop) (h : {i | ¬ (a i ↔ a (i+1))}.Finite) :
    ∃ M : ℤ, 0 ≤ M ∧ (∀ i, M ≤ i → (a i ↔ a M)) ∧ (∀ i, i ≤ -M → (a i ↔ a (-M))) := by
  obtain ⟨u, hu⟩ := h.bddAbove
  obtain ⟨v, hv⟩ := h.bddBelow
  refine ⟨|u| + |v| + 1, by positivity, ?_, ?_⟩
  · intro i hi
    induction i, hi using Int.le_induction with
    | base => rfl
    | succ n hn ih =>
      rw [← ih]
      by_contra hc
      have : n ≤ u := hu (show ¬ (a n ↔ a (n+1)) from fun h => hc h.symm)
      have := le_abs_self u
      have := abs_nonneg v
      omega
  · intro i hi
    induction i, hi using Int.le_induction_down with
    | base => rfl
    | pred n hn ih =>
      rw [← ih]
      by_contra hc
      have : v ≤ n - 1 := hv (show ¬ (a (n-1) ↔ a (n-1+1)) by simpa using hc)
      have := neg_abs_le v
      have := abs_nonneg u
      omega

section
variable {X : Type} (r : ℚ → Equiv.Perm X) (hadd : ∀ p q, r (p+q) = r p * r q)
include hadd

lemma r_zero : r 0 = 1 := by
  have := hadd 0 0
  simpa using this

lemma r_mul (q : ℚ) (k : ℤ) : r (k * q) = (r q) ^ k := by
  let R : Multiplicative ℚ →* Equiv.Perm X :=
    { toFun := fun x => r x.toAdd, map_one' := r_zero r hadd, map_mul' := fun x y => hadd _ _ }
  have := map_zpow R (Multiplicative.ofAdd q) k
  simpa [R] using this

lemma stab (q : ℚ) (d : X) (h : r q d = d) (k : ℤ) : r (k * q) d = d := by
  rw [r_mul r hadd]
  exact Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self h k

lemma r_app (p q : ℚ) (x : X) : r p (r q x) = r (p+q) x := by
  rw [hadd]; rfl

lemma r_sub (p q : ℚ) (d : X) (h : r p d = r q d) : r (p - q) d = d := by
  have := congrArg (r (-q)) h
  rw [r_app r hadd, r_app r hadd, neg_add_cancel, r_zero r hadd] at this
  rw [sub_eq_neg_add]; exact this

lemma fin_step (S : Set X) (hfin : ∀ q, (changes S (r q)).Finite) (d : X) (q : ℚ)
    (hinj : Function.Injective (fun i : ℤ => r (i * q) d)) :
    {i : ℤ | ¬ (r (i * q) d ∈ S ↔ r ((i+1 : ℤ) * q) d ∈ S)}.Finite := by
  refine ((hfin q).preimage hinj.injOn).subset ?_
  intro i hi
  simp only [Set.mem_preimage, changes, Set.mem_setOf_eq] at hi ⊢
  rw [r_app r hadd]
  convert hi using 5
  push_cast; ring

lemma ends_eq (S : Set X) (hfin : ∀ q, (changes S (r q)).Finite) (d : X)
    (hinj : Function.Injective (fun i : ℤ => r i d)) :
    ∃ M : ℤ, 0 ≤ M ∧ (∀ i : ℤ, M ≤ i → (r i d ∈ S ↔ r M d ∈ S)) ∧
      (∀ i : ℤ, i ≤ -M → (r i d ∈ S ↔ r M d ∈ S)) := by
  obtain ⟨M, hM0, hM1, hM2⟩ := limits (fun i : ℤ => r i d ∈ S) (by
    simpa using fin_step r hadd S hfin d 1 (by simpa using hinj))
  by_cases hE : (r M d ∈ S ↔ r (-M : ℤ) d ∈ S)
  · exact ⟨M, hM0, hM1, fun i hi => (hM2 i hi).trans hE.symm⟩
  exfalso
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = (changes S (r 1)).ncard + 1 := ⟨_, rfl⟩
  have hn0 : (n : ℚ) ≠ 0 := by
    have : n ≠ 0 := by omega
    exact_mod_cast this
  have hinj' : Function.Injective (fun i : ℤ => r (i * (1 / n : ℚ)) d) := by
    intro i j hij
    apply hinj
    have h1 := r_sub r hadd _ _ d hij
    have h2 := stab r hadd _ d h1 n
    have h3 : ((n:ℤ):ℚ) * ((i:ℚ) * (1 / n) - j * (1/n)) = -j + i := by
      push_cast; field_simp; ring
    rw [h3, ← r_app r hadd] at h2
    have h4 := congrArg (r j) h2
    rw [r_app r hadd, add_neg_cancel, r_zero r hadd] at h4
    exact h4
  obtain ⟨M', hM0', hM1', hM2'⟩ := limits (fun i : ℤ => r (i * (1 / n : ℚ)) d ∈ S)
    (fin_step r hadd S hfin d _ hinj')
  have hb : ∀ i : ℤ, r ((n * i : ℤ) * (1 / n : ℚ)) d = r i d := by
    intro i
    congr 2
    push_cast; field_simp
  have hn1 : (1 : ℤ) ≤ n := by omega
  have hstep : ∀ j : Fin n, ∃ i : ℤ,
      r (((j : ℕ) + n * i : ℤ) * (1 / n : ℚ)) d ∈ changes S (r 1) := by
    intro j
    have hj : ((j : ℕ) : ℤ) < n := by exact_mod_cast j.2
    have hj0 : (0:ℤ) ≤ ((j : ℕ) : ℤ) := by positivity
    have hL : M' ≤ n * (M + M') := by nlinarith
    have hL2 : (n:ℤ) * (-(M + M' + 1)) + j ≤ -M' := by nlinarith
    have hL3 : (n:ℤ) * (-(M + M' + 1)) ≤ -M' := by nlinarith
    obtain ⟨l, hl⟩ := exists_step
      (fun i : ℤ => r (((j : ℕ) + n * i : ℤ) * (1 / n : ℚ)) d ∈ S) (M + M') (-(M + M' + 1)) (by
        intro h
        apply hE
        have e1 := hM1' ((j : ℕ) + n * (M + M')) (by omega)
        have e2 := hM1' (n * (M + M')) hL
        have e3 := hM2' ((j : ℕ) + n * (-(M + M' + 1))) (by omega)
        have e4 := hM2' (n * (-(M + M' + 1))) hL3
        have e5 := hM1 (M + M') (by omega)
        have e6 := hM2 (-(M + M' + 1)) (by omega)
        simp only [hb] at e1 e2 e3 e4 e5 e6 h
        rw [← e5, ← e6, e2, e4, ← e1, ← e3]
        exact h)
    refine ⟨l, ?_⟩
    simp only [changes, Set.mem_setOf_eq]
    rw [r_app r hadd]
    convert hl using 5
    push_cast; field_simp; ring
  choose g hg using hstep
  have hinjF : Function.Injective
      (fun j : Fin n => r (((j : ℕ) + n * g j : ℤ) * (1 / n : ℚ)) d) := by
    intro j k hjk
    have h1 : ((j : ℕ) + n * g j : ℤ) = (k : ℕ) + n * g k := hinj' hjk
    have h2 := congrArg (· % (n : ℤ)) h1
    simp only [Int.add_mul_emod_self_left] at h2
    rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast j.2),
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast k.2)] at h2
    exact Fin.ext (by exact_mod_cast h2)
  have hc : (Set.range (fun j : Fin n => r (((j : ℕ) + n * g j : ℤ) * (1 / n : ℚ)) d)).ncard
      ≤ (changes S (r 1)).ncard :=
    Set.ncard_le_ncard (by rintro _ ⟨j, rfl⟩; exact hg j) (hfin 1)
  rw [Set.ncard_range_of_injective hinjF, Nat.card_eq_fintype_card, Fintype.card_fin] at hc
  omega

lemma exc (S : Set X) (hfin : ∀ q, (changes S (r q)).Finite) (d : X) :
    ∃ A : Set X, A.Finite ∧ ∀ i j : ℤ, r i d ∉ A → r j d ∉ A → (r i d ∈ S ↔ r j d ∈ S) := by
  by_cases hinj : Function.Injective (fun i : ℤ => r i d)
  · obtain ⟨M, hM0, h1, h2⟩ := ends_eq r hadd S hfin d hinj
    refine ⟨(fun i : ℤ => r i d) '' Set.Icc (-M) M, (Set.finite_Icc _ _).image _, ?_⟩
    have key : ∀ i : ℤ, r i d ∉ (fun i : ℤ => r i d) '' Set.Icc (-M) M →
        (r i d ∈ S ↔ r M d ∈ S) := by
      intro i hi
      by_cases h : M ≤ i
      · exact h1 i h
      by_cases h' : i ≤ -M
      · exact h2 i h'
      exact absurd ⟨i, ⟨by omega, by omega⟩, rfl⟩ hi
    intro i j hi hj
    exact (key i hi).trans (key j hj).symm
  · simp only [Function.Injective, not_forall] at hinj
    obtain ⟨a, b, hab, hne⟩ := hinj
    have h1 := r_sub r hadd _ _ d hab
    refine ⟨(fun i : ℤ => r i d) '' Set.Ico 0 |a - b|, (Set.finite_Ico _ _).image _, ?_⟩
    intro i j hi
    exfalso
    apply hi
    have hm : a - b ≠ 0 := sub_ne_zero.mpr hne
    refine ⟨i % (a - b), ⟨Int.emod_nonneg _ hm, Int.emod_lt_abs _ hm⟩, ?_⟩
    have h2 := stab r hadd _ d h1 (i / (a - b))
    have h3 : (i : ℚ) = ((i % (a - b) : ℤ) : ℚ) + ((i / (a - b) : ℤ) : ℚ) * ((a:ℚ) - b) := by
      have := Int.emod_add_mul_ediv i (a - b)
      rw [mul_comm] at this
      exact_mod_cast this.symm
    change r ((i % (a - b) : ℤ) : ℚ) d = r i d
    conv_rhs => rw [h3, ← r_app r hadd, h2]

lemma bounded (S : Set X) (hfin : ∀ q, (changes S (r q)).Finite) :
    ∃ N : ℕ, ∀ k : ℤ, (changes S (r k)).ncard ≤ N := by
  choose A hA hA' using exc r hadd S hfin
  let T : Set X := ⋃ d ∈ changes S (r 1), A d
  have hT : T.Finite := (hfin 1).biUnion fun d _ => hA d
  refine ⟨T.ncard + T.ncard, fun k => ?_⟩
  have hsub : changes S (r k) ⊆ T ∪ (r k).symm '' T := by
    intro x hx
    obtain ⟨l, hl⟩ := exists_step (fun i : ℤ => r i x ∈ S) 0 k (by
      simpa [r_zero r hadd, changes] using hx)
    have hd : r l x ∈ changes S (r 1) := by
      simp only [changes, Set.mem_setOf_eq]
      rw [r_app r hadd]
      convert hl using 5
      push_cast; ring
    have e1 : r (-l : ℤ) (r l x) = x := by
      rw [r_app r hadd]; simp [r_zero r hadd]
    have e2 : r (k - l : ℤ) (r l x) = r k x := by
      rw [r_app r hadd]; simp
    have h := hA' (r l x) (-l) (k - l)
    rw [e1, e2] at h
    by_cases h1 : x ∈ A (r l x)
    · exact Or.inl (Set.mem_biUnion hd h1)
    by_cases h2 : r k x ∈ A (r l x)
    · exact Or.inr ⟨r k x, Set.mem_biUnion hd h2, by simp⟩
    exact absurd (h h1 h2) hx
  calc _ ≤ (T ∪ (r k).symm '' T).ncard := Set.ncard_le_ncard hsub (hT.union (hT.image _))
    _ ≤ T.ncard + ((r k).symm '' T).ncard := Set.ncard_union_le _ _
    _ ≤ _ := Nat.add_le_add_left (Set.ncard_image_le hT) _

end

lemma trans_mem (q : ℚ) : Equiv.addRight (q : ℝ) ∈ H := by
  refine ⟨fun x y h => by simpa using h, ∅, by simp, fun x _ => ⟨1, q, 0, 1, by norm_num, ?_⟩⟩
  intro y _ _
  simp

end OMA_Helpers

open OMA_Helpers OMA.S_mo_404060 in
theorem OMA.solution : type_of% @OMA.S_mo_404060.main := by
  rintro ⟨X, ρ, S, hmul, hfin, hprop⟩
  obtain ⟨N, hN⟩ := bounded (fun q => ρ ⟨_, trans_mem q⟩) (fun p q => hmul _ _ _ (by
    ext x
    simp only [Equiv.Perm.mul_apply, Equiv.coe_addRight]
    push_cast; ring)) S (fun q => hfin _)
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℤ => (⟨_, trans_mem k⟩ : H)) ?_
    (fun k => hN k) (hprop N)
  intro i j hij
  have h := congrArg (fun f : H => f.val 0) hij
  simpa using h
