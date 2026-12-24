import OMAStatements.S_mo_404060

-- Credit: @bigdegenenergy

open OMA.S_mo_404060

namespace Mo404060Proof

open Function Set

private theorem step_change {X : Type} (S : Set X) (g : Equiv.Perm X)
    (x : X) (n : ℕ) (h : x ∈ changes S (g ^ n)) :
    ∃ j : ℕ, (g ^ j) x ∈ changes S g := by
  induction n with
  | zero => exact False.elim (h (by simp))
  | succ n ih =>
    by_cases h' : x ∈ changes S (g ^ n)
    · exact ih h'
    · refine ⟨n, ?_⟩
      by_contra hj
      apply h
      have h₁ : x ∈ S ↔ (g ^ n) x ∈ S := not_not.mp h'
      have h₂ : (g ^ n) x ∈ S ↔ g ((g ^ n) x) ∈ S := not_not.mp hj
      simpa only [pow_succ', Equiv.Perm.mul_apply] using h₁.trans h₂

private theorem powers_injective {X : Type} (u : Equiv.Perm X) (x : X)
    (hx : x ∉ periodicPts u) : Injective (fun n : ℕ => (u ^ n) x) := by
  have no_lt (a b : ℕ) (hab : a < b) (h : (u ^ a) x = (u ^ b) x) : False := by
    apply hx
    refine ⟨b - a, by omega, ?_⟩
    have he : x = (u ^ (b - a)) x := (u ^ a).injective (by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hab.le]
      exact h)
    simpa only [IsPeriodicPt, IsFixedPt, ← Equiv.Perm.coe_pow] using he.symm
  intro a b h
  exact le_antisymm (le_of_not_gt fun hlt => no_lt b a hlt h.symm)
    (le_of_not_gt fun hlt => no_lt a b hlt h)

private theorem finite_cycle {X : Type} (u : Equiv.Perm X) (x : X)
    (hx : x ∈ periodicPts u) : (range fun n : ℕ => (u ^ n) x).Finite := by
  obtain ⟨p, hp, hpx⟩ := hx
  refine ((finite_Iio p).image (fun n : ℕ => (u ^ n) x)).subset ?_
  rintro _ ⟨n, rfl⟩
  refine ⟨n % p, Nat.mod_lt n hp, ?_⟩
  simpa only [← Equiv.Perm.coe_pow] using hpx.iterate_mod_apply n

private theorem bounded_changes {X : Type} (S : Set X) (g u : Equiv.Perm X) (m : ℕ)
    (hroot : u ^ m = g) (hg : (changes S g).Finite)
    (hu : ∀ i : ℕ, (changes S (u ^ i)).Finite) (hm : (changes S g).ncard < m) :
    ∃ B : ℕ, ∀ n : ℕ, (changes S (g ^ n)).ncard ≤ B := by
  classical
  let E : Set X := ⋃ i : Fin m, changes S (u ^ (i : ℕ))
  have hE : E.Finite := finite_iUnion fun i : Fin m => hu i
  let P : Set X := ⋃ y ∈ changes S g ∩ periodicPts u, range (fun k : ℕ => (u ^ k) y)
  have hP : P.Finite := (hg.inter_of_left _).biUnion fun y hy => finite_cycle u y hy.2
  refine ⟨(P ∪ E).ncard + E.ncard, fun n => ?_⟩
  have hsub : changes S (g ^ n) ⊆ (P ∪ E) ∪ (g ^ n) ⁻¹' E := by
    intro x hx
    by_contra hout
    have hxE : x ∉ E := fun h => hout (Or.inl (Or.inr h))
    have hnE : (g ^ n) x ∉ E := fun h => hout (Or.inr h)
    by_cases hp : x ∈ periodicPts u
    · obtain ⟨j, hj⟩ := step_change S g x n hx
      apply hout
      refine Or.inl (Or.inl ?_)
      have hj' : (u ^ (m * j)) x ∈ changes S g := by rwa [pow_mul, hroot]
      have hy : (u ^ (m * j)) x ∈ periodicPts u := by
        obtain ⟨p, hp, hpx⟩ := hp
        refine ⟨p, hp, ?_⟩
        simpa only [Equiv.Perm.coe_pow] using hpx.apply_iterate (m * j)
      refine mem_iUnion₂.mpr ⟨_, ⟨hj', hy⟩, ?_⟩
      obtain ⟨p, hp, hpx⟩ := hp
      let k := (m * j) % p
      have hk : k ≤ p := (Nat.mod_lt _ hp).le
      have hk' : (u ^ k) x = (u ^ (m * j)) x := by
        simpa only [← Equiv.Perm.coe_pow] using hpx.iterate_mod_apply (m * j)
      refine ⟨p - k, ?_⟩
      change (u ^ (p - k)) ((u ^ (m * j)) x) = x
      rw [← hk', ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hk]
      simpa only [← Equiv.Perm.coe_pow] using hpx.eq
    · have hi (i : Fin m) : (u ^ (i : ℕ)) x ∈ changes S (g ^ n) := by
        have h₁ : x ∈ S ↔ (u ^ (i : ℕ)) x ∈ S :=
          not_not.mp (fun h => hxE (mem_iUnion.mpr ⟨i, h⟩))
        have h₂ : (g ^ n) x ∈ S ↔ (u ^ (i : ℕ)) ((g ^ n) x) ∈ S :=
          not_not.mp (fun h => hnE (mem_iUnion.mpr ⟨i, h⟩))
        have hc : (u ^ (i : ℕ)) ((g ^ n) x) = (g ^ n) ((u ^ (i : ℕ)) x) := by
          rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← hroot, ← pow_mul,
            ← pow_add, ← pow_add, Nat.add_comm]
        rw [hc] at h₂
        exact fun h => hx (h₁.trans (h.trans h₂.symm))
      choose j hj using fun i => step_change S g _ n (hi i)
      have hinj : Injective (fun i : Fin m => (g ^ j i) ((u ^ (i : ℕ)) x)) := by
        intro a b hab
        simp only [← hroot, ← pow_mul, ← Equiv.Perm.mul_apply, ← pow_add] at hab
        have he := powers_injective u x hp hab
        have he' := congrArg (fun k : ℕ => k % m) he
        apply Fin.ext
        simpa [Nat.add_mod, Nat.mul_comm m, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] using he'
      have hle := Set.ncard_le_ncard_of_injOn (s := (univ : Set (Fin m)))
        _ (fun i _ => hj i) hinj.injOn hg
      exact (not_le_of_gt hm) (by simpa using hle)
  refine (ncard_le_ncard hsub ((hP.union hE).union (hE.preimage (g ^ n).injective.injOn))).trans ?_
  have hncard : ((g ^ n) ⁻¹' E).ncard = E.ncard :=
    ncard_preimage_of_injective_subset_range (g ^ n).injective (by simp [(g ^ n).surjective.range_eq])
  simpa only [hncard] using ncard_union_le (P ∪ E) ((g ^ n) ⁻¹' E)

private def translation (q : ℚ) : Equiv.Perm ℝ where
  toFun x := x + (q : ℝ)
  invFun x := x - (q : ℝ)
  left_inv x := add_sub_cancel_right x (q : ℝ)
  right_inv x := sub_add_cancel x (q : ℝ)

private def tr (q : ℚ) : H := ⟨translation q, by
  refine ⟨fun x y h => add_lt_add_left h _, ∅, by simp, ?_⟩
  intro x hx
  refine ⟨1, q, 0, 1, by norm_num, ?_⟩
  intro y hy hxy
  norm_num [translation]
  ⟩

private theorem tr_add (a b : ℚ) : (tr (a + b)).val = (tr a).val * (tr b).val := by
  ext x
  change x + ((a + b : ℚ) : ℝ) = x + (b : ℝ) + (a : ℝ)
  push_cast
  ring

private theorem tr_injective : Function.Injective tr := by
  intro a b hab
  have h := congrArg (fun f : H => f.val 0) hab
  change (0 : ℝ) + (a : ℝ) = 0 + (b : ℝ) at h
  exact_mod_cast (add_left_cancel h)

end Mo404060Proof

open Mo404060Proof in
theorem OMA.solution : type_of% @OMA.S_mo_404060.main := by
  intro h
  rcases h with ⟨X, ρ, S, hmul, hfin, hproper⟩
  have hρ : ∀ a b : ℚ, ρ (tr (a + b)) = ρ (tr a) * ρ (tr b) :=
    fun a b => hmul _ _ _ (tr_add a b)
  have hzero : ρ (tr 0) = 1 := by
    have hh := hρ 0 0
    rw [add_zero] at hh
    exact mul_left_cancel (show ρ (tr 0) * 1 = ρ (tr 0) * ρ (tr 0) by simpa only [mul_one] using hh) |>.symm
  have hpow (a : ℚ) (n : ℕ) : ρ (tr ((n : ℚ) * a)) = ρ (tr a) ^ n := by
    induction n with
    | zero => simpa using hzero
    | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, hρ, ih, pow_succ]
  let g := ρ (tr 1)
  let m := (changes S g).ncard + 1
  let u := ρ (tr (1 / (m : ℚ)))
  have hm : 0 < m := Nat.succ_pos _
  have hroot : u ^ m = g := by
    have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
    simpa [u, g, mul_div_cancel₀, hm'] using (hpow (1 / (m : ℚ)) m).symm
  have hufin : ∀ i : ℕ, (changes S (u ^ i)).Finite := fun i => (hpow _ _ : _ = u ^ i) ▸ hfin _
  obtain ⟨B, hB⟩ := bounded_changes S g u m hroot (hfin (tr 1)) hufin (by omega : (changes S g).ncard < m)
  have hsub : Set.range (fun n : ℕ => tr (n : ℚ)) ⊆
      {f : H | (changes S (ρ f)).ncard ≤ B} := by
    rintro _ ⟨n, rfl⟩
    simpa only [Set.mem_ofPred_eq, ← hpow, mul_one, g] using hB n
  exact (Set.infinite_range_of_injective (tr_injective.comp Nat.cast_injective)) ((hproper B).subset hsub)
