import OMAStatements.S_mo_325688

open OMA.S_mo_325688

namespace OMA.P_mo_325688

lemma max_le (v : RootVector) (j : Fin 3) : v j ≤ v (largest v) := by
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;>
    simp only [largest] <;> split <;> split <;> omega

lemma simple_max (i : Fin 3) : largest (simple i) = i := by
  fin_cases i <;> decide

lemma inv (i : Fin 3) (v : RootVector) : reflect i (reflect i v) = v := by
  funext j
  fin_cases i <;> fin_cases j <;> simp [reflect, total] <;> ring

lemma norm_ref (i : Fin 3) (v : RootVector) : halfNorm (reflect i v) = halfNorm v := by
  fin_cases i <;> simp [halfNorm, reflect, total] <;> ring

lemma neg_ref (i : Fin 3) (v : RootVector) : reflect i (-v) = -reflect i v := by
  funext j
  by_cases h : j = i <;> simp [reflect, total, h] <;> ring

lemma neg_simple (i : Fin 3) : reflect i (simple i) = -simple i := by
  fin_cases i <;> funext j <;> fin_cases j <;> decide

lemma neg_root {v : RootVector} (h : IsRealRoot v) : IsRealRoot (-v) := by
  induction h with
  | simpleRoot i => rw [← neg_simple]; exact .reflectRoot i _ (.simpleRoot i)
  | reflectRoot i v _ ih => rw [← neg_ref]; exact .reflectRoot i _ ih

inductive Good : RootVector → Prop
  | unit (i : Fin 3) : Good (simple i)
  | step (v : RootVector) (i : Fin 3) : Good v → i ≠ largest v → Good (reflect i v)

lemma grow {v : RootVector} {i : Fin 3} (nn : ∀ j, 0 ≤ v j)
    (p : 0 < v (largest v)) (ne : i ≠ largest v) :
    (∀ j, 0 ≤ reflect i v j) ∧ largest (reflect i v) = i ∧
      2 * v (largest v) ≤ reflect i v i := by
  have hs : v i + v (largest v) ≤ total v := by
    generalize he : largest v = k at *
    fin_cases i <;> fin_cases k <;> simp_all [total] <;>
      have h0 := nn 0 <;> have h1 := nn 1 <;> have h2 := nn 2 <;> omega
  have hm := max_le v i
  have hb : 2 * v (largest v) ≤ reflect i v i := by simp [reflect]; omega
  have hgt (j : Fin 3) (hj : j ≠ i) : reflect i v j < reflect i v i := by
    have h := max_le v j
    simp [reflect, hj]
    simp [reflect] at hb
    omega
  have hl : largest (reflect i v) = i := by
    by_contra h
    exact (not_lt_of_ge (max_le (reflect i v) i)) (hgt _ h)
  refine ⟨?_, hl, hb⟩
  intro j
  by_cases h : j = i
  · subst j; omega
  · simpa [reflect, h] using nn j

lemma good_nn {v : RootVector} (h : Good v) : (∀ j, 0 ≤ v j) ∧ 0 < v (largest v) := by
  induction h with
  | unit i =>
    rw [simple_max]
    exact ⟨fun j => by simp [simple]; split <;> norm_num, by simp [simple]⟩
  | step v i _ ne ih =>
    obtain ⟨nn, hl, hb⟩ := grow ih.1 ih.2 ne
    exact ⟨nn, by rw [hl]; omega⟩

lemma good_ref {v : RootVector} (h : Good v) (i : Fin 3) :
    Good (reflect i v) ∨ Good (-reflect i v) := by
  by_cases he : i = largest v
  · subst i
    cases h with
    | unit j => rw [simple_max, neg_simple, neg_neg]; exact Or.inr (.unit _)
    | step w j hw hn =>
      rw [(grow (good_nn hw).1 (good_nn hw).2 hn).2.1, inv]
      exact Or.inl hw
  · exact Or.inl (.step _ _ h he)

lemma root_good {v : RootVector} (h : IsRealRoot v) : Good v ∨ Good (-v) := by
  induction h with
  | simpleRoot i => exact Or.inl (.unit _)
  | reflectRoot i v _ ih =>
    rcases ih with h | h
    · exact good_ref h i
    · rcases good_ref h i with h | h <;> rw [neg_ref] at h
      · exact Or.inr h
      · rw [neg_neg] at h; exact Or.inl h

lemma good_accept {v : RootVector} (h : Good v) (n : ℕ)
    (hn : Nat.log2 (v (largest v)).toNat + 1 ≤ n) : accepts n v = true := by
  induction h generalizing n with
  | unit i =>
    cases n with
    | zero => omega
    | succ n => fin_cases i <;> simp [accepts, simple, total]
  | step v i hv ne ih =>
    obtain ⟨nn, hl, hb⟩ := grow (good_nn hv).1 (good_nn hv).2 ne
    have hp := (good_nn hv).2
    have hpos : 0 < (v (largest v)).toNat := by omega
    have hmul : (v (largest v)).toNat * 2 ≤ ((reflect i v) (largest (reflect i v))).toNat := by rw [hl]; omega
    have hlog := Nat.log_mono_right (b := 2) hmul
    rw [Nat.log_mul_base (by decide) (by omega : (v (largest v)).toNat ≠ 0)] at hlog
    simp only [Nat.log2_eq_log_two] at hn ih
    cases n with
    | zero => omega
    | succ n =>
      have hr : reduceLargest (reflect i v) = v := by
        change reflect (largest (reflect i v)) (reflect i v) = v
        rw [hl, inv]
      simp [accepts, nn, hr, ih n (by omega)]

lemma accepts_root (n : ℕ) (v : RootVector) (h : accepts n v = true) : IsRealRoot v := by
  induction n generalizing v with
  | zero => simp [accepts] at h
  | succ n ih =>
    simp only [accepts] at h
    split at h
    next hn =>
      split at h
      next ht =>
        have hh : v 0 = 1 ∨ v 1 = 1 ∨ v 2 = 1 := by unfold total at ht; omega
        rcases hh with hh | hh | hh
        all_goals
          first
          | have he : v = simple 0 := by funext j; fin_cases j <;> simp [simple] <;> unfold total at ht <;> omega
            rw [he]; exact .simpleRoot _
          | have he : v = simple 1 := by funext j; fin_cases j <;> simp [simple] <;> unfold total at ht <;> omega
            rw [he]; exact .simpleRoot _
          | have he : v = simple 2 := by funext j; fin_cases j <;> simp [simple] <;> unfold total at ht <;> omega
            rw [he]; exact .simpleRoot _
      next _ =>
        have hh := ih _ h
        change IsRealRoot (reflect (largest v) v) at hh
        simpa only [inv] using IsRealRoot.reflectRoot (largest v) _ hh
    next _ => contradiction

end OMA.P_mo_325688

open OMA.P_mo_325688

theorem OMA.solution : type_of% @OMA.S_mo_325688.main := by
  refine ⟨?_, ?_, ?_, ?_, by decide, by decide, ?_⟩
  · intro i; simp [cartan]
  · intro i j h; simp [cartan, h, Ne.symm h]
  · intro i v j
    fin_cases i <;> fin_cases j <;> simp [reflect, total, cartan, Fin.sum_univ_succ] <;> ring
  · intro v; simp [halfNorm, cartan, Fin.sum_univ_succ] <;> ring
  · intro v; constructor
    · intro h
      refine ⟨?_, ?_⟩
      · induction h with
        | simpleRoot i => fin_cases i <;> decide
        | reflectRoot i v _ ih => rwa [norm_ref]
      · rcases root_good h with hh | hh
        · exact Or.inl (good_accept hh _ le_rfl)
        · exact Or.inr (good_accept hh _ le_rfl)
    · rintro ⟨_, h | h⟩
      · exact accepts_root _ _ h
      · simpa using neg_root (accepts_root _ _ h)
