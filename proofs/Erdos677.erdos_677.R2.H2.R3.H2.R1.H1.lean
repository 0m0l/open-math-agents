import OMAReductions.R_Erdos677_erdos_677_R2_H2_R3_H2_R1

private lemma window_dvd (k t L : ℕ) (hk : 0 < k) (ht : k ≤ t)
    (h : ∀ x : ℕ, t-k < x → x ≤ t → x ∣ L) :
    t.choose k * k ∣ L := by
  induction k generalizing t with
  | zero => omega
  | succ k ih =>
    by_cases hz : k = 0
    · subst k
      simpa using h t (by omega) le_rfl
    obtain ⟨n, rfl⟩ : ∃ n, t = n+1 := ⟨t-1, by omega⟩
    have hl := ih n (by omega) (by omega) (fun x hx hy => h x (by omega) (by omega))
    have hr := ih (n+1) (by omega) (by omega) (fun x hx hy => h x (by omega) hy)
    rw [← Nat.add_one_mul_choose_eq]
    apply (Nat.mul_dvd_mul_iff_right (show 0 < k by omega)).mp
    have a := Nat.mul_dvd_mul_left (n+1) hl
    have b := Nat.mul_dvd_mul_left (n+1-k) hr
    rw [← Nat.mul_assoc, Nat.mul_comm (n+1-k), ← Nat.choose_mul_succ_eq,
      Nat.mul_comm (n.choose k)] at b
    rw [← Nat.mul_assoc] at a
    have d := Nat.dvd_sub a b
    rw [← Nat.sub_mul, show n+1-(n+1-k) = k by omega, Nat.mul_comm k L] at d
    exact d

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R2_H2_R3_H2_R1.H1 := by
  intro t k hk ht
  unfold Finset.lcmInterval
  rw [Nat.sub_add_cancel ht]
  let L := (Finset.Ioc (t-k) t).lcm id
  have hp : L ≠ 0 := by
    apply Finset.lcm_ne_zero_iff.mpr
    intro x hx
    have := (Finset.mem_Ioc.mp hx).1
    change x ≠ 0
    omega
  obtain ⟨a, ha⟩ := window_dvd k t L hk ht (fun x hx hy =>
    Finset.dvd_lcm (f := id) (Finset.mem_Ioc.mpr ⟨hx, hy⟩))
  refine ⟨a, ?_, ?_, ha.trans (by ring)⟩
  · by_contra! h
    exact hp (ha.trans (by rw [show a = 0 by omega, mul_zero]))
  apply (Nat.mul_dvd_mul_iff_left (Nat.mul_pos (Nat.choose_pos ht) hk)).mp
  rw [← ha]
  apply Finset.lcm_dvd
  intro x hx
  obtain ⟨hx₁, hx₂⟩ := Finset.mem_Ioc.mp hx
  let i := t-x
  have hi : i ≤ k-1 := by unfold i; omega
  have hd := Finset.dvd_lcm (f := fun j => Nat.choose (k-1) j)
    (Finset.mem_range.mpr (show i < k by omega))
  refine dvd_trans ?_ (Nat.mul_dvd_mul_left (t.choose k * k) hd)
  have e := Nat.add_one_mul_choose_eq (t-1) (k-1)
  rw [Nat.sub_add_cancel (show 1 ≤ t by omega), Nat.sub_add_cancel hk] at e
  rw [← e, Nat.mul_assoc, Nat.choose_mul hi, ← Nat.mul_assoc]
  have u := Nat.choose_mul_succ_eq (t-1) i
  rw [Nat.sub_add_cancel (show 1 ≤ t by omega), show t-i = x by unfold i; omega] at u
  rw [Nat.mul_comm t, u]
  exact dvd_mul_of_dvd_left (dvd_mul_left x _) _
