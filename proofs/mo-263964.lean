import OMAStatements.S_mo_263964

open OMA.S_mo_263964

namespace MO263964Disproof

/-- Rationals that are integral at the prime `p`. -/
def R (p : ℕ) (hp : p.Prime) : Subring ℚ where
  carrier := {q | ¬ p ∣ q.den}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    intro h
    rcases (Nat.Prime.dvd_mul hp).mp (dvd_trans h (Rat.mul_den_dvd a b)) with h1 | h1
    · exact ha h1
    · exact hb h1
  one_mem' := by
    simp only [Set.mem_ofPred_eq, Rat.den_one, Nat.dvd_one]
    exact hp.ne_one
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    intro h
    rcases (Nat.Prime.dvd_mul hp).mp (dvd_trans h (Rat.add_den_dvd a b)) with h1 | h1
    · exact ha h1
    · exact hb h1
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, Rat.den_zero, Nat.dvd_one]
    exact hp.ne_one
  neg_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq, Rat.den_neg_eq_den] at *
    exact ha

theorem mem_R {p : ℕ} {hp : p.Prime} {q : ℚ} : q ∈ R p hp ↔ ¬ p ∣ q.den := Iff.rfl

theorem rat_mem_R (c : ℚ) (p : ℕ) (hp : p.Prime) (h : c.den < p) : c ∈ R p hp := by
  rw [mem_R]
  intro hd
  have := Nat.le_of_dvd c.den_pos hd
  omega

/-- Sequences that are `p`-integral for all large primes `p`. -/
def U : Submodule ℚ (ℕ → ℚ) where
  carrier := {x | ∃ B : ℕ, ∀ p (hp : p.Prime), B < p → ∀ n, x n ∈ R p hp}
  zero_mem' := ⟨0, fun p hp _ _ => (R p hp).zero_mem⟩
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq] at *
    obtain ⟨B1, h1⟩ := hx
    obtain ⟨B2, h2⟩ := hy
    refine ⟨max B1 B2, fun p hp hB n => ?_⟩
    exact (R p hp).add_mem (h1 p hp (by omega) n) (h2 p hp (by omega) n)
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_ofPred_eq] at *
    obtain ⟨B, h⟩ := hx
    refine ⟨max B c.den, fun p hp hB n => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    exact (R p hp).mul_mem (rat_mem_R c p hp (by omega)) (h p hp (by omega) n)

theorem mem_U {x : ℕ → ℚ} : x ∈ U ↔ ∃ B : ℕ, ∀ p (hp : p.Prime), B < p → ∀ n, x n ∈ R p hp :=
  Iff.rfl

/-- Sequences whose value at every large prime `p` lies in `p` times the `p`-integers. -/
def W : Submodule ℚ (ℕ → ℚ) where
  carrier := {x | ∃ B : ℕ, ∀ p (hp : p.Prime), B < p → ∃ y ∈ R p hp, x p = p * y}
  zero_mem' := ⟨0, fun p hp _ => ⟨0, (R p hp).zero_mem, by simp⟩⟩
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq] at *
    obtain ⟨B1, h1⟩ := hx
    obtain ⟨B2, h2⟩ := hy
    refine ⟨max B1 B2, fun p hp hB => ?_⟩
    obtain ⟨y1, hy1, e1⟩ := h1 p hp (by omega)
    obtain ⟨y2, hy2, e2⟩ := h2 p hp (by omega)
    refine ⟨y1 + y2, (R p hp).add_mem hy1 hy2, ?_⟩
    simp only [Pi.add_apply, e1, e2]
    ring
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_ofPred_eq] at *
    obtain ⟨B, h⟩ := hx
    refine ⟨max B c.den, fun p hp hB => ?_⟩
    obtain ⟨y, hy, e⟩ := h p hp (by omega)
    refine ⟨c * y, (R p hp).mul_mem (rat_mem_R c p hp (by omega)) hy, ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, e]
    ring

theorem mem_W {x : ℕ → ℚ} :
    x ∈ W ↔ ∃ B : ℕ, ∀ p (hp : p.Prime), B < p → ∃ y ∈ R p hp, x p = p * y :=
  Iff.rfl

/-- Sequences in `U` vanishing at `0`. -/
def V : Submodule ℚ (ℕ → ℚ) where
  carrier := {x | x 0 = 0 ∧ x ∈ U}
  zero_mem' := ⟨rfl, U.zero_mem⟩
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq] at *
    exact ⟨by simp [hx.1, hy.1], U.add_mem hx.2 hy.2⟩
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_ofPred_eq] at *
    exact ⟨by simp [hx.1], U.smul_mem c hx.2⟩

theorem mem_V {x : ℕ → ℚ} : x ∈ V ↔ x 0 = 0 ∧ x ∈ U := Iff.rfl

theorem linrec_mem_U {g : ℕ → ℚ} (hg : LinRec g) : g ∈ U := by
  obtain ⟨r, c, hc⟩ := hg
  rw [mem_U]
  refine ⟨(∑ i : Fin r, (c i).den) + (∑ n ∈ Finset.range r, (g n).den), fun p hp hB => ?_⟩
  have hcR : ∀ i, c i ∈ R p hp := by
    intro i
    apply rat_mem_R
    have := Finset.single_le_sum (f := fun j : Fin r => (c j).den)
      (fun j _ => Nat.zero_le _) (Finset.mem_univ i)

    omega
  have hinit : ∀ n < r, g n ∈ R p hp := by
    intro n hn
    apply rat_mem_R
    have := Finset.single_le_sum (f := fun j : ℕ => (g j).den)
      (fun j _ => Nat.zero_le _) (Finset.mem_range.mpr hn)

    omega
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < r
    · exact hinit n hn
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + r := ⟨n - r, by omega⟩
      rw [hc m]
      refine (R p hp).sum_mem fun i _ => (R p hp).mul_mem (hcR i) (ih _ ?_)
      have := i.isLt
      omega

theorem hmul_mem_U {g h : ℕ → ℚ} (hg : g ∈ U) (hh : h ∈ U) : hmul g h ∈ U := by
  rw [mem_U] at *
  obtain ⟨B1, h1⟩ := hg
  obtain ⟨B2, h2⟩ := hh
  refine ⟨max B1 B2, fun p hp hB n => ?_⟩
  simp only [hmul]
  exact (R p hp).sum_mem fun i _ => (R p hp).mul_mem
    ((R p hp).mul_mem (natCast_mem (R p hp) _) (h1 p hp (by omega) i))
    (h2 p hp (by omega) (n - i))

theorem hmul_mem_W {g h : ℕ → ℚ} (hg : g ∈ U) (hh : h ∈ U) (hg0 : g 0 = 0) (hh0 : h 0 = 0) :
    hmul g h ∈ W := by
  rw [mem_U] at hg hh
  rw [mem_W]
  obtain ⟨B1, h1⟩ := hg
  obtain ⟨B2, h2⟩ := hh
  refine ⟨max B1 B2, fun p hp hB => ?_⟩
  refine ⟨∑ i ∈ Finset.range (p + 1), ((p.choose i / p : ℕ) : ℚ) * g i * h (p - i), ?_, ?_⟩
  · exact (R p hp).sum_mem fun i _ => (R p hp).mul_mem
      ((R p hp).mul_mem (natCast_mem (R p hp) _) (h1 p hp (by omega) i))
      (h2 p hp (by omega) (p - i))
  · simp only [hmul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · simp [hg0]
    rcases eq_or_lt_of_le hi' with rfl | hilt
    · simp [hh0]
    have hd : p ∣ p.choose i := hp.dvd_choose_self hipos.ne' hilt
    have e : ((p.choose i : ℕ) : ℚ) = (p : ℚ) * ((p.choose i / p : ℕ) : ℚ) := by
      rw [← Nat.cast_mul, Nat.mul_div_cancel' hd]
    rw [e]
    ring

theorem npow1_le : npow ℚ 1 ≤ V := by
  have e : npow ℚ 1 = Submodule.span ℚ
      {x | ∃ g h, LinRec g ∧ g 0 = 0 ∧ h ∈ npow ℚ 0 ∧ x = hmul g h} := npow.eq_2 ℚ 0
  rw [e, Submodule.span_le]
  rintro x ⟨g, h, hg, hg0, hh, rfl⟩
  have hspan : Submodule.span ℚ {f : ℕ → ℚ | LinRec f} ≤ U :=
    Submodule.span_le.mpr fun f hf => linrec_mem_U hf
  rw [npow.eq_1] at hh
  have hhU : h ∈ U := hspan hh
  show hmul g h ∈ V
  rw [mem_V]
  refine ⟨?_, hmul_mem_U (linrec_mem_U hg) hhU⟩
  simp [hmul, hg0]

theorem npow2_le : npow ℚ 2 ≤ W := by
  have e : npow ℚ 2 = Submodule.span ℚ
      {x | ∃ g h, LinRec g ∧ g 0 = 0 ∧ h ∈ npow ℚ 1 ∧ x = hmul g h} := npow.eq_2 ℚ 1
  rw [e, Submodule.span_le]
  rintro x ⟨g, h, hg, hg0, hh, rfl⟩
  have hV := mem_V.mp (npow1_le hh)
  exact hmul_mem_W (linrec_mem_U hg) hV.2 hg0 hV.1

theorem mpow_of_vanish : ∀ (i : ℕ) (x : ℕ → ℚ), (∀ n < i, x n = 0) → x ∈ mpow ℚ i
  | 0, x, _ => by
    rw [mpow.eq_1]
    exact Submodule.mem_top
  | i + 1, x, hx => by
    rw [mpow.eq_2]
    apply Submodule.subset_span
    refine ⟨fun n => if n = 1 then 1 else 0, fun n => x (n + 1) / ((n : ℚ) + 1), by simp,
      mpow_of_vanish i _ (fun n hn => by simp [hx (n + 1) (by omega)]), ?_⟩
    funext n
    simp only [hmul]
    rcases n with _ | m
    · simp [hx 0 (by omega)]
    · rw [Finset.sum_eq_single 1]
      · have hm : ((m : ℚ) + 1) ≠ 0 := by positivity
        simp only [Nat.choose_one_right, Nat.add_sub_cancel]
        push_cast
        field_simp
      · intro b _ hb
        simp [hb]
      · intro h
        simp at h

/-- The witness: the indicator of `n ≥ i`. -/
def fw (i : ℕ) : ℕ → ℚ := fun n => if i ≤ n then 1 else 0

theorem fw_linrec (i : ℕ) : LinRec (fw i) := by
  refine ⟨i + 1, fun j => if (j : ℕ) = i then 1 else 0, fun n => ?_⟩
  rw [Fin.sum_univ_castSucc]
  have h0 : ∀ j : Fin i,
      (if ((Fin.castSucc j : Fin (i + 1)) : ℕ) = i then (1 : ℚ) else 0) = 0 := by
    intro j
    simp [j.isLt.ne]
  simp only [h0, zero_mul, Finset.sum_const_zero, zero_add, Fin.val_last, if_true, one_mul, fw]
  rw [if_pos (by omega), if_pos (by omega)]

theorem fw_vanish (i : ℕ) : ∀ n < i, fw i n = 0 := by
  intro n hn
  simp [fw, Nat.not_le.mpr hn]

theorem fw_not_mem_W (i : ℕ) : fw i ∉ W := by
  intro hW
  obtain ⟨B, hB⟩ := mem_W.mp hW
  obtain ⟨p, hp1, hp⟩ := Nat.exists_infinite_primes (B + i + 1)
  obtain ⟨y, hy, hxy⟩ := hB p hp (by omega)
  have h1 : fw i p = 1 := by
    simp only [fw]
    rw [if_pos (by omega)]
  rw [h1] at hxy
  have hy' : y = (p : ℚ)⁻¹ := eq_inv_of_mul_eq_one_right hxy.symm
  rw [mem_R, hy', Rat.inv_natCast_den_of_pos hp.pos] at hy
  exact hy (dvd_refl p)

end MO263964Disproof

open MO263964Disproof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_263964.main) := by
  intro h
  obtain ⟨_, h2⟩ := h ℚ
  obtain ⟨i, hi⟩ := h2 2
  exact fw_not_mem_W i (npow2_le (hi (fw i) (fw_linrec i) (mpow_of_vanish i (fw i) (fw_vanish i))))
