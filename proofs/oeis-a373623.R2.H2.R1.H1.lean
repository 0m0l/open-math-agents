import OMAReductions.R_oeis_a373623_R2_H2_R1

/-
A linear wait for even entries of A373623. Give each even-to-even
transition unit mass, spread uniformly over forced earlier odd values.
Separate the diagonal by controlling prime, and order the off-diagonal
pairs by the size of the even output.
-/

open Finset OMA.S_oeis_a373623 OMA.R_oeis_a373623_R2

namespace EvenWait

lemma multiples (s : Finset ℕ) {p M : ℕ} (hp : 0 < p)
    (h : ∀ x ∈ s, 0 < x ∧ p ∣ x ∧ x ≤ M) : p * s.card ≤ M := by
  have H : s.card ≤ (Icc 1 (M / p)).card := by
    apply card_le_card_of_injOn (fun x => x / p)
    · intro x hx
      obtain ⟨hpos,hd,hl⟩ := h x hx
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hpos hd) hp, Nat.div_le_div_right hl⟩
    · intro x hx y hy he
      have e := congrArg (p * ·) (show x / p = y / p from he)
      rwa [Nat.mul_div_cancel' (h x hx).2.1, Nat.mul_div_cancel' (h y hy).2.1] at e
  rw [Nat.card_Icc, Nat.add_sub_cancel] at H
  exact (Nat.mul_le_mul_left p H).trans (Nat.mul_div_le M p)

/-- Half of each even output is labelled by a prime dividing it. All
smaller odd multiples of that prime are in the historical set O. -/
def Covers (E O : Finset ℕ) (c : ℕ → ℕ) : Prop :=
  ∀ i ∈ E, 0 < i ∧ (c i).Prime ∧ c i ∣ i ∧
    ∀ t : ℕ, c i * (2*t+1) < 2*i → c i * (2*t+1) ∈ O

def pool (E O : Finset ℕ) (c : ℕ → ℕ) (p : ℕ) : Finset ℕ :=
  O.filter fun z => 0 < z ∧ p ∣ z ∧ ∃ i ∈ E, c i = p ∧ z < 2*i

variable {E O : Finset ℕ} {c : ℕ → ℕ}

lemma capacity (H : Covers E O c) {i : ℕ} (hi : i ∈ E) :
    i ≤ c i * (pool E O c (c i)).card := by
  obtain ⟨_,hp,hd,force⟩ := H i hi
  have h : (range (i / c i)).card ≤ (pool E O c (c i)).card := by
    apply card_le_card_of_injOn (fun t => c i * (2*t+1))
    · intro t ht
      have ht' := mem_range.mp ht
      have hlt : c i * (2*t+1) < 2*i := by
        calc
          _ < c i * (2*(i / c i)) := Nat.mul_lt_mul_of_pos_left (by omega) hp.pos
          _ = _ := by rw [mul_left_comm, Nat.mul_div_cancel' hd]
      have := hp.pos
      exact mem_filter.mpr ⟨force t hlt, by positivity, dvd_mul_right _ _, i,hi,rfl,hlt⟩
    · intro x _ y _ e
      have := Nat.eq_of_mul_eq_mul_left hp.pos e
      omega
  rw [card_range] at h
  simpa only [Nat.mul_div_cancel' hd] using Nat.mul_le_mul_left (c i) h

lemma same (H : Covers E O c) {i : ℕ} (hi : i ∈ E) :
    (E.filter fun j => c j = c i).card ≤ (pool E O c (c i)).card := by
  have hp := (H i hi).2.1.pos
  apply Nat.le_of_mul_le_mul_left _ hp
  apply multiples _ hp
  intro j hj
  obtain ⟨hj,e⟩ := mem_filter.mp hj
  rw [← e]
  exact ⟨(H j hj).1,(H j hj).2.2.1,capacity H hj⟩

lemma overlap (H : Covers E O c) {i j : ℕ} (hi : i ∈ E) (hj : j ∈ E)
    (hne : c i ≠ c j) :
    i * (pool E O c (c i) ∩ pool E O c (c j)).card ≤
      2 * ((pool E O c (c i)).card * (pool E O c (c j)).card) := by
  have hp := (H i hi).2.1
  have hq := (H j hj).2.1
  have cp : (c i).Coprime (c j) := (Nat.coprime_primes hp hq).mpr hne
  have b : (c j * c i) * (pool E O c (c i) ∩ pool E O c (c j)).card ≤
      c j * (2 * (pool E O c (c j)).card) := by
    apply multiples _ (Nat.mul_pos hq.pos hp.pos)
    intro z hz
    obtain ⟨hz1,hz2⟩ := mem_inter.mp hz
    obtain ⟨_,hpos,hd,k,hk,e,hlt⟩ := mem_filter.mp hz2
    refine ⟨hpos, cp.symm.mul_dvd_of_dvd_of_dvd hd (mem_filter.mp hz1).2.2.1, ?_⟩
    have hc := capacity H hk
    rw [e] at hc
    rw [mul_left_comm]
    exact hlt.le.trans (Nat.mul_le_mul_left 2 hc)
  rw [mul_assoc] at b
  have bd := Nat.le_of_mul_le_mul_left b hq.pos
  refine (Nat.mul_le_mul_right _ (capacity H hi)).trans ?_
  rw [mul_comm (c i), mul_assoc, mul_left_comm 2]
  exact Nat.mul_le_mul_left _ bd

noncomputable def mass (A : Finset ℕ) (z : ℕ) : ℝ :=
  if z ∈ A then 1 / (A.card : ℝ) else 0

lemma mass_one {A : Finset ℕ} (hs : A ⊆ O) (ha : 0 < A.card) :
    ∑ z ∈ O, mass A z = 1 := by
  have e : O.filter (· ∈ A) = A := by ext; simp; exact fun h => hs h
  simp only [mass, ← sum_filter, e, sum_const, nsmul_eq_mul]
  field_simp

lemma mass_pair {A B : Finset ℕ} (ha : A ⊆ O) :
    ∑ z ∈ O, mass A z * mass B z =
      (↑(A ∩ B).card : ℝ) / ((A.card : ℝ) * B.card) := by
  have e : O.filter (· ∈ A ∩ B) = A ∩ B := by
    ext z
    simp only [mem_filter, mem_inter]
    exact and_iff_right_of_imp fun h => ha h.1
  have eq (z : ℕ) : mass A z * mass B z =
      if z ∈ A ∩ B then (1 : ℝ) / ((A.card : ℝ) * B.card) else 0 := by
    by_cases hx : z ∈ A <;> by_cases hy : z ∈ B <;> simp [mass,hx,hy,mul_comm]
  simp_rw [eq]
  rw [← sum_filter, e, sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]

lemma energy (H : Covers E O c) :
    ∑ z ∈ O, (∑ i ∈ E, mass (pool E O c (c i)) z)^2 ≤ 5 * (E.card : ℝ) := by
  let A := fun i => pool E O c (c i)
  let D (i j : ℕ) := if c j = c i then (1 : ℝ) / (A i).card else 0
  let B (i j : ℕ) := if j ≤ i then (2 : ℝ) / i else 0
  have pos (i : ℕ) (hi : i ∈ E) : 0 < ((A i).card : ℝ) := by
    have cp := capacity H hi
    have h : 0 < (A i).card := Nat.pos_of_mul_pos_left ((H i hi).1.trans_le cp)
    exact_mod_cast h
  have bd (i j : ℕ) (hi : i ∈ E) (hj : j ∈ E) (hne : c i ≠ c j) :
      (↑(A i ∩ A j).card : ℝ) / ((A i).card * ((A j).card : ℝ)) ≤ 2 / (i : ℝ) := by
    have hx : (0 : ℝ) < i := by exact_mod_cast (H i hi).1
    rw [div_le_div_iff₀ (mul_pos (pos i hi) (pos j hj)) hx, mul_comm _ (i : ℝ)]
    exact_mod_cast overlap H hi hj hne
  have rowD (i : ℕ) (hi : i ∈ E) : ∑ j ∈ E, D i j ≤ 1 := by
    simp only [D, ← sum_filter, sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
    rw [div_le_iff₀ (pos i hi), one_mul]
    exact_mod_cast same H hi
  have rowB (i : ℕ) (hi : i ∈ E) : ∑ j ∈ E, B i j ≤ 2 := by
    have hx : (0 : ℝ) < i := by exact_mod_cast (H i hi).1
    have le : (E.filter fun j => j ≤ i).card ≤ i := by
      have sub : E.filter (· ≤ i) ⊆ Icc 1 i :=
        fun j hj => mem_Icc.mpr ⟨(H j (mem_filter.mp hj).1).1,(mem_filter.mp hj).2⟩
      simpa using card_le_card sub
    simp only [B, ← sum_filter, sum_const, nsmul_eq_mul, ← mul_div_assoc]
    rw [div_le_iff₀ hx, mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) (by norm_num)
  have pair (i : ℕ) (hi : i ∈ E) (j : ℕ) (hj : j ∈ E) :
      ∑ z ∈ O, mass (A i) z * mass (A j) z ≤ D i j + B i j + B j i := by
    rw [mass_pair (show A i ⊆ O from filter_subset _ _)]
    have bn (x y : ℕ) : 0 ≤ B x y := by unfold B; split <;> positivity
    by_cases e : c j = c i
    · have eq : A j = A i := by simp only [A,e]
      rw [eq, inter_self, show D i j = 1 / ((A i).card : ℝ) from if_pos e]
      refine le_trans ?_ (le_add_of_nonneg_right (bn j i))
      refine le_trans ?_ (le_add_of_nonneg_right (bn i j))
      have := pos i hi
      apply le_of_eq
      field_simp
    · rw [show D i j = 0 from if_neg e, zero_add]
      rcases le_total j i with h|h
      · exact le_trans (by rw [show B i j = 2 / (i : ℝ) from if_pos h]; exact bd i j hi hj (Ne.symm e))
          (le_add_of_nonneg_right (bn j i))
      · refine le_trans ?_ (le_add_of_nonneg_left (bn i j))
        rw [show B j i = 2 / (j : ℝ) from if_pos h, inter_comm, mul_comm]
        exact bd j i hj hi e
  have hd : ∑ i ∈ E, ∑ j ∈ E, D i j ≤ (E.card : ℝ) := by
    simpa using sum_le_sum rowD
  have hb : ∑ i ∈ E, ∑ j ∈ E, B i j ≤ (E.card : ℝ) * 2 := by
    simpa using sum_le_sum rowB
  change ∑ z ∈ O, (∑ i ∈ E, mass (A i) z)^2 ≤ _
  simp_rw [sq, sum_mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ i ∈ E, ∑ j ∈ E, (D i j + B i j + B j i) := by
      apply sum_le_sum
      intro i hi
      rw [sum_comm]
      exact sum_le_sum (pair i hi)
    _ ≤ _ := by
      simp only [sum_add_distrib]
      rw [sum_comm (f := fun i j => B j i)]
      linarith

theorem packing (H : Covers E O c) : E.card ≤ 5 * O.card := by
  let f := fun z => ∑ i ∈ E, mass (pool E O c (c i)) z
  have total : ∑ z ∈ O, f z = (E.card : ℝ) := by
    unfold f
    rw [sum_comm]
    have eq (i : ℕ) (hi : i ∈ E) : ∑ z ∈ O, mass (pool E O c (c i)) z = 1 :=
      mass_one (filter_subset _ _) (Nat.pos_of_mul_pos_left ((H i hi).1.trans_le (capacity H hi)))
    simpa using sum_congr (s₂ := E) rfl eq
  have cauchy : (E.card : ℝ)^2 ≤ (O.card : ℝ) * ∑ z ∈ O, f z ^ 2 := by
    simpa [total] using sum_mul_sq_le_sq_mul_sq O (fun _ => (1 : ℝ)) f
  have h := cauchy.trans (mul_le_mul_of_nonneg_left (energy H) (Nat.cast_nonneg _))
  by_cases he : E.card = 0
  · simp [he]
  have hp : (0 : ℝ) < E.card := by positivity
  have he' : (E.card : ℝ) ≤ 5 * O.card := by nlinarith
  exact_mod_cast he'

noncomputable def v (k : ℕ) := (terms k).headD 0

/-- A prime shared with the odd target forces all smaller odd multiples. -/
lemma forced {K k i : ℕ} (hk : k < K) (he : Even (v k)) (hi : v (k+1) = 2*i) :
    ∃ p : ℕ, 0 < i ∧ p.Prime ∧ p ∣ i ∧ ∀ t : ℕ, p * (2*t+1) < 2*i →
      p * (2*t+1) ∈ ((range (K+1)).image v).filter Odd := by
  have hv : 2 < v (k+1) := head_gt_two _
  have sel := selected k
  have hg : 1 < (v (k+1)).gcd (target (terms k)) := sel.1.2.2
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (ne_of_gt hg)
  have hpt := hd.trans (Nat.gcd_dvd_right _ _)
  have hne : p ≠ 2 := by
    intro h
    rw [h] at hpt
    have e := Nat.dvd_iff_mod_eq_zero.mp hpt
    exact (invariant k).2.2 ((Nat.even_iff.mp he).trans e.symm)
  have hpi : p ∣ i := by
    have h := hd.trans (Nat.gcd_dvd_left _ _)
    rw [hi] at h
    exact (hp.dvd_mul.mp h).resolve_left fun h2 =>
      hne ((Nat.le_of_dvd (by decide : 0 < 2) h2).antisymm hp.two_le)
  refine ⟨p,by omega,hp,hpi,?_⟩
  intro t hl
  let z := p * (2*t+1)
  have ho : Odd z := (hp.odd_of_ne_two hne).mul ⟨t,rfl⟩
  have hpd : p ∣ z := dvd_mul_right _ _
  have hpos : 0 < z := Nat.mul_pos hp.pos (by omega)
  have hm : z ∈ terms k := by
    by_contra h
    have hg' := hp.one_lt.trans_le
      (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hpos) (Nat.dvd_gcd hpd hpt))
    have le : v (k+1) ≤ z := sel.2 ⟨hpos,h,hg'⟩
    change z < 2*i at hl
    omega
  refine mem_filter.mpr ⟨?_,ho⟩
  have hz := Nat.le_of_dvd hpos hpd
  have hp2 := hp.two_le
  have hodd := Nat.odd_iff.mp ho
  rcases mem_terms.mp hm with h|h|⟨j,hj,e⟩
  · omega
  · omega
  · exact mem_image.mpr ⟨j,mem_range.mpr (by omega),e⟩

lemma double_even (K : ℕ) :
    ((range K).filter fun k => Even (v k) ∧ Even (v (k+1))).card ≤
      5 * (((range (K+1)).image v).filter Odd).card := by
  let T := (range K).filter fun k => Even (v k) ∧ Even (v (k+1))
  let f := fun k => v (k+1) / 2
  let E := T.image f
  let O := ((range (K+1)).image v).filter Odd
  have eq (k : ℕ) (hk : k ∈ T) : v (k+1) = 2 * f k :=
    (Nat.mul_div_cancel' (even_iff_two_dvd.mp (mem_filter.mp hk).2.2)).symm
  have inj : Set.InjOn f T := by
    intro i hi j hj he
    have e : v (i+1) = v (j+1) := by rw [eq i hi, eq j hj, he]
    exact Nat.succ.inj (v_inj e)
  have h (i : ℕ) (hi : i ∈ E) : ∃ p : ℕ, 0 < i ∧ p.Prime ∧ p ∣ i ∧
      ∀ t : ℕ, p * (2*t+1) < 2*i → p * (2*t+1) ∈ O := by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
    exact forced (mem_range.mp (mem_filter.mp hk).1) (mem_filter.mp hk).2.1 (eq k hk)
  choose! c hc using h
  have hh : Covers E O c := hc
  have fin := packing hh
  unfold E at fin
  rw [card_image_iff.mpr inj] at fin
  exact fin

/-- Until m appears, each odd head is followed by a different number
strictly between 3 and m. -/
lemma after_odd {K m : ℕ} (hm : 4 ≤ m) (he : Even m) (miss : m ∉ terms K) :
    ((range K).filter fun k => Odd (v k)).card ≤ m-4 := by
  have sub : Set.MapsTo (fun k => v (k+1))
      (↑((range K).filter fun k => Odd (v k)) : Set ℕ) (Ico 4 m : Finset ℕ) := by
    intro k hk
    obtain ⟨hk,ho⟩ := mem_filter.mp hk
    have hlt := mem_range.mp hk
    have ht : 2 ∣ target (terms k) := by
      have h := (invariant k).2.2
      have e := Nat.odd_iff.mp ho
      unfold v at e
      apply Nat.dvd_iff_mod_eq_zero.mpr
      omega
    have hm' : m ∉ terms k := by
      intro mem
      apply miss
      rw [mem_terms] at mem ⊢
      rcases mem with a|a|⟨j,hj,h⟩
      · exact Or.inl a
      · exact Or.inr (Or.inl a)
      · exact Or.inr (Or.inr ⟨j,by omega,h⟩)
    have hg : 1 < m.gcd (target (terms k)) := Nat.le_of_dvd
      (Nat.gcd_pos_of_pos_left _ (by omega : 0 < m)) (Nat.dvd_gcd (even_iff_two_dvd.mp he) ht)
    have hle : v (k+1) ≤ m := (selected k).2 ⟨by omega,hm',hg⟩
    have ne : v (k+1) ≠ m := fun e => miss (e ▸ (show v (k+1) ∈ terms K from past (by omega)))
    have h3 : v (k+1) ≠ 3 := by
      intro e
      have h0 : v 0 = 3 := rfl
      have h := v_inj (e.trans h0.symm)
      omega
    have gt : 2 < v (k+1) := head_gt_two _
    exact mem_Ico.mpr ⟨show 4 ≤ v (k+1) by omega,lt_of_le_of_ne hle ne⟩
  have b := card_le_card_of_injOn _ sub (fun _ _ _ _ e => Nat.succ.inj (v_inj e))
  rwa [Nat.card_Ico] at b

theorem wait_bound (m : ℕ) (he : Even m) (hm : 4 ≤ m) :
    ∃ n, 1 ≤ n ∧ n ≤ 7*(m-3)+3 ∧ a n = m := by
  let K := 7*(m-3)
  by_cases mem : m ∈ terms K
  · rcases mem_terms.mp mem with h|h|⟨j,hj,e⟩
    · omega
    · omega
    · exact ⟨j+3,by omega,Nat.add_le_add_right hj 3,(a_tail j).trans e⟩
  let U := (range K).filter fun k => Odd (v k)
  let O := ((range (K+1)).image v).filter Odd
  let V := (range K).filter fun k => Odd (v (k+1))
  let T := (range K).filter fun k => Even (v k) ∧ Even (v (k+1))
  have hu : U.card ≤ m-4 := after_odd hm he mem
  have ho : O.card ≤ m-3 := by
    have ss : O ⊆ insert (v K) (U.image v) := by
      intro z hz
      obtain ⟨hz,od⟩ := mem_filter.mp hz
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
      have h := mem_range.mp hk
      by_cases e : k = K
      · exact mem_insert.mpr (Or.inl (congrArg v e))
      · exact mem_insert.mpr (Or.inr (mem_image.mpr
          ⟨k,mem_filter.mpr ⟨mem_range.mpr (by omega),od⟩,rfl⟩))
    have b := (card_le_card ss).trans (card_insert_le _ _)
    have d : (U.image v).card ≤ U.card := card_image_le
    omega
  have hv : V.card ≤ O.card := by
    apply card_le_card_of_injOn (fun k => v (k+1))
    · intro k hk
      obtain ⟨h,od⟩ := mem_filter.mp hk
      have hlt := mem_range.mp h
      exact mem_filter.mpr ⟨mem_image.mpr ⟨k+1,mem_range.mpr (by omega),rfl⟩,od⟩
    · exact fun i _ j _ e => Nat.succ.inj (v_inj e)
  have ht : T.card ≤ 5 * O.card := double_even K
  have cover : range K ⊆ (U ∪ V) ∪ T := by
    intro k hk
    simp only [U,V,T,mem_union,mem_filter,hk,true_and,Nat.even_iff,Nat.odd_iff]
    omega
  have bound := (card_le_card cover).trans (card_union_le _ _)
  have uv := card_union_le U V
  rw [card_range] at bound
  omega

end EvenWait

theorem OMA.solution : OMA.R_oeis_a373623_R2_H2_R1.H1 := by
  intro m he hm
  obtain ⟨n,h,hb,e⟩ := EvenWait.wait_bound m he hm
  exact ⟨n,h,by omega,e⟩

