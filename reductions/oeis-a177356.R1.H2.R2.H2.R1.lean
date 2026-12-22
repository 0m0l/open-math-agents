import OMAReductions.R_oeis_a177356_R1_H2_R2

-- Credit: @Schnuffel356
namespace OMA.R_oeis_a177356_R1_H2_R2_H2_R1
open OMA.S_oeis_a177356

lemma state_le (b n s i : ℕ) (hs : s ≤ n) : rumorSeq b n s i ≤ i+n := by
  cases i with
  | zero => simpa [rumorSeq]
  | succ i => exact (Nat.mod_lt _ (by omega : 0 < i+1+n)).le

lemma digit_lt (b n s i : ℕ) (hb : 0 < b) (hs : s ≤ n) :
    b * rumorSeq b n s i / (i+1+n) < b := by
  apply (Nat.div_lt_iff_lt_mul (by omega)).2
  exact Nat.mul_lt_mul_of_pos_left (by have := state_le b n s i hs; omega) hb

-- The affine error grows by a factor b at every step with digit q.
lemma rigidity (b n s j l q : ℕ) (hb : 257 ≤ b) (hs : s ≤ n)
    (hl : 0 < l) (hsize : b^2 * (j+l+n+1) < b^l)
    (hd : ∀ i < l, b * rumorSeq b n s (j+i) / (j+i+1+n) = q) :
    rumorSeq b n s j = 0 := by
  have hq := digit_lt b n s (j+0) (by omega) hs
  rw [hd 0 hl] at hq
  let e (i : ℕ) : ℤ := (b-1 : ℤ) * ((b-1 : ℤ) * rumorSeq b n s (j+i) -
    (q : ℤ) * ((j : ℤ)+i+1+n)) - q
  have grow (i : ℕ) (hi : i ≤ l) : e i = (b : ℤ)^i * e 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h := Nat.mod_add_div (b * rumorSeq b n s (j+i)) (j+i+1+n)
      rw [hd i hi] at h
      change rumorSeq b n s (j+i+1) + (j+i+1+n)*q = b * rumorSeq b n s (j+i) at h
      have hh := congrArg (fun x : ℕ => (x : ℤ)) h
      push_cast at hh
      rw [pow_succ', mul_assoc, ← ih (by omega)]
      unfold e
      rw [← Nat.add_assoc j i 1]
      push_cast
      rw [show (rumorSeq b n s (j+i+1) : ℤ) = _ from eq_sub_of_add_eq hh]
      ring
  have hz : e 0 = 0 := by
    have hu := state_le b n s (j+l) hs
    have hp : (b : ℤ)^2 * (j+l+n+1 : ℤ) < (b : ℤ)^l := by exact_mod_cast hsize
    have h1 : (b-1 : ℤ)^2 * rumorSeq b n s (j+l) ≤ (b : ℤ)^2 * (j+l+n+1 : ℤ) :=
      mul_le_mul (by nlinarith) (by exact_mod_cast Nat.le_succ_of_le hu) (by positivity) (by positivity)
    have h2 : (b : ℤ) * q * (j+l+n+1 : ℤ) ≤ (b : ℤ)^2 * (j+l+n+1 : ℤ) :=
      mul_le_mul_of_nonneg_right (by rw [sq]; gcongr) (by positivity)
    have h3 : 0 ≤ (b-1 : ℤ) * q * (j+l+n+1 : ℤ) := by
      have : (0 : ℤ) ≤ b-1 := by omega
      positivity
    have h4 : 0 ≤ (q : ℤ) * (j+l+n : ℤ) := by positivity
    have h5 : 0 ≤ (b-1 : ℤ)^2 * rumorSeq b n s (j+l) := by positivity
    have he : -(b : ℤ)^l < e l ∧ e l < (b : ℤ)^l := by
      unfold e
      constructor <;> linarith
    rw [grow l le_rfl] at he
    have pp : (0 : ℤ) < (b : ℤ)^l := by positivity
    by_contra hn
    rcases lt_or_gt_of_ne hn with h | h
    · nlinarith [mul_le_mul_of_nonneg_left (show e 0 ≤ -1 by omega) pp.le]
    · nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ e 0 by omega) pp.le]
  simp only [e, Nat.cast_zero, add_zero, sub_eq_zero] at hz
  have aux (x : ℤ) (hx : (b-1 : ℤ)*x = q) : x = 0 ∨ x = 1 := by
    by_cases h : x ≤ 0
    · left; by_contra h'
      have hx' : x ≤ -1 := by omega
      have := mul_le_mul_of_nonneg_left hx' (by omega : (0 : ℤ) ≤ b-1)
      omega
    · right; by_contra h'
      have hx' : 2 ≤ x := by omega
      have := mul_le_mul_of_nonneg_left hx' (by omega : (0 : ℤ) ≤ b-1)
      omega
  rcases aux _ hz with h | h
  · rw [h, mul_zero] at hz
    rw [← hz, zero_mul, sub_zero] at h
    exact_mod_cast (mul_eq_zero.mp h).resolve_left (by omega)
  · rw [h, mul_one] at hz
    rw [← hz, ← mul_sub] at h
    have hh := Int.eq_one_of_mul_eq_one_right (by omega : (0 : ℤ) ≤ b-1) h
    omega

-- More than half the windows have constant low four bits.
def H1 : Prop :=
  ∀ (b n s : ℕ), 257 ≤ b → b ≤ n → 0 < s → s ≤ n →
    ∃ N : ℕ, ∀ L ≥ N, b^L / 2 < 2 * ((Finset.range (b^L / 2)).filter fun j =>
      ∀ i : Fin (L+2), (b * rumorSeq b n s (j+i.val) / (j+i.val+1+n)) % 16 =
        (b * rumorSeq b n s j / (j+1+n)) % 16).card

-- More than half the windows have constant remaining high bits.
def H2 : Prop :=
  ∀ (b n s : ℕ), 257 ≤ b → b ≤ n → 0 < s → s ≤ n →
    ∃ N : ℕ, ∀ L ≥ N, b^L / 2 < 2 * ((Finset.range (b^L / 2)).filter fun j =>
      ∀ i : Fin (L+2), (b * rumorSeq b n s (j+i.val) / (j+i.val+1+n)) / 16 =
        (b * rumorSeq b n s j / (j+1+n)) / 16).card

theorem main : H1 → H2 → OMA.R_oeis_a177356_R1_H2_R2.H2 := by
  intro low high b n s hb hn hs hsn
  obtain ⟨A, ha⟩ := low b n s hb hn hs hsn
  obtain ⟨B, hc⟩ := high b n s hb hn hs hsn
  let L := A+B+n+1
  let r := Finset.range (b^L / 2)
  let d := fun j => b * rumorSeq b n s j / (j+1+n)
  let u := r.filter fun j => ∀ i : Fin (L+2), d (j+i.val) % 16 = d j % 16
  let v := r.filter fun j => ∀ i : Fin (L+2), d (j+i.val) / 16 = d j / 16
  have hu : b^L / 2 < 2 * u.card := ha L (by unfold L; omega)
  have hv : b^L / 2 < 2 * v.card := hc L (by unfold L; omega)
  have hsub : u ∪ v ⊆ r := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hc' := Finset.card_le_card hsub
  rw [show r.card = b^L / 2 from Finset.card_range _] at hc'
  have hcard := Finset.card_union_add_card_inter u v
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < (u ∩ v).card by omega)
  obtain ⟨hju, hjv⟩ := Finset.mem_inter.mp hj
  obtain ⟨hr, hm⟩ := Finset.mem_filter.mp hju
  have hdiv := (Finset.mem_filter.mp hjv).2
  have hj' := Finset.mem_range.mp hr
  refine ⟨j, rigidity b n s j (L+2) (d j) hb hsn (by omega) ?_ ?_⟩
  · have bound (k : ℕ) : 10*k+1 ≤ b^k := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ]
        exact le_trans (by omega : 10*(k+1)+1 ≤ (10*k+1)*257) (Nat.mul_le_mul ih hb)
    rw [pow_add, Nat.mul_comm (b^L)]
    apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
    have := bound L
    have : n < L := by unfold L; omega
    omega
  · intro i hi
    change d (j+i) = d j
    have h₁ : d (j+i) % 16 = d j % 16 := hm ⟨i,hi⟩
    have h₂ : d (j+i) / 16 = d j / 16 := hdiv ⟨i,hi⟩
    omega

end OMA.R_oeis_a177356_R1_H2_R2_H2_R1

