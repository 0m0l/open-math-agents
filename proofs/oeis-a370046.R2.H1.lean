import OMAReductions.R_oeis_a370046_R2

/-!
# A missing binary block forces growth of the running sum

The closure of the greedy history under binary substrings and the counting
argument for aligned binary blocks are from @thehalvo's public A370046 desk
notes. Applying that count to the smallest half of a finite history yields
a power lower bound for its sum.
-/

open OMA.S_oeis_a370046 OMA.R_oeis_a370046_R2

namespace A370046PowerGap

open OMA.S_oeis_a370046 renaming next → pick

private theorem earlier_of_infix {m k : ℕ} (hm : 0 < m) (hlt : m < pick (terms k))
    (hinf : (bin m).IsInfix (bin (pick (terms k)))) : m ∈ terms k := by
  by_contra h
  have hle := (least_at k).2 ⟨hm, h, hinf.trans (least_at k).1.2.2⟩
  omega

private theorem digits_prefix (x d : ℕ) : (bin (x / 2^d)).IsPrefix (bin x) := by
  have one (x : ℕ) : (bin (x/2)).IsPrefix (bin x) := by
    by_cases h : x=0
    · simp [h]
    · unfold bin
      conv_rhs => rw [Nat.digits_eq_cons_digits_div (by decide : 1<2) h, List.reverse_cons]
      exact List.prefix_append _ _
  induction d generalizing x with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
    exact (ih (x/2)).trans (one x)

private theorem closed_history {k m x : ℕ} (hm : 0 < m) (hle : m ≤ x)
    (hbits : (bin m).IsInfix (bin x)) (hx : x ∈ terms k) : m ∈ terms k := by
  induction k with
  | zero =>
    simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    omega
  | succ k ih =>
    rcases List.mem_cons.mp hx with heq | hold
    · subst x
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact heq ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (earlier_of_infix hm hlt hbits)
    · exact List.mem_cons_of_mem _ (ih hold)

private def blockBase (m : ℕ) := 2^(Nat.digits 2 m).length

private theorem aligned_infix {m x j : ℕ} (h : x / blockBase m ^ j % blockBase m = m) :
    (bin m).IsInfix (bin x) := by
  let y := x / blockBase m ^ j
  have hy : m + blockBase m * (y / blockBase m) = y := by
    calc
      _ = y % blockBase m + blockBase m * (y / blockBase m) := by rw [h]
      _ = y := Nat.mod_add_div _ _
  have hd := Nat.digits_append_digits (b := 2) (m := y / blockBase m) (n := m) (by decide)
  change _ = Nat.digits 2 (m + blockBase m * (y / blockBase m)) at hd
  rw [hy] at hd
  have hfirst : (bin m).IsSuffix (bin y) := by
    unfold bin
    rw [← hd, List.reverse_append]
    exact List.suffix_append _ _
  have hsecond : (bin y).IsPrefix (bin x) := by
    dsimp [y, blockBase]
    rw [← pow_mul]
    apply digits_prefix
  exact hfirst.isInfix.trans hsecond.isInfix

private noncomputable def avoids (B m r : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (B^r)).filter (fun x => ∀ j < r, x / B^j % B ≠ m)

private theorem avoids_card {B m : ℕ} (hB : 1 < B) (hm : m < B) (r : ℕ) :
    (avoids B m r).card ≤ (B-1)^r := by
  classical
  induction r with
  | zero => simp [avoids]
  | succ r ih =>
    let split := fun x : ℕ => (x / B, x % B)
    have hinj : Function.Injective split := by
      intro x y heq
      have hq := congrArg Prod.fst heq
      have hr := congrArg Prod.snd heq
      change x / B = y / B at hq
      change x % B = y % B at hr
      calc
        x = x % B + B * (x / B) := (Nat.mod_add_div _ _).symm
        _ = y % B + B * (y / B) := by rw [hq,hr]
        _ = y := Nat.mod_add_div _ _
    have hsub : (avoids B m (r+1)).image split ⊆
        (avoids B m r) ×ˢ ((Finset.range B).erase m) := by
      intro v hv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨hsize, havoid⟩ := Finset.mem_filter.mp hx
      have hlt := Finset.mem_range.mp hsize
      apply Finset.mem_product.mpr
      constructor
      · apply Finset.mem_filter.mpr
        constructor
        · apply Finset.mem_range.mpr
          apply (Nat.div_lt_iff_lt_mul (by omega : 0 < B)).2
          simpa [pow_succ] using hlt
        · intro j hj
          have h := havoid (j+1) (by omega)
          change x / B / B^j % B ≠ m
          simpa [Nat.div_div_eq_div_mul, pow_succ'] using h
      · apply Finset.mem_erase.mpr
        exact ⟨by simpa [split] using havoid 0 (Nat.zero_lt_succ r),
          Finset.mem_range.mpr (Nat.mod_lt _ (by omega))⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_product,
      Finset.card_erase_of_mem (Finset.mem_range.mpr hm), Finset.card_range] at hc
    exact hc.trans (by simpa [pow_succ] using Nat.mul_le_mul_right (B-1) ih)

private noncomputable def attainedBelow (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range N).filter fun x => ∃ k, x ∈ terms k

private theorem missing_card_bound {m : ℕ} (hm : 0 < m) (hmiss : ∀ k, m ∉ terms k) (r : ℕ) :
    (attainedBelow (blockBase m ^ r)).card ≤ (blockBase m - 1)^r := by
  classical
  have hmb : m < blockBase m := Nat.lt_base_pow_length_digits (by decide)
  apply le_trans _ (avoids_card (by omega) hmb r)
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hsize, k, hterm⟩ := Finset.mem_filter.mp hx
  apply Finset.mem_filter.mpr
  refine ⟨hsize, ?_⟩
  intro j _ hdigit
  have hle : m ≤ x := calc
    m = x / blockBase m ^ j % blockBase m := hdigit.symm
    _ ≤ x / blockBase m ^ j := Nat.mod_le _ _
    _ ≤ x := Nat.div_le_self _ _
  exact hmiss k (closed_history hm hle (aligned_infix hdigit) hterm)

private theorem binomial_lower (A r : ℕ) : (A+r)*A^r ≤ A*(A+1)^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, pow_succ]
    calc
      _ ≤ ((A+r)*A^r)*(A+1) := by nlinarith [Nat.zero_le (r*A^r)]
      _ ≤ (A*(A+1)^r)*(A+1) := Nat.mul_le_mul_right _ ih
      _ = _ := by ring

private theorem history_shape (k : ℕ) : (terms k).Nodup ∧ (terms k).length = k+2 := by
  induction k with
  | zero => decide
  | succ k ih => exact ⟨List.nodup_cons.mpr ⟨(least_at k).1.2.1, ih.1⟩, by simpa [terms] using ih.2⟩

private theorem count_cost (T : Finset ℕ) (A B r : ℕ) (hhalf : 2 * A ^ r ≤ T.card)
    (hsmall : (T.filter (· < B ^ r)).card ≤ A ^ r) :
    T.card * B ^ r ≤ 2 * ∑ i ∈ T, i := by
  let U := T.filter (fun i => ¬ i < B ^ r)
  have hsplit := Finset.card_filter_add_card_filter_not (s := T) (fun i => i < B ^ r)
  have hbig : T.card ≤ 2 * U.card := by dsimp [U]; omega
  have hcost : U.card * B^r ≤ ∑ i ∈ T, i := by
    calc
      U.card * B^r = ∑ _ ∈ U, B^r := by simp
      _ ≤ ∑ i ∈ U, i := Finset.sum_le_sum fun i hi => Nat.le_of_not_gt (Finset.mem_filter.mp hi).2
      _ ≤ ∑ i ∈ T, i := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  calc
    T.card * B^r ≤ (2 * U.card) * B^r := Nat.mul_le_mul_right _ hbig
    _ = 2 * (U.card * B^r) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 2 hcost

private theorem power_gap_from_thinness (T : Finset ℕ) (A B d : ℕ) (hA : 1 < A) (hn : 2 ≤ T.card)
    (hgap : A^(d+1) ≤ B^d)
    (hthin : ∀ r, (T.filter (· < B^r)).card ≤ A^r) :
    T.card ^ (2*d+1) ≤ ((2*A)^(d+1) * 2^d) * (∑ i ∈ T, i)^d := by
  let n := T.card
  let S := ∑ i ∈ T, i
  let r := Nat.log A (n/2)
  have h₂ : 0 < n / 2 := by dsimp [n]; omega
  have hlo : 2*A^r ≤ n := by
    have h := Nat.pow_log_le_self A (Nat.ne_of_gt h₂)
    change A^r ≤ n/2 at h
    omega
  have hhi : n ≤ (2*A) * A^r := by
    have h := Nat.lt_pow_succ_log_self hA (n/2)
    change n/2 < A^(r+1) at h
    rw [pow_succ] at h
    nlinarith [Nat.mod_add_div n 2, Nat.mod_lt n (by decide : 0<2)]
  have hc : n*B^r ≤ 2*S := count_cost T A B r hlo (hthin r)
  have hh : (A^r)^(d+1) ≤ (B^r)^d := by
    calc
      (A^r)^(d+1) = (A^(d+1))^r := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ ≤ (B^d)^r := Nat.pow_le_pow_left hgap _
      _ = (B^r)^d := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  change n^(2*d+1) ≤ ((2*A)^(d+1) * 2^d) * S^d
  calc
    n^(2*d+1) = n^d * n^(d+1) := by rw [← pow_add]; congr 1; omega
    _ ≤ n^d * ((2*A)*A^r)^(d+1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hhi _)
    _ = (2*A)^(d+1) * (n^d * (A^r)^(d+1)) := by rw [mul_pow]; ring
    _ ≤ (2*A)^(d+1) * (n^d * (B^r)^d) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hh)
    _ = (2*A)^(d+1) * (n*B^r)^d := by rw [mul_pow n (B^r) d]
    _ ≤ (2*A)^(d+1) * (2*S)^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc _)
    _ = _ := by rw [mul_pow]; ring

end A370046PowerGap

open A370046PowerGap

theorem OMA.solution : OMA.R_oeis_a370046_R2.H1 := by
  intro m hm hmiss
  classical
  let B := blockBase m
  let A := B-1
  have hmb : m < B := Nat.lt_base_pow_length_digits (by decide)
  have hne : m ≠ 1 := by rintro rfl; exact hmiss 0 (by decide)
  have hA : 1 < A := by dsimp [A]; omega
  have hAB : A+1 = B := by dsimp [A]; omega
  let d := A*A
  have hd : 0 < d := by dsimp [d]; positivity
  have hgap : A^(d+1) ≤ B^d := by
    have hh := binomial_lower A d
    rw [hAB] at hh
    have h : A * A^(d+1) ≤ A * B^d := by
      calc
        A * A^(d+1) = d * A^d := by dsimp [d]; rw [pow_succ]; ring
        _ ≤ (A+d)*A^d := by gcongr; omega
        _ ≤ _ := hh
    exact (Nat.le_of_mul_le_mul_left h (by omega))
  refine ⟨d, hd, (2*A)^(d+1) * 2^d, by positivity, ?_⟩
  intro k
  let T := (terms k).toFinset
  have hsize : T.card = k+2 := (List.toFinset_card_of_nodup (history_shape k).1).trans (history_shape k).2
  have hsum : (∑ i ∈ T, i) = (terms k).sum := by
    simpa [T] using List.sum_toFinset id (history_shape k).1
  have hthin (r : ℕ) : (T.filter (· < B^r)).card ≤ A^r := by
    apply le_trans _ (missing_card_bound hm hmiss r)
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hxT,hxlt⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hxlt, k, List.mem_toFinset.mp hxT⟩
  simpa only [hsize, hsum] using power_gap_from_thinness T A B d hA (by omega) hgap hthin
