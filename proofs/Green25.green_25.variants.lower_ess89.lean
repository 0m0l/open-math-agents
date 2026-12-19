import FormalConjectures.GreensOpenProblems.«25»

open Finset

namespace OMA.G25

private lemma pairs_cnt (A : Finset ℕ) (M : ℕ) (hA : A ⊆ range M) :
    2 * ∑ d ∈ Ico 1 M, (A.filter (· + d ∈ A)).card = A.card * (A.card - 1) := by
  have h1 : ∑ d ∈ Ico 1 M, (A.filter (· + d ∈ A)).card = ∑ a ∈ A, (A.filter (a < ·)).card := by
    simp only [card_filter]; rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [← card_filter, ← card_filter]
    refine card_bij (fun d _ => a + d) (fun d hd => by simp only [mem_filter, mem_Ico] at hd ⊢; exact ⟨hd.2, by omega⟩)
      (fun _ _ _ _ h => by omega) fun b hb => ?_
    simp only [mem_filter] at hb; have := mem_range.1 (hA hb.1)
    exact ⟨b - a, by simp only [mem_filter, mem_Ico]; exact ⟨⟨by omega, by omega⟩, by rw [show a + (b - a) = b by omega]; exact hb.1⟩, by omega⟩
  have h2 : ∑ a ∈ A, (A.filter (a < ·)).card = ∑ b ∈ A, (A.filter (· < b)).card := by simp only [card_filter]; rw [sum_comm]
  have h3 a (ha : a ∈ A) : (A.filter (a < ·)).card + (A.filter (· < a)).card = A.card - 1 := by
    have := card_filter_add_card_filter_not (s := A.erase a) (a < ·)
    rw [card_erase_of_mem ha] at this; rw [← this]
    exact congrArg₂ (· + ·) (congrArg card (by ext b; simp only [mem_filter, mem_erase]; exact ⟨fun ⟨h1, h2⟩ => ⟨⟨by omega, h1⟩, h2⟩, fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩⟩))
      (congrArg card (by ext b; simp only [mem_filter, mem_erase]; exact ⟨fun ⟨h1, h2⟩ => ⟨⟨by omega, h1⟩, by omega⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h2, by omega⟩⟩))
  have h4 : ∑ a ∈ A, ((A.filter (a < ·)).card + (A.filter (· < a)).card) = A.card * (A.card - 1) := by rw [sum_congr rfl h3]; simp
  rw [sum_add_distrib, ← h2] at h4; rw [h1]; omega

private lemma cube (R : ℕ) : ∀ (r : ℕ) (A F : Finset ℕ) (M : ℕ), 0 < M → A ⊆ range M → F.card + r ≤ R →
    (4 * R + 6) * (8 * M) ^ (2 ^ r - 1) ≤ A.card ^ (2 ^ r) →
    ∃ (x : ℕ) (ds : ℕ → ℕ), (∀ i < r, 0 < ds i ∧ ds i ∉ F) ∧ Set.InjOn ds (Set.Iio r) ∧
      ∀ I ⊆ range r, x + ∑ i ∈ I, ds i ∈ A := by
  intro r; induction r with
  | zero =>
    intro A F M _ _ _ h; simp only [pow_zero, Nat.sub_self, pow_one, mul_one] at h
    obtain ⟨x, hx⟩ := card_pos.1 (by omega : 0 < A.card)
    exact ⟨x, fun _ => 1, by simp, by simp [Set.InjOn], fun I hI => by simp [show I = ∅ by simpa using hI, hx]⟩
  | succ r ih =>
    intro A F M hM hA hF h
    set n := A.card; set q := 2 ^ r
    have hq : 0 < q := by positivity
    rw [show 2 ^ (r + 1) = 2 * q by rw [pow_succ]; ring] at h
    have hnM : n ≤ M := by simpa using card_le_card hA
    have hK : 4 * R + 6 ≤ n := by
      by_contra! hlt
      have h1 : n ^ (2 * q) ≤ n * (8 * M) ^ (2 * q - 1) := by
        rw [show 2 * q = (2 * q - 1) + 1 by omega, pow_succ, mul_comm]
        exact Nat.mul_le_mul_left n (Nat.pow_le_pow_left (hnM.trans (by omega)) _)
      have := Nat.le_of_mul_le_mul_right (h.trans h1) (pow_pos (by omega : 0 < 8 * M) _); omega
    have hpc := pairs_cnt A M hA
    let c d := (A.filter (· + d ∈ A)).card
    let G := (Ico 1 M).filter fun d => n * (n - 1) ≤ 4 * M * c d
    have hbad : 4 * ∑ d ∈ (Ico 1 M).filter (fun d => ¬ (n * (n - 1) ≤ 4 * M * c d)), c d ≤ n * (n - 1) := by
      have h1 : 4 * M * ∑ d ∈ (Ico 1 M).filter (fun d => ¬ (n * (n - 1) ≤ 4 * M * c d)), c d ≤ M * (n * (n - 1)) := by
        rw [mul_sum]
        calc _ ≤ ∑ _ ∈ (Ico 1 M).filter (fun d => ¬ (n * (n - 1) ≤ 4 * M * c d)), (n * (n - 1)) :=
              sum_le_sum fun d hd => by simp only [mem_filter] at hd; omega
          _ ≤ M * (n * (n - 1)) := by
              rw [sum_const, smul_eq_mul]
              exact Nat.mul_le_mul_right _ ((card_le_card (filter_subset _ _)).trans (by simp))
      exact Nat.le_of_mul_le_mul_left (by nlinarith : M * (4 * ∑ d ∈ (Ico 1 M).filter (fun d => ¬ (n * (n - 1) ≤ 4 * M * c d)), c d) ≤ M * (n * (n - 1))) hM
    have hsplit := sum_filter_add_sum_filter_not (Ico 1 M) (fun d => n * (n - 1) ≤ 4 * M * c d) c
    have hGs : n * (n - 1) ≤ 4 * ∑ d ∈ G, c d := by change 2 * ∑ d ∈ Ico 1 M, c d = n * (n - 1) at hpc; dsimp [G] at *; omega
    have hGs2 : ∑ d ∈ G, c d ≤ G.card * n := (sum_le_sum (g := fun _ => n) fun d _ => card_le_card (filter_subset _ _)).trans_eq (by simp)
    have hGc : 4 * R + 2 ≤ 4 * G.card := by
      have := Nat.le_of_mul_le_mul_left (show n * (n - 1) ≤ n * (4 * G.card) by nlinarith) (by omega); omega
    obtain ⟨d, hdG, hdF⟩ : ∃ d ∈ G, d ∉ F := by by_contra! hno; have := card_le_card hno; omega
    obtain ⟨hdI, hdc⟩ := mem_filter.1 hdG; obtain ⟨hd1, _⟩ := mem_Ico.1 hdI
    let A' := A.filter (· + d ∈ A)
    have hF' : (insert d F).card + r ≤ R := by have := card_insert_le d F; omega
    have hn8 : n * n ≤ 8 * M * c d := by
      have : n * n ≤ 2 * (n * (n - 1)) := by
        have : n = n - 1 + 1 := by omega
        nlinarith
      nlinarith
    have hIH : (4 * R + 6) * (8 * M) ^ (q - 1) ≤ A'.card ^ q := by
      have h1 : (n * n) ^ q ≤ (8 * M * c d) ^ q := Nat.pow_le_pow_left hn8 _
      have h2 : n ^ (2 * q) = (n * n) ^ q := by rw [pow_mul']; ring_nf
      have h4 : (8 * M) ^ (2 * q - 1) = (8 * M) ^ (q - 1) * (8 * M) ^ q := by rw [← pow_add]; congr 1; omega
      have hle : (4 * R + 6) * (8 * M) ^ (q - 1) * (8 * M) ^ q ≤ (c d) ^ q * (8 * M) ^ q := calc
        _ = (4 * R + 6) * (8 * M) ^ (2 * q - 1) := by rw [h4]; ring
        _ ≤ n ^ (2 * q) := h
        _ ≤ (8 * M) ^ q * (c d) ^ q := by rw [h2]; exact h1.trans_eq (mul_pow _ _ _)
        _ = _ := by ring
      exact Nat.le_of_mul_le_mul_right hle (pow_pos (by omega : 0 < 8 * M) _)
    obtain ⟨x, ds', h1, h2, h3⟩ := ih A' (insert d F) M hM ((filter_subset _ _).trans hA) hF' hIH
    refine ⟨x, fun i => if i = r then d else ds' i, fun i hi => ?_, fun i hi j hj hij => ?_, fun I hI => ?_⟩
    · by_cases hir : i = r
      · simp only [hir, if_true]; exact ⟨by omega, hdF⟩
      · simp only [hir, if_false]; exact ⟨(h1 i (by omega)).1, fun hh => (h1 i (by omega)).2 (mem_insert_of_mem hh)⟩
    · simp only [Set.mem_Iio] at hi hj
      by_cases hir : i = r <;> by_cases hjr : j = r
      · omega
      · simp only [hir, hjr, if_true, if_false] at hij; exact False.elim ((h1 j (by omega)).2 (hij ▸ mem_insert_self _ _))
      · simp only [hir, hjr, if_true, if_false] at hij; exact False.elim ((h1 i (by omega)).2 (hij.symm ▸ mem_insert_self _ _))
      · simp only [hir, hjr, if_false] at hij; exact h2 (by simp; omega) (by simp; omega) hij
    · by_cases hrI : r ∈ I
      · have hJ : I.erase r ⊆ range r := fun i hi => by
          have := mem_range.1 (hI (mem_of_mem_erase hi)); have := ne_of_mem_erase hi; simp only [mem_range]; omega
        have hs : ∑ i ∈ I, (if i = r then d else ds' i) = d + ∑ i ∈ I.erase r, ds' i := by
          rw [← add_sum_erase I _ hrI, if_pos rfl]; exact congrArg (d + ·) (sum_congr rfl fun i hi => by simp [ne_of_mem_erase hi])
        rw [hs, show x + (d + ∑ i ∈ I.erase r, ds' i) = x + ∑ i ∈ I.erase r, ds' i + d by ring]
        exact (mem_filter.1 (h3 _ hJ)).2
      · have hJ : I ⊆ range r := fun i hi => by
          have := mem_range.1 (hI hi); have : i ≠ r := fun h => hrI (h ▸ hi); simp only [mem_range]; omega
        rw [show ∑ i ∈ I, (if i = r then d else ds' i) = ∑ i ∈ I, ds' i from sum_congr rfl fun i hi => by simp [show i ≠ r from fun h => hrI (h ▸ hi)]]
        exact filter_subset _ _ (h3 _ hJ)

private lemma key (N k : ℕ) (hN5 : 5 ≤ N) (hnum : (4 * (k + 1) + 6) * 24 ^ (2 ^ (k + 1)) ≤ N + 1)
    (P : Finpartition (Icc 1 N)) (hk : P.parts.card = k) (hS : 10 * (P.parts.biUnion Finset.restrictedSumset).card < N) : False := by
  let S := P.parts.biUnion Finset.restrictedSumset; let R := k + 1
  let A := (range (N + 1)).filter fun m => Even m ∧ m ∉ S
  have hAc : N + 1 ≤ 3 * A.card := by
    have h1 : ((range (N / 2 + 1)).image (2 * ·)).card = N / 2 + 1 := by
      rw [card_image_of_injective _ fun _ _ h => by simpa using h]; simp
    have h2 := le_card_sdiff S ((range (N / 2 + 1)).image (2 * ·))
    have h3 : ((range (N / 2 + 1)).image (2 * ·)) \ S ⊆ A := fun m hm => by
      simp only [mem_sdiff, mem_image, mem_range] at hm; obtain ⟨⟨i, hi, rfl⟩, hmS⟩ := hm
      exact mem_filter.2 ⟨mem_range.2 (by omega), ⟨i, by ring⟩, hmS⟩
    have := card_le_card h3; change 10 * S.card < N at hS; omega
  have hineq : (4 * R + 6) * (8 * (N + 1)) ^ (2 ^ R - 1) ≤ A.card ^ (2 ^ R) := by
    set q := 2 ^ R; have hq : 0 < q := by positivity
    have e1 : (8 * (N + 1)) ^ (q - 1) * 3 ^ q ≤ 24 ^ q * (N + 1) ^ (q - 1) := by
      have t1 : (8 * (N + 1)) ^ (q - 1) * 3 ^ q = 8 ^ (q - 1) * 3 ^ (q - 1) * 3 * (N + 1) ^ (q - 1) := by
        rw [mul_pow, show 3 ^ q = 3 ^ (q - 1) * 3 by rw [← pow_succ]; congr 1; omega]; ring
      have t2 : 24 ^ q = 8 ^ (q - 1) * 3 ^ (q - 1) * 24 := by
        rw [show 24 ^ q = 24 ^ (q - 1) * 24 by rw [← pow_succ]; congr 1; omega, show (24 : ℕ) = 8 * 3 by norm_num, mul_pow]
      rw [t1, t2]; nlinarith [Nat.zero_le (8 ^ (q - 1) * 3 ^ (q - 1) * (N + 1) ^ (q - 1))]
    have h1 : (4 * R + 6) * (8 * (N + 1)) ^ (q - 1) * 3 ^ q ≤ (N + 1) ^ q := calc
      _ = (4 * R + 6) * ((8 * (N + 1)) ^ (q - 1) * 3 ^ q) := by ring
      _ ≤ (4 * R + 6) * (24 ^ q * (N + 1) ^ (q - 1)) := Nat.mul_le_mul_left _ e1
      _ = ((4 * R + 6) * 24 ^ q) * (N + 1) ^ (q - 1) := by ring
      _ ≤ (N + 1) * (N + 1) ^ (q - 1) := Nat.mul_le_mul_right _ hnum
      _ = (N + 1) ^ q := by rw [← pow_succ']; congr 1; omega
    have h2 : (N + 1) ^ q ≤ A.card ^ q * 3 ^ q := by rw [← mul_pow, mul_comm]; exact Nat.pow_le_pow_left hAc _
    exact Nat.le_of_mul_le_mul_right (h1.trans h2) (by positivity)
  obtain ⟨x, ds, h1, h2, h3⟩ := cube R R A ∅ (N + 1) (by omega) (filter_subset _ _) (by simp) hineq
  obtain ⟨y, hy⟩ := (mem_filter.1 (by simpa using h3 ∅ (by simp) : x ∈ A)).2.1
  let a j := y + ds j
  have ham j (hj : j < R) : a j ∈ Icc 1 N := by
    have h2 := mem_range.1 (filter_subset _ _ (h3 {j} (by simpa using hj)))
    simp only [sum_singleton] at h2
    have := (h1 j hj).1; simp only [a, mem_Icc]; omega
  have hinj : Set.InjOn (fun j => P.part (a j)) (Set.Iio R) := fun i hi j hj hij => by
    simp only [Set.mem_Iio] at hi hj; by_contra hne
    have hpi := P.part_mem.2 (ham i hi); have hai := P.mem_part_self.2 (ham i hi)
    have haj := P.mem_part_self.2 (ham j hj); simp only at hij; rw [← hij] at haj
    have hne' : a i ≠ a j := fun h => hne (h2 (by simpa using hi) (by simpa using hj) (by dsimp [a] at h; omega))
    have hmem : a i + a j ∈ S := mem_biUnion.2 ⟨P.part (a i), hpi, mem_image.2 ⟨(a i, a j), mem_offDiag.2 ⟨hai, haj, hne'⟩, rfl⟩⟩
    have hp := h3 {i, j} fun t ht => by simp at ht; rcases ht with rfl | rfl <;> simpa
    rw [sum_pair hne, ← add_assoc] at hp
    exact (mem_filter.1 hp).2.2 (show x + ds i + ds j = a i + a j by dsimp [a]; omega ▸ hmem)
  have hle : (range R).card ≤ P.parts.card := card_le_card_of_injOn (fun j => P.part (a j)) (fun j hj => P.part_mem.2 (ham j (by simpa using hj))) (by simpa using hinj)
  simp at hle; omega

end OMA.G25

open Finset OMA.G25 in
theorem OMA.solution : type_of% @Green25.green_25.variants.lower_ess89 := fun k ⟨hk1, hlo⟩ => by
  have h2 : ∀ᶠ N : ℕ in Filter.atTop, 400 ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 400
  have h1 : ∀ᶠ N in Filter.atTop, (k N : ℝ) ≤ 1 / 2 * Real.log (Real.log N) := by
    filter_upwards [hlo.def (show (0 : ℝ) < 1 / 2 by norm_num), h2] with N hN hL
    have h0 : 0 ≤ Real.log (Real.log N) := Real.log_nonneg (by linarith)
    simpa only [Green25.bestLower, Real.norm_eq_abs, abs_of_nonneg h0, Nat.abs_cast] using hN
  filter_upwards [hk1, h1, h2, Filter.eventually_ge_atTop 5] with N hk1' hlog hL h5
  refine ⟨hk1'.1, hk1'.2, fun P hP => ?_⟩
  by_contra hcon
  have hnum : (4 * (k N + 1) + 6) * 24 ^ (2 ^ (k N + 1)) ≤ N + 1 := by
    set L := Real.log (N : ℝ); set s := Real.sqrt L
    have hs2 : s ^ 2 = L := Real.sq_sqrt (by linarith)
    have hs20 : 20 ≤ s := Real.le_sqrt_of_sq_le (by linarith)
    have hspos : 0 < s := by linarith
    have hk2 : (k N : ℝ) ≤ Real.log s := by rw [show Real.log L = 2 * Real.log s by rw [← hs2, Real.log_pow]; norm_num] at hlog; linarith
    have hlogs := Real.log_le_sub_one_of_pos hspos
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    have hlog2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have ht : (2 : ℝ) ^ (k N + 1) ≤ 3 * s := by
      have h1 : (2 : ℝ) ^ (k N + 1) = Real.exp (((k N : ℝ) + 1) * Real.log 2) := by
        have := Real.exp_log (show (0 : ℝ) < 2 ^ (k N + 1) by positivity); rw [Real.log_pow] at this; push_cast at this; exact this.symm
      rw [h1]
      exact (Real.exp_le_exp.2 (show ((k N : ℝ) + 1) * Real.log 2 ≤ Real.log s + 1 by nlinarith [Nat.cast_nonneg (α := ℝ) (k N)])).trans <| by
        rw [Real.exp_add, Real.exp_log hspos]; nlinarith [Real.exp_one_lt_d9]
    have hlog24 : Real.log 24 ≤ 4 := by
      rw [Real.log_le_iff_le_exp (by norm_num), show Real.exp 4 = (Real.exp 1) ^ 4 by rw [← Real.exp_nat_mul]; norm_num]
      have : (2.7 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 4
      nlinarith
    have hpos : (0 : ℝ) < (4 * ((k N : ℝ) + 1) + 6) * (24 : ℝ) ^ (2 ^ (k N + 1)) := by positivity
    have hmain : Real.log ((4 * ((k N : ℝ) + 1) + 6) * (24 : ℝ) ^ (2 ^ (k N + 1))) ≤ L := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 * ((k N : ℝ) + 1) + 6 by positivity)
      have h2 : ((2 ^ (k N + 1) : ℕ) : ℝ) * Real.log 24 ≤ 3 * s * 4 := by
        push_cast; exact (mul_le_mul_of_nonneg_right ht (Real.log_nonneg (by norm_num))).trans (mul_le_mul_of_nonneg_left hlog24 (by positivity))
      nlinarith
    have hle : (4 * ((k N : ℝ) + 1) + 6) * (24 : ℝ) ^ (2 ^ (k N + 1)) ≤ N :=
      (Real.log_le_log_iff hpos (by exact_mod_cast (by omega : 0 < N))).1 hmain
    have : ((4 * (k N + 1) + 6) * 24 ^ (2 ^ (k N + 1)) : ℕ) ≤ N := by exact_mod_cast hle
    omega
  exact key N (k N) h5 hnum P hP (by omega)
